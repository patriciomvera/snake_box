import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s33640 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 9150620972045170425880) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 112162668904506) (lf 125905692565667) (lf 125905692565667)) (node (lf 43985633099788) (lf 137999447359520) (lf 43985633099788) (lf 43985633099788)) (node (lf 2023635) (lf 8191210140623480274976) (lf 2023635) (lf 2023635))) (node (node (lf 401417) (lf 1026906484061798428) (lf 401417) (lf 401417)) (node (lf 1062946280693907620) (lf 8486529206778466173004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16577519767) (lf 138001461477438) (lf 16577519767) (lf 16577519767)) (node (lf 3326229) (lf 111063023091786) (lf 3326229) (lf 3326229))) (node (node (lf 18143619768329) (lf 1116987273641803820) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184537) (lf 9150666047623862812768) (lf 136902151184537) (lf 136902151184537)) (node (lf 123710025195679) (lf 7969669054559328321544) (lf 123710025195679) (lf 123710025195679)) (lf 83571944275992)) (node (node (lf 990879889489084564) (lf 131953475846196) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412128261) (lf 1130525561656688652) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108016365720846502) (lf 828747003763834900) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 8043555118842196099096))) (node (node (node (lf 4630585349) (lf 9150359765465805717532) (lf 4630585349) (lf 4630585349)) (node (lf 1324114369164140578) (lf 1035930175990972474) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14966972619) (lf 134701181108260) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 792723701350400036) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 7822230229749414133804) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 119860995244116) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272277) (lf 1130525565012131902) (lf 15101272277) (lf 15101272277)) (node (lf 3260711) (lf 972881980096708670) (lf 3260711) (lf 3260711))) (node (node (lf 88520954912905) (lf 7084387492795500675124) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998013082) (lf 131956831289446) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 141302345490593) (lf 101164197216264) (lf 141302345490593) (lf 141302345490593)) (lf 1008905281637974068)) (node (node (lf 35736342732825) (lf 1035933474257109046) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 134700107169812) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177957) (lf 972878684514615316) (lf 16175177957) (lf 16175177957)) (lf 864774695634255896))) (node (node (node (lf 1368199) (lf 1035913683047727132) (lf 1368199) (lf 1368199)) (node (lf 96768164659336) (lf 116561118134336) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698586323) (lf 134701315325990) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410180837560) (lf 1071957877524906022) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117108257235091) (lf 11543167020) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840803) (lf 1117009263874359380) (lf 3959840803) (lf 3959840803)) (node (lf 15101272217) (lf 1130534361642156102) (lf 15101272217) (lf 15101272217)) (lf 3293511)) (node (node (lf 1270046982634954770) (lf 112162266251316) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 4362584112) (lf 1103478674856214536) (lf 4362584112) (lf 4362584112)) (node (lf 15369789635) (lf 8191020978444014092300) (lf 15369789635) (lf 15369789635)) (lf 1035944471588290644)) (node (node (lf 1008894837821505688) (lf 1080980466318344246) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127007486173379) (lf 1130514567211335702) (lf 127007486173379) (lf 127007486173379)) (node (lf 131957436039342) (lf 8781370837496880168982) (lf 131957436039342) (lf 131957436039342)) (lf 8855301930079440338968))) (node (node (node (lf 112160656171140) (lf 112160655638556) (lf 112160656171140) (lf 112160656171140)) (node (lf 1417261) (lf 1116998268758081600) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 1130534359763107882) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248952545) (lf 972878686393663536) (lf 17248952545) (lf 17248952545))) (node (node (lf 7822230220957885309074) (lf 8855392013067104190508) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296319140) (lf 1117012562409242714) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029609626) (lf 1130534363252768862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244399)) (node (node (lf 1286173) (lf 1008905279691817012) (lf 1286173) (lf 1286173)) (node (lf 1153027620231053472) (lf 1130484879725854732) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099008066820014244) (lf 7969786150348663422988) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1117024658043895920)) (node (node (lf 12013854883) (lf 15301640246) (lf 12013854883) (lf 12013854883)) (node (lf 1486237360156401730) (lf 137999044902938) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 140753663541424) (lf 828753601236353050) (lf 140753663541424) (lf 140753663541424)) (lf 116558433779736)))) (node (node (node (node (lf 1335429) (lf 10201415704) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 9150539925943575281722) (lf 15369347237) (lf 15369347237)) (node (lf 112713566560397) (lf 134700912672800) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 8191237162221244547104) (lf 2056371) (lf 2056371))) (node (node (lf 663601) (lf 1035913683316555804) (lf 663601) (lf 663601)) (node (lf 11879702699) (lf 125358016593996) (lf 11879702699) (lf 11879702699)) (node (lf 1108004269683425430) (lf 16443179088) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293463) (lf 130854232637520) (lf 3293463) (lf 3293463))) (node (node (lf 48929945329673) (lf 136350985551916) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576115755) (lf 8855473108646722584676) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967070879) (lf 6125039683181291503624) (lf 14967070879) (lf 14967070879)) (lf 774704906874748956)) (node (node (lf 10805829787) (lf 954865381221548086) (lf 10805829787) (lf 10805829787)) (node (lf 11953940565911115702276) (lf 1103469879568367636) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9076870067985174806694) (lf 7010483405318030360596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9150359763266782461976))) (node (node (node (lf 4630814725) (lf 8264952078723155656732) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 1116994970223198266) (lf 11879637157) (lf 11879637157)) (node (lf 16040845519) (lf 1103478676869480486) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 855774096133701668) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 810742498040643628) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460911) (lf 8855446078252865290324) (lf 12953460911) (lf 12953460911)) (node (lf 1843417) (lf 134703328395332) (lf 1843417) (lf 1843417)) (node (lf 3244331) (lf 8191327254005001420868) (lf 3244331) (lf 3244331))) (node (node (lf 119309428007061) (lf 102266661453876) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356244535) (lf 16643981418) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714764448) (lf 7969849198544423469064) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 12080701492)) (node (node (lf 6510092321) (lf 981896874993221686) (lf 6510092321) (lf 6510092321)) (node (lf 8412670172895966150788) (lf 1103512760522489876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676909) (lf 7453367392674450538516) (lf 15906676909) (lf 15906676909)) (lf 1008889885857595416))) (node (node (node (lf 1122437) (lf 10469425180) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 8412724209487914467392) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 1103478677137915946) (lf 1728707) (lf 1728707)) (node (lf 2056429) (lf 8781505954281794551846) (lf 2056429) (lf 2056429))) (node (node (lf 86321931657349) (lf 9150422824656682041388) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 136353669906516) (lf 12148170899) (lf 12148170899)) (node (lf 50033349713947) (lf 138002266128458) (lf 50033349713947) (lf 50033349713947)) (lf 3178841)) (node (node (lf 102814874558611) (lf 8486457135990288580660) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389105) (lf 1103486371437723656) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 828747003226963980) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 119855827992666)) (node (node (lf 1335331) (lf 119853881704502) (lf 1335331) (lf 1335331)) (node (lf 14564253833) (lf 137998776467478) (lf 14564253833) (lf 14564253833)) (node (lf 62129856913489) (lf 828753600967917590) (lf 62129856913489) (lf 62129856913489)) (lf 8265060162915189489688))) (node (node (node (lf 1302663) (lf 954848890023739420) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 8265096220299510841420) (lf 26941055082509) (lf 26941055082509)) (node (lf 9002984002601856041108) (lf 1103489672657010736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 96764003221552) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 119858310889516) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 136354072559706) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853197) (lf 6051162634893771505672) (lf 14832853197) (lf 14832853197)) (lf 3252619)) (node (node (lf 18143888187405) (lf 8486529193584326639668) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1103472078054785036) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 909828289194442764) (lf 57731273252903) (lf 57731273252903)) (lf 7822122132363240767512)) (node (node (lf 8338730055520019054755) (lf 15435874358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 1103473178908606496) (lf 120410416439491) (lf 120410416439491)) (node (lf 974899) (lf 7969732118148251156512) (lf 974899) (lf 974899)) (lf 8486511163792654336024)))) (node (node (node (node (lf 1597575) (lf 6641602571436743295004) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 8855419042361449857082) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886822541) (lf 1130496975964553252) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056518695862450) (lf 8781623044573571514400) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570207763) (lf 1080949679992946716) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 1080976068272013388) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 138003608961118) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244315) (lf 7305793463174249873470) (lf 3244315) (lf 3244315))) (node (node (lf 88520954929301) (lf 981883680853508148) (lf 88520954929301) (lf 88520954929301)) (node (lf 34088820293658) (lf 1117018059967381604) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332690018337) (lf 720650714149552136) (lf 53332690018337) (lf 53332690018337)) (lf 10470088732)) (node (node (lf 10671579287) (lf 1035930175722176566) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 1103473178103300116) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 720657311219318804) (lf 66528037642341) (lf 66528037642341)) (lf 8043591147639215128600))) (node (node (node (lf 10000375941) (lf 9150395794262824747036) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 136351925076026) (lf 11879637129) (lf 11879637129)) (node (lf 1513271053890756684) (lf 1130507971215212582) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 8121139288) (lf 855785095410728998) (lf 8121139288) (lf 8121139288))) (node (node (lf 46732801155093) (lf 954857684640120876) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 8855464092651374805076) (lf 16174686381) (lf 16174686381)) (node (lf 1777817) (lf 1130514570432561222) (lf 1777817) (lf 1777817)) (node (lf 3178821) (lf 130849266532432) (lf 3178821) (lf 3178821))) (node (node (lf 6789122479188201341064) (lf 8855301945472603127860) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105565935583406) (lf 1103464381204840456) (lf 105565935583406) (lf 105565935583406)) (node (lf 1153045214430691488) (lf 1071931485487693832) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 126452897726518)) (node (node (lf 106113677910169) (lf 1080976068271767606) (lf 106113677910169) (lf 106113677910169)) (node (lf 21878325319) (lf 1130493676490096662) (lf 21878325319) (lf 21878325319)) (node (lf 62129856929895) (lf 972858890352525332) (lf 62129856929895) (lf 62129856929895)) (lf 1080947480969265176))) (node (node (node (lf 42333143932933) (lf 8412580074508629049372) (lf 42333143932933) (lf 42333143932933)) (node (lf 102816082665643) (lf 1026926275271098432) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 1130511270018580522) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 972878685991010346) (lf 2105565) (lf 2105565))) (node (node (lf 117108257235077) (lf 9150449846254446313516) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 8486529214475047567450) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610379350171) (lf 138003608223824) (lf 122610379350171) (lf 122610379350171)) (lf 3211615)) (node (node (lf 120407194820755) (lf 116560312827956) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197744817) (lf 134699301863432) (lf 141300197744817) (lf 141300197744817)) (node (lf 57181383442500) (lf 7010483400919983849484) (lf 57181383442500) (lf 57181383442500)) (lf 1080989263955099748)) (node (node (lf 3422871587) (lf 1035951066443415606) (lf 3422871587) (lf 3422871587)) (node (lf 13289160840) (lf 1130494776270176282) (lf 13289160840) (lf 13289160840)) (node (lf 62129789796432) (lf 101165136740374) (lf 62129789796432) (lf 62129789796432)) (lf 9150503878454858579992))) (node (node (node (lf 1695903) (lf 981870487788011548) (lf 1695903) (lf 1695903)) (node (lf 26391299260428) (lf 116561923440716) (lf 26391299260428) (lf 26391299260428)) (node (lf 14967054535) (lf 138000521101360) (lf 14967054535) (lf 14967054535)) (node (lf 3293443) (lf 104465953325118) (lf 3293443) (lf 3293443))) (node (node (lf 10268893331) (lf 8486529189186280128556) (lf 10268893331) (lf 10268893331)) (node (lf 531454995955236886) (lf 9150612004428334268512) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15101304989) (lf 5903624711100845686792) (lf 15101304989) (lf 15101304989)) (lf 774702707851493400)) (node (node (lf 17594132365324) (lf 125356405981236) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161584323) (lf 1130496974353940492) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780391) (lf 7305766414088694906892) (lf 65428391780391) (lf 65428391780391)) (lf 702645111867277336)) (node (node (lf 29140078338053) (lf 1117024657037197366) (lf 29140078338053) (lf 29140078338053)) (node (lf 119860459299010) (lf 134702523744288) (lf 119860459299010) (lf 119860459299010)) (node (lf 64877763379250) (lf 7969786161343779700768) (lf 64877763379250) (lf 64877763379250)) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 8264916049926136627228) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 8855446063959214129210) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062970472097464460) (lf 138001058660388) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007221) (lf 7010510435711887654948) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 131951865233436) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 131955086458956) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248956297300) (lf 1130511271360757822) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3195173) (lf 7969903271426765963326) (lf 3195173) (lf 3195173))) (node (node (lf 88520954929289) (lf 98963160481844) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332622901280) (lf 7969732104954111623176) (lf 53332622901280) (lf 53332622901280)) (lf 1035922481355735084)) (node (node (lf 14966579351) (lf 12482723894) (lf 14966579351) (lf 14966579351)) (node (lf 13758931077) (lf 138001058529300) (lf 13758931077) (lf 13758931077)) (node (lf 60480320979018) (lf 855785094202769428) (lf 60480320979018) (lf 60480320979018)) (lf 810731502924365848))) (node (node (node (lf 13221666949) (lf 918820090991263772) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 8412670166292385923136) (lf 12416491657) (lf 12416491657)) (node (lf 6107586627) (lf 137999850012710) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284696) (lf 101166210482214) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 83417800140907063963435012) (lf 1035922479140749356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 8855473099850629562452) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 1130525565549002822) (lf 16711885013) (lf 16711885013)) (lf 3162439)) (node (node (lf 7969822190145161576584) (lf 8412634130898297126964) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015844126878) (lf 1130493675550572552) (lf 105015844126878) (lf 105015844126878)) (node (lf 6778806307) (lf 7010429357724455305228) (lf 6778806307) (lf 6778806307)) (lf 12886007872)) (node (node (lf 123705863938201) (lf 1008922871206674486) (lf 123705863938201) (lf 123705863938201)) (node (lf 15503777987) (lf 138001058545686) (lf 15503777987) (lf 15503777987)) (node (lf 132507192058031) (lf 7010483406417541988374) (lf 132507192058031) (lf 132507192058031)) (lf 9150422813661565763608))) (node (node (node (lf 112710479093893) (lf 8412634117704157593628) (lf 112710479093893) (lf 112710479093893)) (node (lf 95669055742114) (lf 1035933474525855808) (lf 95669055742114) (lf 95669055742114)) (node (lf 48384216547396) (lf 1103500667370799146) (lf 48384216547396) (lf 48384216547396)) (node (lf 1153058959936815324) (lf 7305766430581369323562) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 117110136348821) (lf 112161729380396) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557064724) (lf 1035947768177016922) (lf 3557064724) (lf 3557064724)) (node (lf 122610245001371) (lf 138004682096720) (lf 122610245001371) (lf 122610245001371)) (lf 3211625)) (node (node (lf 981871590655615122) (lf 9150566944242804670516) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 141300197630113) (lf 137997836943368) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820260036) (lf 7453250294686092181516) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1117019160485757030)) (node (node (lf 11476967587) (lf 1035953265466703926) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1130507970409906202) (lf 1663051) (lf 1663051)) (node (lf 140753663541484) (lf 972859989864153110) (lf 140753663541484) (lf 140753663541484)) (lf 8486457120597125791768))) (node (node (node (lf 270349) (lf 8855446047466539712540) (lf 270349) (lf 270349)) (node (lf 97318390243469) (lf 8412724216084984234060) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564253847) (lf 138000521297968) (lf 14564253847) (lf 14564253847)) (node (lf 3260681) (lf 909834889216999492) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 8855473077860397006892) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 126458870415456) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 5903633718300100444168) (lf 1826911) (lf 1826911)) (lf 954846692946640920)) (node (node (lf 88521223348365) (lf 126455917625396) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 1130507969470382092) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 5903633724897170210836) (lf 135805726941351) (lf 135805726941351)) (lf 6641602569237720039448)) (node (node (lf 11611185315) (lf 864793390150582330) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 1103489671583268896) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 972878685319921696) (lf 2007251) (lf 2007251)) (lf 9150611964845915668504))))) (node (node (node (node (node (lf 1161964990027153412) (lf 126454038577176) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 125906229436579) (lf 8412670162993851039802) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336164282380) (lf 1103500666699710496) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023603) (lf 855771897110446112) (lf 2023603) (lf 2023603))) (node (node (lf 663561) (lf 8855464061865049227292) (lf 663561) (lf 663561)) (node (lf 1062946280693907596) (lf 1026932872340865100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1108007568621060294) (lf 134703463465030) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3162391) (lf 111063023288394) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233367) (lf 11543593004) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622809) (lf 131956428636256) (lf 16711622809) (lf 16711622809)) (node (lf 15101321423) (lf 675614717875765256) (lf 15101321423) (lf 15101321423)) (lf 1080947482513244184)) (node (node (lf 990879889489084556) (lf 136351522422836) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953868503918561476612) (lf 134699570495500) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1071983720075411622) (lf 7010456383720266088468) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 8264916047727113371672))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 8855473085556978401338) (lf 15503515811) (lf 15503515811)) (node (lf 16040714443) (lf 137999715991588) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 855785095276511268) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 8043591158634331406380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703085) (lf 8412724220483030745172) (lf 7583703085) (lf 7583703085)) (node (lf 1777877) (lf 138001460822078) (lf 1777877) (lf 1777877)) (node (lf 3309863) (lf 8781623061066245931070) (lf 3309863) (lf 3309863))) (node (node (lf 101715631349909) (lf 8412553066105004310580) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126002723126591642) (lf 136354877866086) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709890961569) (lf 972878683709308936) (lf 123709890961569) (lf 123709890961569)) (lf 1026919680147488820)) (node (node (lf 53328528777241) (lf 1080969471201902646) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 1103500665894404116) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177933) (lf 999900282278887444) (lf 16175177933) (lf 16175177933)) (lf 918817891968008216))) (node (node (node (lf 1630343) (lf 85769020948508) (lf 1630343) (lf 1630343)) (node (lf 101166211170440) (lf 981890278997311552) (lf 101166211170440) (lf 101166211170440)) (node (lf 14295916739) (lf 137999850209318) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 7231979452087373643814) (lf 2056411) (lf 2056411))) (node (node (lf 99516339626131) (lf 7527109346167288709164) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840787) (lf 14227947604) (lf 3959840787) (lf 3959840787)) (node (lf 16711884953) (lf 138002265931850) (lf 16711884953) (lf 16711884953)) (lf 3195211)) (node (node (lf 1270064574820999186) (lf 8043735278220454035508) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 4362584096) (lf 1130500272620437512) (lf 4362584096) (lf 4362584096)) (node (lf 15369789603) (lf 6051207673089068548108) (lf 15369789603) (lf 15369789603)) (lf 116557293109332)) (node (node (lf 1008911880453079196) (lf 1117009263874179126) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15503777987) (lf 137998776270870) (lf 15503777987) (lf 15503777987)) (node (lf 1080995317645164718) (lf 6272631657866327261206) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 9150449835259330035736))) (node (node (node (lf 112161729912964) (lf 8265096193911231774748) (lf 112161729912964) (lf 112161729912964)) (node (lf 26941055131685) (lf 12885770304) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330671253) (lf 134702523875376) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248952513) (lf 1071957878195994672) (lf 17248952513) (lf 17248952513))) (node (node (lf 7822230218758660702340) (lf 9150539918246993887276) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 14630600794) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224362949183415074970) (lf 134706147213416) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260783)) (node (node (lf 18143888236565) (lf 8855446060660679245876) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027619828400288) (lf 1130485979237498892) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892455) (lf 792710507210866700) (lf 1892455) (lf 1892455)) (lf 16644104312)) (node (node (lf 15235080355) (lf 126450951569462) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 1130534358689366042) (lf 113813212455107) (lf 113813212455107)) (node (lf 140753663525040) (lf 882806692369694746) (lf 140753663525040) (lf 140753663525040)) (lf 981868288764755992)))) (node (node (node (node (lf 1597573) (lf 9150666008041444212760) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 116560715481146) (lf 12148056197) (lf 12148056197)) (node (lf 121509793849485) (lf 137999447556128) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 972865486348484640) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 8855473069064303984668) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 8855473095452583051340) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568620961942) (lf 16845832272) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3326231) (lf 118759604682840) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233353) (lf 864790088797044788) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576050203) (lf 9150621013826612281444) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 828750301493461000) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 810733703893778460)) (node (node (lf 10805829783) (lf 981886979388424246) (lf 10805829783) (lf 10805829783)) (node (lf 13758931139) (lf 1130491477332590612) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243941) (lf 720657309608706068) (lf 62129454243941) (lf 62129454243941)) (lf 94568200896536))) (node (node (node (lf 9463472261) (lf 8412526031313100505116) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 12483117114) (lf 12416508069) (lf 12416508069)) (node (lf 1071978770998051014) (lf 1130500274633703462) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528440295513) (lf 8781505953182282924068) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46732801122323) (lf 9150395803058917769260) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686383) (lf 123159530176596) (lf 16174686383) (lf 16174686383)) (node (lf 16711950553) (lf 1103500669115629636) (lf 16711950553) (lf 16711950553)) (node (lf 3260715) (lf 118754235842640) (lf 3260715) (lf 3260715))) (node (node (lf 101715631349897) (lf 8043645206227906461748) (lf 101715631349897) (lf 101715631349897)) (node (lf 174826577150006) (lf 136355548954736) (lf 174826577150006) (lf 174826577150006)) (node (lf 9445746397716005191840) (lf 8781505937789120135176) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 112159246352438)) (node (node (lf 88521357631641) (lf 1026932871938015286) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 1130488178931875862) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 882786896194338836) (lf 15906480301) (lf 15906480301)) (lf 1026904284635512856))) (node (node (node (lf 1253513) (lf 7527109337371195686940) (lf 1253513) (lf 1253513)) (node (lf 58827831877675) (lf 8486511185782886891584) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728659) (lf 1130500274902138922) (lf 1728659) (lf 1728659)) (node (lf 2056413) (lf 7969786166841337839658) (lf 2056413) (lf 2056413))) (node (node (lf 99516339658901) (lf 102266124582956) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550824099) (lf 8412724223781565628506) (lf 12550824099) (lf 12550824099)) (node (lf 51683154083914) (lf 1130534361910591562) (lf 51683154083914) (lf 51683154083914)) (lf 3211609)) (node (node (lf 120407060603027) (lf 954862084163272756) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389089) (lf 1130507969201946632) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 7010456379322219577356) (lf 1876069) (lf 1876069)) (lf 14630838362)) (node (node (lf 2617548835) (lf 1117012562409111606) (lf 2617548835) (lf 2617548835)) (node (lf 14564237449) (lf 1130534358420930582) (lf 14564237449) (lf 14564237449)) (node (lf 62129856913457) (lf 6494019608349008805910) (lf 62129856913457) (lf 62129856913457)) (lf 8412634115505134338072))) (node (node (node (lf 1433735) (lf 8855392004271011168284) (lf 1433735) (lf 1433735)) (node (lf 26391299309604) (lf 8486457149184428113996) (lf 26391299309604) (lf 26391299309604)) (node (lf 9003002017000365523092) (lf 1103490772168654896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 972874283515314224) (lf 3195139) (lf 3195139))) (node (node (lf 1252030384833749010) (lf 1008900881645305900) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 34638307581975) (lf 8486529217773582450784) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 6272523563778688778248) (lf 14832853149) (lf 14832853149)) (lf 3187075)) (node (node (lf 17594132414484) (lf 1026919678201331764) (lf 17594132414484) (lf 17594132414484)) (node (lf 5033746499) (lf 1130493675819008012) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 101164465651724) (lf 61029808365639) (lf 61029808365639)) (lf 8264843990133075312664)) (node (node (lf 1351717) (lf 131948912394294) (lf 1351717) (lf 1351717)) (node (lf 981897982156300482) (lf 1130494776672829472) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 811091) (lf 828753601639006240) (lf 811091) (lf 811091)) (lf 1008889886529028120)))) (node (node (node (node (lf 1335443) (lf 774704901438930972) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 9150566947541339553850) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062970472097464516) (lf 1103478676735262756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2040053) (lf 999887085186564128) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 1116978477548781596) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 1117004865827848268) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332377) (lf 16443179112) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277083) (lf 8781532989073698357310) (lf 3277083) (lf 3277083))) (node (node (lf 84122774184073) (lf 1008905279020384308) (lf 84122774184073) (lf 84122774184073)) (node (lf 34088820228122) (lf 15301689444) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332689952801) (lf 8781370829800298774536) (lf 53332689952801) (lf 53332689952801)) (lf 810742499986800684)) (node (node (lf 12819095707) (lf 102261695397942) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 1103478675661520916) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621357445551800420) (lf 828752501322055700) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 8264952076524132401176))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 918839884214009920) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 1103490771497566246) (lf 1728595) (lf 1728595)) (node (lf 8121024600) (lf 882806693175001126) (lf 8121024600) (lf 8121024600))) (node (node (lf 29139004465157) (lf 981879282806997036) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607917) (lf 9150611997831264501844) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711884953) (lf 134703462613062) (lf 16711884953) (lf 16711884953)) (node (lf 3195205) (lf 999917871512141912) (lf 3195205) (lf 3195205))) (node (node (lf 7969714099905612644488) (lf 9150449850652492824628) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105565935583390) (lf 1130485978969063432) (lf 105565935583390) (lf 105565935583390)) (node (lf 1859683) (lf 6051198665889813790732) (lf 1859683) (lf 1859683)) (lf 131950455947318)) (node (node (lf 123705863954585) (lf 1117004865827602486) (lf 123705863954585) (lf 123705863954585)) (node (lf 179227241013314) (lf 1130496975025029142) (lf 179227241013314) (lf 179227241013314)) (node (lf 1648379043718709350) (lf 6051252714582900473878) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 1116976278525100056))) (node (node (node (lf 42334217805837) (lf 9150449837458353291292) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 8855464081656258527296) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933972369429) (lf 1130512369530224682) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007277) (lf 101166479114282) (lf 2007277) (lf 2007277))) (node (node (lf 117110136316053) (lf 105564659515436) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557179428) (lf 1026940568922259546) (lf 3557179428) (lf 3557179428)) (node (lf 121510733439179) (lf 16442523728) (lf 121510733439179) (lf 121510733439179)) (lf 3318163)) (node (node (lf 120409073901723) (lf 8265123228703135580212) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744801) (lf 137997836746760) (lf 141300197744801) (lf 141300197744801)) (node (lf 57181383442468) (lf 7969732107153134878732) (lf 57181383442468) (lf 57181383442468)) (lf 1117018060974129252)) (node (node (lf 6644097059) (lf 123152416636982) (lf 6644097059) (lf 6644097059)) (node (lf 118760544960648) (lf 1130496975293464602) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129789796400) (lf 972878684648833046) (lf 62129789796400) (lf 62129789796400)) (lf 112160387203096))) (node (node (node (lf 1695919) (lf 8412724189696705167388) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 8855419052257054507084) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577716441) (lf 1103500667773452336) (lf 16577716441) (lf 16577716441)) (node (lf 3326211) (lf 972881985465417790) (lf 3326211) (lf 3326211))) (node (node (lf 10671562903) (lf 1026915280154820652) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 125359358771296) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 828743704423596040) (lf 14832804045) (lf 14832804045)) (lf 810731504870522904)) (node (node (lf 88521223397525) (lf 1035926877456089140) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1103478675124649996) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 7969849200743446724620) (lf 61029808136231) (lf 61029808136231)) (lf 8855139800492854706200)) (node (node (lf 55528894341157) (lf 16107044918) (lf 55528894341157) (lf 55528894341157)) (node (lf 119860593516738) (lf 138001058627616) (lf 119860593516738) (lf 119860593516738)) (node (lf 2023669) (lf 855785095008075808) (lf 2023669) (lf 2023669)) (lf 8486529178191163850776)))) (node (node (node (node (lf 1089541) (lf 8412490002516081475612) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 1130507971080994852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 7969759141945038684196) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 136353133035596) (lf 16040583343) (lf 16040583343)) (node (lf 1549291054346960920) (lf 1130512370872401982) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3227941) (lf 972881979022901310) (lf 3227941) (lf 3227941))) (node (node (lf 101715631349911) (lf 1080962874132054068) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816351084699) (lf 1080990361923174502) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332622835744) (lf 828753600028393480) (lf 53332622835744) (lf 53332622835744)) (lf 1116987274648551468)) (node (node (lf 14966841503) (lf 954868679756480566) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 1130507970007253012) (lf 15369674949) (lf 15369674949)) (node (lf 60480320978986) (lf 891813891221798932) (lf 60480320978986) (lf 60480320978986)) (lf 8855247886883911794712))) (node (node (node (lf 13221798021) (lf 954848888547098652) (lf 13221798021) (lf 13221798021)) (node (lf 12416589961) (lf 8486457142587358347328) (lf 12416589961) (lf 12416589961)) (node (lf 6107586579) (lf 1103500667102363686) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410315284664) (lf 972878685722574886) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83418980732527781374738436) (lf 94565113970732) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 9150621005030519259220) (lf 3691421747) (lf 3691421747)) (node (lf 14564368537) (lf 134703462809670) (lf 14564368537) (lf 14564368537)) (lf 3211591)) (node (node (lf 7969822190145161560200) (lf 8486421107193269551156) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1581121) (lf 1103473177297993736) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 7231790286609372577804) (lf 7181492323) (lf 7181492323)) (lf 1117004866834595916)) (node (node (lf 123708011454621) (lf 1026937269984591926) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695943) (lf 1130507970141470742) (lf 1695943) (lf 1695943)) (node (lf 131957436235982) (lf 7305631311597431685142) (lf 131957436235982) (lf 131957436235982)) (lf 102264782405656))) (node (node (node (lf 112711552835717) (lf 8486421093999130017820) (lf 112711552835717) (lf 112711552835717)) (node (lf 102266259734699) (lf 8855473088855513284672) (lf 102266259734699) (lf 102266259734699)) (node (lf 48384216547348) (lf 1130525563669954602) (lf 48384216547348) (lf 48384216547348)) (node (lf 17249018097) (lf 7969849217236121141290) (lf 17249018097) (lf 17249018097))) (node (node (lf 117110136283269) (lf 8265096202707324796972) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740197) (lf 8855473103149164445786) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410684874907) (lf 1103503968992739416) (lf 120410684874907) (lf 120410684874907)) (lf 3309929)) (node (node (lf 981886983952629915) (lf 119858847760436) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 869299194036617376) (lf 1103512759717183496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099008066820260004) (lf 765688907835981836) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 15436144742)) (node (node (lf 12013838499) (lf 125351439925302) (lf 12013838499) (lf 12013838499)) (node (lf 58829040083011) (lf 1130514567479771162) (lf 58829040083011) (lf 58829040083011)) (node (lf 1153054011731837104) (lf 8781623039076013375510) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 954846691000483864))) (node (node (node (lf 401421) (lf 9150593952646429409308) (lf 401421) (lf 401421)) (node (lf 130304007577741) (lf 1008918473831350348) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967005383) (lf 1103512762401538096) (lf 14967005383) (lf 14967005383)) (node (lf 3293453) (lf 107764488208452) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 9150620983040286703660) (lf 18143619768341) (lf 18143619768341)) (node (lf 136901614280857) (lf 1080987063388291168) (lf 136901614280857) (lf 136901614280857)) (node (lf 192420978090074) (lf 6051207670890045292552) (lf 192420978090074) (lf 192420978090074)) (lf 1008889888475185176)) (node (node (lf 121506840682645) (lf 1116991671688314932) (lf 121506840682645) (lf 121506840682645)) (node (lf 8338874188302428700867) (lf 1130512367516958732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 828744804740546580) (lf 131407143297191) (lf 131407143297191)) (lf 774702702415675416)) (node (node (lf 12148056227) (lf 105565599039546) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 1103490771094913056) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 101165808025632) (lf 2007219) (lf 2007219)) (lf 125354526933016))))) (node (node (node (node (node (lf 1106053) (lf 1080947480969691160) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 8486457139288823463994) (lf 12148121765) (lf 12148121765)) (node (lf 43985633050636) (lf 1103503965234642976) (lf 43985633050636) (lf 43985633050636)) (node (lf 2056419) (lf 882793493264105504) (lf 2056419) (lf 2056419))) (node (node (lf 401441) (lf 9150611967044938924060) (lf 401441) (lf 401441)) (node (lf 1062944631225090188) (lf 8855464088253328293964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 999917878626533526) (lf 138001998348358) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3227927) (lf 1071967774337515594) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346057) (lf 9150666019036560490540) (lf 48929945346057) (lf 48929945346057)) (node (lf 1116998273120764056) (lf 136354475212896) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 15101321375) (lf 8781325793804024987656) (lf 15101321375) (lf 15101321375)) (lf 1116976279532273688)) (node (node (lf 990878240020267148) (lf 864793387331960886) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940561512599404548) (lf 1130534357749841932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108012517094375590) (lf 6493974571253223391252) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 774702705905336344))) (node (node (node (lf 2483200005) (lf 810733698457960476) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 126456320278586) (lf 15503581351) (lf 15503581351)) (node (lf 14966972615) (lf 1103512761596231716) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 7305766427282834440228) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 8264952087519248678956) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 8486511196778003169364) (lf 11879702701) (lf 11879702701)) (node (lf 16711885013) (lf 1130534361105285182) (lf 16711885013) (lf 16711885013)) (node (lf 3326247) (lf 1071961172301643838) (lf 3326247) (lf 3326247))) (node (node (lf 119307817394325) (lf 837768493851426868) (lf 119307817394325) (lf 119307817394325)) (node (lf 9224227823600260169882) (lf 1117024657037197418) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345441441) (lf 101164197412872) (lf 141302345441441) (lf 141302345441441)) (lf 1035926879402246196)) (node (node (lf 53330676293661) (lf 12885426230) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 134700107366420) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177901) (lf 101165002719252) (lf 16175177901) (lf 16175177901)) (lf 954846689523843096))) (node (node (node (lf 1122313) (lf 1080949679992520732) (lf 1122313) (lf 1122313)) (node (lf 101166882275464) (lf 9150566950839874437184) (lf 101166882275464) (lf 101166882275464)) (node (lf 14295916691) (lf 1103512761730449446) (lf 14295916691) (lf 14295916691)) (node (lf 2056379) (lf 7969849215037097885734) (lf 2056379) (lf 2056379))) (node (node (lf 117108525670547) (lf 8043618180232095678508) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 9150666041026793046100) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 1130525565817438282) (lf 1794139) (lf 1794139)) (lf 3211601)) (node (node (lf 102815008792731) (lf 8265096207105371308084) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738289045536) (lf 134702523547656) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504007363) (lf 6272568601973985820684) (lf 15504007363) (lf 15504007363)) (lf 1117009264881107028)) (node (node (lf 1008911880453079192) (lf 14227767350) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14564253893) (lf 1130525562327777302) (lf 14564253893) (lf 14564253893)) (node (lf 131407076245678) (lf 6493992586751244533782) (lf 131407076245678) (lf 131407076245678)) (lf 105563317338136))) (node (node (node (lf 112161730035853) (lf 8412670146501176623132) (lf 112161730035853) (lf 112161730035853)) (node (lf 26941055131661) (lf 131954281152576) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406084) (lf 138001058758704) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248821441) (lf 7969849220534656024624) (lf 17248821441) (lf 17248821441))) (node (node (lf 7822230220957683957892) (lf 116559775957036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 9150666044325327929434) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305051) (lf 138004682096744) (lf 15101305051) (lf 15101305051)) (lf 3285391)) (node (node (lf 18143888236557) (lf 9150593965840568942644) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1130488178260787212) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 855785093665898508) (lf 61029942616135) (lf 61029942616135)) (lf 6346382606463792283672)) (node (node (lf 12013887651) (lf 1080990361923141686) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 1103472079396962336) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 101165405372442) (lf 974947) (lf 974947)) (lf 119856968712216)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 8265123232001670463546) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871693) (lf 1130534359092019232) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 87967910199328) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 9150620974244193681436) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 9150621000632472748108) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568218308758) (lf 134704671424600) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3162395) (lf 1071975470918910040) (lf 3162395) (lf 3162395))) (node (node (lf 396330512580509704) (lf 918833285130797108) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 32439015923739) (lf 126459138850916) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 7010483398720960593928) (lf 1843297) (lf 1843297)) (lf 954848891969896476)) (node (node (lf 12819112095) (lf 1008908577555300406) (lf 12819112095) (lf 12819112095)) (node (lf 14295802051) (lf 1103472078591655956) (lf 14295802051) (lf 14295802051)) (node (lf 66527500755045) (lf 7969714097152671875092) (lf 66527500755045) (lf 66527500755045)) (lf 810731499434704920))) (node (node (node (lf 10000343173) (lf 810733701947621404) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 9150666026733141884986) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192781) (lf 134702523793446) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528373178456) (lf 828755801064947750) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 29139004497941) (lf 98967589650476) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607919) (lf 8486529211176512684116) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101272217) (lf 134703328591940) (lf 15101272217) (lf 15101272217)) (node (lf 3277119) (lf 1071975465952673872) (lf 3277119) (lf 3277119))) (node (node (lf 119309428072601) (lf 8412580087702768582708) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115691405487) (lf 1130480481410842632) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564941984) (lf 972852293282758664) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 116557292929078)) (node (node (lf 106113677910173) (lf 1035940071326974006) (lf 106113677910173) (lf 106113677910173)) (node (lf 21878071362) (lf 1103469879702585366) (lf 21878071362) (lf 21878071362)) (node (lf 1080994217999302828) (lf 909808493958610964) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1035911484024471576))) (node (node (node (lf 1155085) (lf 9150422815860589019164) (lf 1155085) (lf 1155085)) (node (lf 1342104577746755618) (lf 9150593972437638709312) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14698569923) (lf 138001058709546) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 792726999885283370) (lf 2105589) (lf 2105589))) (node (node (lf 117108525703317) (lf 8043645201829859950636) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550824083) (lf 1008926170412744794) (lf 12550824083) (lf 12550824083)) (node (lf 51683154083866) (lf 134704670638160) (lf 51683154083866) (lf 51683154083866)) (lf 3277145)) (node (node (lf 120409073885339) (lf 8855392017465150701620) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197744825) (lf 1130512367248523272) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139264549) (lf 693631313797922828) (lf 57731139264549) (lf 57731139264549)) (lf 15033491552)) (node (node (lf 2885984291) (lf 14630469686) (lf 2885984291) (lf 2885984291)) (node (lf 14497136836) (lf 1130491477735243802) (lf 14497136836) (lf 14497136836)) (node (lf 62129856716849) (lf 828759098526138390) (lf 62129856716849) (lf 62129856716849)) (lf 8486421091800106762264))) (node (node (node (lf 1695879) (lf 9150539909450900865052) (lf 1695879) (lf 1695879)) (node (lf 26391299309580) (lf 954875278302806092) (lf 26391299309580) (lf 26391299309580)) (node (lf 9003002018649834291348) (lf 1130514568956166192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3252619) (lf 8781623053369664536624) (lf 3252619) (lf 3252619))) (node (node (lf 152833727062034) (lf 9150593961442522431532) (lf 152833727062034) (lf 152833727062034)) (node (lf 531458844581576742) (lf 1026943867457142880) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15101305045) (lf 6493884492663606050824) (lf 15101305045) (lf 15101305045)) (lf 3219847)) (node (node (lf 17594132414476) (lf 8855464075059188760628) (lf 17594132414476) (lf 17594132414476)) (node (lf 13356277955) (lf 1130494775330652172) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 101164465848332) (lf 61029808365607) (lf 61029808365607)) (lf 8412417942723020161048)) (node (node (lf 29140078338083) (lf 136347495776310) (lf 29140078338083) (lf 29140078338083)) (node (lf 113263389532354) (lf 1130496975696117792) (lf 113263389532354) (lf 113263389532354)) (node (lf 811059) (lf 7969741125347505913888) (lf 811059) (lf 811059)) (lf 8855446045267516456984)))) (node (node (node (node (lf 1597587) (lf 7527046286976412385308) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 119859250413626) (lf 125905692565637) (lf 125905692565637)) (node (lf 990904631520952460) (lf 1130500274499485732) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 1071944679627227168) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 10469851164) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 13691076684) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 134706147819630) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293467) (lf 7453376422963449479230) (lf 3293467) (lf 3293467))) (node (node (lf 101715094462613) (lf 1026919677798301748) (lf 101715094462613) (lf 101715094462613)) (node (lf 32438948806682) (lf 9150666049822886068324) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332287299617) (lf 6272631650169745866760) (lf 53332287299617) (lf 53332287299617)) (lf 954857688062918700)) (node (node (lf 14966579355) (lf 1080966172666970166) (lf 14966579355) (lf 14966579355)) (node (lf 14295867589) (lf 1130500273425743892) (lf 14295867589) (lf 14295867589)) (node (lf 1621361844068098150) (lf 828753600833699860) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 8412526029114077249560))) (node (node (node (lf 13221601413) (lf 837755296490635292) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 9150503900445091135552) (lf 12416589989) (lf 12416589989)) (node (lf 6107603027) (lf 1130512369261789222) (lf 6107603027) (lf 6107603027)) (node (lf 141303956299961) (lf 891813892429758502) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 46732801187861) (lf 1008900880973873196) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174817457) (lf 125358553464916) (lf 16174817457) (lf 16174817457)) (node (lf 15101272277) (lf 138001997496390) (lf 15101272277) (lf 15101272277)) (node (lf 3260741) (lf 1071975465952804952) (lf 3260741) (lf 3260741))) (node (node (lf 7969822190145161576596) (lf 105565196386356) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 864796144299262110) (lf 1130488177992351752) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913040483) (lf 6493920523659648335884) (lf 6913040483) (lf 6913040483)) (lf 136348502523958)) (node (node (lf 123708011454623) (lf 13690830902) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893165251) (lf 1130500273559961622) (lf 13893165251) (lf 13893165251)) (node (lf 201218144985190) (lf 6125039690877872898070) (lf 201218144985190) (lf 201218144985190)) (lf 10200989720))) (node (node (node (lf 9887797121271134789636) (lf 105563585773596) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 102816082649251) (lf 9150611986836148224064) (lf 102816082649251) (lf 102816082649251)) (node (lf 46734814781461) (lf 1130514568553513002) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007261) (lf 1071957877793341482) (lf 2007261) (lf 2007261))) (node (node (lf 99516339626117) (lf 918828889097732140) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179412) (lf 8855464095949909688410) (lf 3557179412) (lf 3557179412)) (node (lf 121510733373595) (lf 16845176912) (lf 121510733373595) (lf 121510733373595)) (lf 3342687)) (node (node (lf 120409073868947) (lf 8412697181293080428596) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 1130525561388253192) (lf 106115288670369) (lf 106115288670369)) (node (lf 55531914428452) (lf 738667311682322444) (lf 55531914428452) (lf 55531914428452)) (lf 15301927012)) (node (node (lf 3615787041520735256611) (lf 1080987063388209206) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 14497136776) (lf 1130500273828397082) (lf 14497136776) (lf 14497136776)) (node (lf 62129789599792) (lf 101165136936982) (lf 62129789599792) (lf 62129789599792)) (lf 8265096191712208519192))) (node (node (node (lf 113261375897734) (lf 8486511165991677591580) (lf 113261375897734) (lf 113261375897734)) (node (lf 97318390292621) (lf 9150566957436944203852) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967054487) (lf 1130525564072607792) (lf 14967054487) (lf 14967054487)) (node (lf 3178761) (lf 104465953521726) (lf 3178761) (lf 3178761))) (node (node (lf 10671546515) (lf 9150611975841031946284) (lf 10671546515) (lf 10671546515)) (node (lf 106115288703129) (lf 1035951066711900256) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832803997) (lf 7010429355525432049672) (lf 14832803997) (lf 14832803997)) (lf 83571943850008)) (node (node (lf 88521223397517) (lf 8855473082258443518004) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 1130500272888872972) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 972854491232206860) (lf 131407143526567) (lf 131407143526567)) (lf 9150287705672744402968)) (node (node (lf 10773132750418740527108) (lf 16643981366) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 1103486373048336416) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 882806692772347936) (lf 2056437) (lf 2056437)) (lf 1026904285038542872)))) (node (node (node (node (lf 1409359877) (lf 774704904928591900) (lf 1409359877) (lf 1409359877)) (node (lf 161631833481250) (lf 9150611983537613340730) (lf 161631833481250) (lf 161631833481250)) (node (lf 1062970472097415308) (lf 1130514568150859812) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147495) (lf 765702103586127908) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 810742494550982700) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 8486484175180238897236) (lf 1450033) (lf 1450033)) (node (lf 1549304248486494232) (lf 1130514569895690302) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3211559) (lf 999903577189777470) (lf 3211559) (lf 3211559))) (node (node (lf 119307280507017) (lf 1116991671687888948) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004372998078634) (lf 1117019159479009382) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332220182560) (lf 6494019600652427411464) (lf 53332220182560) (lf 53332220182560)) (lf 98965106638900)) (node (node (lf 8191210140627843104918) (lf 1008911876090232886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295801989) (lf 1103489670777962516) (lf 14295801989) (lf 14295801989)) (node (lf 60480320782378) (lf 909828289731313684) (lf 60480320782378) (lf 60480320782378)) (lf 9150395792063801491480))) (node (node (node (lf 1122439) (lf 1008892084880850972) (lf 1122439) (lf 1122439)) (node (lf 828759099600830600) (lf 954868681233039424) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12470404363979179180050) (lf 1130522264866586662) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 9445854497302812229816) (lf 999900283486847014) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86321931657363) (lf 1080958476085542956) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 126458065109076) (lf 3959857203) (lf 3959857203)) (node (lf 136903762026649) (lf 138001997692998) (lf 136903762026649) (lf 136903762026649)) (lf 3227975)) (node (node (lf 1269787) (lf 918833287144243252) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 1130494775062216712) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459523) (lf 7453151215494289850380) (lf 7181459523) (lf 7181459523)) (lf 13691314252)) (node (node (lf 123708011454617) (lf 1035944469373550646) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503843527) (lf 1103489670912180246) (lf 15503843527) (lf 15503843527)) (node (lf 131957436235950) (lf 7969714098252183502870) (lf 131957436235950) (lf 131957436235950)) (lf 8412580072309605793816))) (node (node (node (lf 112711552966797) (lf 918820093004709916) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266125508770) (lf 126456722931776) (lf 102266125508770) (lf 102266125508770)) (node (lf 46734747664404) (lf 134701583761450) (lf 46734747664404) (lf 46734747664404)) (node (lf 17249018081) (lf 8781505956480817807402) (lf 17249018081) (lf 17249018081))) (node (node (lf 6641530511650192507012) (lf 8486457131592242069548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 126458467762266) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 134704670769240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3342697)) (node (node (lf 981886983818403986) (lf 8412724202890844700724) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1153027620231119024) (lf 1130534357481406472) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099004218327990436) (lf 7969759128750899150860) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 136348502524010)) (node (node (lf 15235063971) (lf 1080989262411497526) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 137999044706330) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507124990128) (lf 828750302701420570) (lf 132507124990128) (lf 132507124990128)) (lf 8855392002071987912728))) (node (node (node (lf 663565) (lf 123155772080156) (lf 663565) (lf 663565)) (node (lf 130303739076749) (lf 9150593979034708475980) (lf 130303739076749) (lf 130303739076749)) (node (lf 16577716423) (lf 1130534360165761072) (lf 16577716423) (lf 16577716423)) (node (lf 3178773) (lf 999906881764573252) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 126455380754476) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 1117015860944126048) (lf 12953526425) (lf 12953526425)) (node (lf 15101321435) (lf 828744803935240200) (lf 15101321435) (lf 15101321435)) (lf 1026904286984699928)) (node (node (lf 121506840682637) (lf 12080463924) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 1130514566540247052) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 7010438369321756573716) (lf 135805189808295) (lf 135805189808295)) (lf 7084324427007554584600)) (node (node (lf 15369281699) (lf 8043699252721969889338) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 1130514567882424352) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 855771895499833376) (lf 2056439) (lf 2056439)) (lf 1035911484293300248))))) (node (node (node (node (node (lf 1204357) (lf 1116976278525526040) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 8855392020763685584954) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871749) (lf 1130525562998865952) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056403) (lf 7969876233336327274528) (lf 2056403) (lf 2056403))) (node (node (lf 663585) (lf 125354795368476) (lf 663585) (lf 663585)) (node (lf 1062946280693858444) (lf 9150611993433217990732) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568621060246) (lf 138002266783818) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3277079) (lf 12348883024) (lf 3277079) (lf 3277079))) (node (node (lf 18143619751945) (lf 131952938975276) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 1035953265735155812) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 6051252706886319079432) (lf 14967070927) (lf 14967070927)) (lf 10201653272)) (node (node (lf 990879889489035404) (lf 918836583665713206) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940565910645915652) (lf 1130488178797658132) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720617126) (lf 828750302298767380) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 8855211858086892765208))) (node (node (node (lf 4630683653) (lf 7084360458003596869660) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1080966172667363386) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 1130496976098770982) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 7969849213937586257956) (lf 2023655) (lf 2023655))) (node (node (lf 29138736029715) (lf 8412526040109193527340) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030849709) (lf 1008922871877861460) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564368537) (lf 1130514570298343492) (lf 14564368537) (lf 14564368537)) (node (lf 3195179) (lf 999906875724660804) (lf 3195179) (lf 3195179))) (node (node (lf 101715094446217) (lf 9150422829054728552500) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 16107044970) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1071957875511640072) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1116991672695062580)) (node (node (lf 53330676293657) (lf 954875276826345526) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377182341) (lf 137998642249748) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 7969849205141493235732) (lf 15906676941) (lf 15906676941)) (lf 981868287690719256))) (node (node (node (lf 145137145552900) (lf 1116978477548355612) (lf 145137145552900) (lf 145137145552900)) (node (lf 101166882259080) (lf 119859653066816) (lf 101166882259080) (lf 101166882259080)) (node (lf 1794259) (lf 1130534359494672422) (lf 1794259) (lf 1794259)) (node (lf 2105595) (lf 855775195645329446) (lf 2105595) (lf 2105595))) (node (node (lf 117110136283283) (lf 837764095804915756) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 131955623329876) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 134703731245130) (lf 52232909840411) (lf 52232909840411)) (lf 3342675)) (node (node (lf 120407194837147) (lf 8412670159695316156468) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362469408) (lf 138001058430984) (lf 4362469408) (lf 4362469408)) (node (lf 15504007331) (lf 6493929530858903093260) (lf 15504007331) (lf 15504007331)) (lf 14228185172)) (node (node (lf 1008911880453062808) (lf 1035947767908483126) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13356277897) (lf 134700241584150) (lf 13356277897) (lf 13356277897)) (node (lf 1974385) (lf 7969732112650693017622) (lf 1974385) (lf 1974385)) (lf 7822338305145354944536))) (node (node (node (lf 918828892453707908) (lf 8486457122796149047324) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 24741897609229) (lf 136352327729216) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 1130507971886301232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1157561459784024256) (lf 972874282441506864) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 7822230220957885309060) (lf 9150566939844758159404) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098977826827436180) (lf 131956025983066) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832853205) (lf 5460866824533992112136) (lf 14832853205) (lf 14832853205)) (lf 3309935)) (node (node (lf 15944730714125) (lf 123157382692916) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1130491476795719692) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 882806691430170636) (lf 61029942616103) (lf 61029942616103)) (lf 702645108377616408)) (node (node (lf 15235113123) (lf 1117019159478976566) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 1130493677161185312) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 828752502127362080) (lf 974931) (lf 974931)) (lf 8412724187497681911832)))) (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 981886980462428218) (lf 15369281669) (lf 15369281669)) (node (lf 121509793800333) (lf 1103475378200330276) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 972865487422292000) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 126457528238156) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 138003206307928) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 130854232637544) (lf 3195163) (lf 3195163))) (node (node (lf 396334361072533512) (lf 954862082686631988) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 34088820293674) (lf 1080989262411546724) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332690018385) (lf 7969714090555602108424) (lf 53332690018385) (lf 53332690018385)) (lf 1116978478555529244)) (node (node (lf 14966595743) (lf 1026922976333217846) (lf 14966595743) (lf 14966595743)) (node (lf 15369543875) (lf 1130493676355878932) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642343) (lf 8191075026037589147668) (lf 66528037642343) (lf 66528037642343)) (lf 7527082313574408159256))) (node (node (node (lf 13221568645) (lf 8855247889082935050268) (lf 13221568645) (lf 13221568645)) (node (lf 12416589991) (lf 131953878499386) (lf 12416589991) (lf 12416589991)) (node (lf 7583965261) (lf 138001058676774) (lf 7583965261) (lf 7583965261)) (node (lf 8121139304) (lf 828759099599880230) (lf 8121139304) (lf 8121139304))) (node (node (lf 46731190542357) (lf 918828887084285996) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460909) (lf 1026937270387376212) (lf 12953460909) (lf 12953460909)) (node (lf 2040025) (lf 1103512763743715396) (lf 2040025) (lf 2040025)) (node (lf 3350935) (lf 122052770775120) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007049) (lf 8486367063997741006900) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691405471) (lf 1103463281693196296) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564909216) (lf 8781623031379431981064) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 125353386082358)) (node (node (lf 123705863954589) (lf 112157300195382) (lf 123705863954589) (lf 123705863954589)) (node (lf 179227241013314) (lf 1130491477466808342) (lf 179227241013314) (lf 179227241013314)) (node (lf 1957999) (lf 999880487445594132) (lf 1957999) (lf 1957999)) (lf 83569997692952))) (node (node (node (lf 3020005381) (lf 102265050841116) (lf 3020005381) (lf 3020005381)) (node (lf 1342130966025822242) (lf 123158187999296) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14698569875) (lf 1130507971483648042) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 855785095679164458) (lf 2105581) (lf 2105581))) (node (node (lf 99516071190661) (lf 864785693569187884) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 123159932829786) (lf 1482805) (lf 1482805)) (node (lf 50033282596890) (lf 134705073340496) (lf 50033282596890) (lf 50033282596890)) (lf 3342681)) (node (node (lf 102815008776339) (lf 9150539922645040398388) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691323553) (lf 1130514566271811592) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 828750301761896460) (lf 57731139018789) (lf 57731139018789)) (lf 1035953267681312868)) (node (node (lf 2886000675) (lf 1026943867054456886) (lf 2886000675) (lf 2886000675)) (node (lf 118760544960648) (lf 1130493676758532122) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129454063665) (lf 855785094336987158) (lf 62129454063665) (lf 62129454063665)) (lf 918817893981454360))) (node (node (node (lf 1433759) (lf 116558702215196) (lf 1433759) (lf 1433759)) (node (lf 24741830492172) (lf 8855392030659290234956) (lf 24741830492172) (lf 24741830492172)) (node (lf 14564352199) (lf 134701986218032) (lf 14564352199) (lf 14564352199)) (node (lf 3260675) (lf 909831590682116158) (lf 3260675) (lf 3260675))) (node (node (lf 152835740327954) (lf 123156845821996) (lf 152835740327954) (lf 152835740327954)) (node (lf 531458844581576726) (lf 8855464099248444571744) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15101305037) (lf 5534689829625983565832) (lf 15101305037) (lf 15101305037)) (lf 702645113813434392)) (node (node (lf 15944663597068) (lf 9150611980239078457396) (lf 15944663597068) (lf 15944663597068)) (node (lf 13624713411) (lf 1103475376589717516) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 1071957875780075532) (lf 65428391780423) (lf 65428391780423)) (lf 8486204919017992585240)) (node (node (lf 55528894275619) (lf 868406) (lf 55528894275619) (lf 55528894275619)) (node (lf 119860593524939) (lf 1130500274231050272) (lf 119860593524939) (lf 119860593524939)) (node (lf 679987) (lf 7010555469509138186272) (lf 679987) (lf 679987)) (lf 9150593950447406153752)))) (node (node (node (node (lf 1597603) (lf 7822194192156302082076) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 8486511182484352008250) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062962225558880396) (lf 134702523777060) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 828753601907441700) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 9150666010240467468316) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 9150666036628746534988) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 138004682702958) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178789) (lf 891817186803892286) (lf 3178789) (lf 3178789))) (node (node (lf 119307280507029) (lf 1035926877187260468) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911276715) (lf 131956697071716) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332622901328) (lf 6493992579054663139336) (lf 53332622901328) (lf 53332622901328)) (lf 1008900883591462956)) (node (node (lf 12819095703) (lf 1116994970222805046) (lf 12819095703) (lf 12819095703)) (node (lf 15369609413) (lf 134702523645972) (lf 15369609413) (lf 15369609413)) (node (lf 61030076604459) (lf 828759098391920660) (lf 61030076604459) (lf 61030076604459)) (lf 8486313005409049673752))) (node (node (node (lf 11074183301) (lf 864776894657511452) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 112163071557696) (lf 11879620745) (lf 11879620745)) (node (lf 5704933443) (lf 1130514568285077542) (lf 5704933443) (lf 5704933443)) (node (lf 141303956054201) (lf 909828290939273254) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 46732801122309) (lf 1026915279751790636) (lf 46732801122309) (lf 46732801122309)) (node (lf 1080969475564880044) (lf 1035944469642133588) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709622493337) (lf 1103500669249847366) (lf 123709622493337) (lf 123709622493337)) (lf 3342661)) (node (node (lf 7969822186296669536392) (lf 8265060178308352278580) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565935485086) (lf 1130491476527284232) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181475939) (lf 828743704692031500) (lf 7181475939) (lf 7181475939)) (lf 1116994971229945914)) (node (node (lf 106113677893785) (lf 981901273039798326) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630403) (lf 134702523662358) (lf 1630403) (lf 1630403)) (node (lf 132507192058063) (lf 828750302432985110) (lf 132507192058063) (lf 132507192058063)) (lf 8855274908481676066840))) (node (node (node (lf 95118293049477) (lf 8265060165114212745244) (lf 95118293049477) (lf 95118293049477)) (node (lf 837765199746654370) (lf 125357211287616) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48933972254741) (lf 138000118448170) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941725) (lf 7231979454286396899370) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670533) (lf 9150503889449974857772) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140413874196) (lf 125358956118106) (lf 29140413874196) (lf 29140413874196)) (node (lf 122610245066907) (lf 134706147213392) (lf 122610245066907) (lf 122610245066907)) (lf 3178857)) (node (node (lf 837756402579759250) (lf 981883681927544884) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 141300197695665) (lf 134699302060040) (lf 141300197695665) (lf 141300197695665)) (node (lf 57181383196708) (lf 828753600296828940) (lf 57181383196708) (lf 57181383196708)) (lf 1080990363466727526)) (node (node (lf 11208532131) (lf 15033172022) (lf 11208532131) (lf 11208532131)) (node (lf 14497120392) (lf 138001058578458) (lf 14497120392) (lf 14497120392)) (node (lf 62129386946608) (lf 7969849206241004863510) (lf 62129386946608) (lf 62129386946608)) (lf 8412670144302153367576))) (node (node (node (lf 106505) (lf 1008892085552283676) (lf 106505) (lf 106505)) (node (lf 95119232770189) (lf 119860458373196) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577667271) (lf 134701986414640) (lf 16577667271) (lf 16577667271)) (node (lf 3211529) (lf 1071961177267748926) (lf 3211529) (lf 3211529))) (node (node (lf 711652314142883974) (lf 125355869110316) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622745) (lf 8855473106447699329120) (lf 12416622745) (lf 12416622745)) (node (lf 14832738461) (lf 7969660047360073564168) (lf 14832738461) (lf 14832738461)) (lf 918817895927611416)) (node (node (lf 86322065875085) (lf 9150620987438333214772) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 138001058463756) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 76972793921548) (lf 127008828350631) (lf 127008828350631)) (lf 85772107743256)) (node (node (lf 10773348923200854310916) (lf 8043645209526441345082) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 1130507970812559392) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 909828290536620064) (lf 2007267) (lf 2007267)) (lf 8855464059666025971736)))) (node (node (node (node (lf 2483101701) (lf 8855211860285916020764) (lf 2483101701) (lf 2483101701)) (node (lf 161635054706722) (lf 125356808634426) (lf 161635054706722) (lf 161635054706722)) (node (lf 13893198023) (lf 1103500666968145956) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7969786163542802956324) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 7527082324569524437036) (lf 12013723795) (lf 12013723795)) (node (lf 4362477613) (lf 981901274113589332) (lf 4362477613) (lf 4362477613)) (node (lf 1549304248956297240) (lf 138001460625470) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3227943) (lf 8191327250706466537534) (lf 3227943) (lf 3227943))) (node (node (lf 119309428007063) (lf 12080037940) (lf 119309428007063) (lf 119309428007063)) (node (lf 1126004372998078618) (lf 15435907174) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025179297) (lf 855785093397463048) (lf 123710025179297) (lf 123710025179297)) (lf 954862086109429812)) (node (node (lf 1318945) (lf 1026926274868150326) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 1103490770289606676) (lf 15369543813) (lf 15369543813)) (node (lf 58830449360938) (lf 101165002522644) (lf 58830449360938) (lf 58830449360938)) (lf 98966247473176))) (node (node (node (lf 1237127) (lf 1026906483658768412) (lf 1237127) (lf 1237127)) (node (lf 101166882275492) (lf 8855392024062220468288) (lf 101166882275492) (lf 101166882275492)) (node (lf 1745107) (lf 1130525563401519142) (lf 1745107) (lf 1745107)) (node (lf 1121531563521802424) (lf 101166210678822) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 99516071190675) (lf 1116987273641377836) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 1080980466318524500) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 1103512763877933126) (lf 16711950553) (lf 16711950553)) (lf 3260743)) (node (node (lf 50031738724379) (lf 9150503893848021368884) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738289045536) (lf 1130496974085505032) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504023779) (lf 666609716033650700) (lf 15504023779) (lf 15504023779)) (lf 1008922873824018516)) (node (node (lf 864779649745649816) (lf 116555346772022) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1892551) (lf 1130512368188047382) (lf 1892551) (lf 1892551)) (node (lf 1080995317645164718) (lf 720658410730946582) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 864774698452910104))) (node (node (node (lf 94568470126724) (lf 9150503880653881835548) (lf 94568470126724) (lf 94568470126724)) (node (lf 102266259726498) (lf 1080969471202246720) (lf 102266259726498) (lf 102266259726498)) (node (lf 48384216432660) (lf 138000118644778) (lf 48384216432660) (lf 48384216432660)) (node (lf 17249018049) (lf 93465468338218) (lf 17249018049) (lf 17249018049))) (node (node (lf 7822122132367603810436) (lf 954857686116761644) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 1080983764853407834) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 138003608305758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211631)) (node (node (lf 981886983952621714) (lf 8486511179185817124916) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1153027620231119008) (lf 1103463281961631756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9003074083391570215076) (lf 765688909446594572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1106026)) (node (node (lf 11476983971) (lf 1117018059967332406) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1130525562596212762) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153054011731837104) (lf 7010483408616565243930) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 9150539907251877609496))) (node (node (node (lf 270345) (lf 8486529180390187106332) (lf 270345) (lf 270345)) (node (lf 792728653582860428) (lf 123158993305676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966907031) (lf 134702926594110) (lf 14966907031) (lf 14966907031)) (node (lf 3195157) (lf 1071965575314260038) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346069) (lf 1080958476085968940) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711688377) (lf 15033253984) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195727) (lf 7010438362724686807048) (lf 123710025195727) (lf 123710025195727)) (lf 1035911486239457304)) (node (node (lf 720662262378037388) (lf 9150666023434607001652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042086981) (lf 137998105182220) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 7969669061156398088212) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 7822194189957278826520)) (node (node (lf 99517413499043) (lf 9150503897146556252218) (lf 99517413499043) (lf 99517413499043)) (node (lf 43985633099844) (lf 134700912476192) (lf 43985633099844) (lf 43985633099844)) (node (lf 2023651) (lf 7969849211738563002400) (lf 2023651) (lf 2023651)) (lf 8855473066865280729112))))))
set_option maxRecDepth 524288 in
private def p33640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31442e585b118be098c47e4c51920e098c1348c5316e2317c2b9802b1612018c2a7840918a10c3632286431f050a8e324856f061a23f415182809817190c7858cc90b96159c584854f078e329a186c26104c63d6462a424f8c8a0cc4127869f061a23e47ab8c0a9f070a4c12f801707e63e0603883389eaf3e047d28f569f030d2c7ab82931f0d3d5e3218f0b0c8a181c2fe833903361232605cc5505470a4c2d98f82849f1a7c6058c871f12302c7a888f9185e17f430286431e16162432486470bbe32142b98b1b0546093a605c69f11f23e247a886490c8e18142fe834b0bb616047ab808518153dbe3218f0b19693d5e3218c3718863c2c2e58c350aca2c6a5f0c08501022cda34fc8f91f123d443708be10d3e165c0428f5d0696302e32486470c0a17f42ed85811eae302a545c2f305a625f234fc8f915163d6434f4a8b97c223e43248a8b050208e40408b3e95173dec3708f5111f23e2432486470c8a190c30285fd0526097c2d980131ede02145e685db0b02302c2e5856715b63ebc58d83dd00ba2a2a7abc5cb0ace2c6a5f0c8f916d702246454ad984c62daa370cf89185e3e2432286e11eae2faa370c08511f116ce3228f8e861b3e04186456f986e15cc658430d8b663e24186856f186e3e247a886431e1615c661a8565188515be7a885b3061a190c2b3856f1e1633222b7cf510adb15cc2b38cbc861b065c7ad85b31f123d441868bd10ace2f82186cf510dc216cc7c4856d061915ae0448c38861b165c56c8c3f08fe30d42b7856b0b2e0c322b6cf510dc2165c2d985710ada0c367dd84c90be20c3476f4fbb8c862b8a7d3ccb508fe334256cc643098e2b8a370c69f11f11a9e019805e8b6723e42d98f810d3f022462b45b3832e3e9c23f8f5b1ea223e47c485b31f76165c1278bd10d3e30fa127c1cf1f2a093c34e86ed0d4d1a7e7a88f8911f23e9c7dd85970c8618142fe84c70b022b622d9c2a30b6519b60dd83628b6711fc7ad8fbb0b2e16cc370866d0d3e3ef47ca8c3e9f7b192432385db0c862b7c7ca84c717a13eee3218f0b1f7302246614f9f8c8a3e7c58d4fb781022d3a7dac03500c53ece015805e9f6319145124faf8c8a190c56d8a23027e222a7d6c64b1f5700ac01681849f53022403d8b7e9f03065c7c04fa79f1217f430285891ea223e432486470bbe3e4c5904fa5852631327d1c3af1f431a8c36986c09f3b072412f4f95839e087a47cc8f9168601fc7ca8bee91f33e247a88f9d1f0231946158c4b039e192432386450c0a17f411c85db0b0231e41408567043e1a7c33686e118e2172447c85b31f3f092c5114f9d831a2fbc0438c709f370dac1d94f818c8a3e027ccc29304bd3e563228f9506613e5e2b38c789f2b0d2c6324f938b9a172c66a4f918b9a20327c7c18d067132e67858cb89f1b02240408b529f130a5c3228f8906713d3e0bc8f4e9f171bac3414f89831a3e245f7807f168608cc6324f89831a02140448c009f0f02145f646938dca1a4a7c2cc6d1f0702145fe4f738c8a3dca7c0c29306713dfe0ba8f749efb1bb43474f7b8c921914141828705263de60ec825e8d731bac35c4f77831a1914146834f06693dd6322864302b53dce1a483309ee319b434280ec9edf064c7a34f6d812a03da7b5c21d1ed31a1c37286a08cff1bb433f4f518c8a3da40c68f509ed30ce41468f6798fa3d960448cd89ec7191419c4f618a6e16627afcf0b09193d7632283309eb719143218f529eb31914149825a9eaf0d2c1984f55839e08727a9c09d02bd3d46606808719b13d3e018805e9e9b33047858cca9e97192c30385f5073611927a4c20d152d3d1e322864302bd0cce30285fd0b010cc6199806f06613d1630b839509e611920f1c1e103c618427a1c613097218e27a0c1a30a313cfe09f816a9e7b184c32d863a9e77184c32d86389e73077400c4f338c2610fc2528f329e6f10d426642fb81960bea79ac1a706853cce06c846685f7184c16282fb05c53cc630b843f094e13d406684669e5f06941a14f2d80960f52795c6130c713ca60dd85309e4f191418f832105960962156c2ad00e93c9600980150a913c8e0f3829504b13c8614982569e3f0a4412c4f1d886a10ec78dc38300061ac437586689e3318542ac865708c93c5e0ed81d906453c5618f832303b23c4e14982589e23194427781c71e1f07040c6835c9e1b0b7404c80dc89170dd42454f0b883e0dd41f94a978c320bcc1704a8d812a0372542ca85152e162c2c88a8c952f2a5c2c68a8a950b2a1c542858f1501190632e8640864719141914f0980e20702783c6bf1e0b1b943434f03858a0b82780c18f0a153bfe036801883bb076c0ee86109dfb10841f94efb8c4a18e277cc18b023206fa77bc5d90bc60a3c77ac42900e93bce27784189de317fc30584869ddf197c3204eed831604640e04eeb812a037a774c4ef08393b9e03481c29dcb12fc3204ee38c261902770c06f03853b7e3228a2a9dbb0a3c2e1448b883e0faa242c48b0c02121276dcb4f098e2d5276cc619041a1582101c2170406006276bc61f1dab125c3184ed389ee1962768c3dd09953b3e0ef82569d9b181c2fc8ecb8b563b2627786589d8f0f742674ec581420562761c61f0c613b06221844500313afe3188ebd8bd20b4a75dc4bb0f353ae615f8329061d3ade0ef8291044d) (ReplayFast.packedGroup 6 0x1bc7af830b1ef216cc1aa89a48b6731347c18c18875f0c4c2d98bd900fe2fdc5e880e900de2f7c7e0833f1fa232047eb83af194a3d74038806f0b82171432186050bfa19142c28f0b193a131c4fb8a430562096c466824b189d0ebe1898bd913f203a4037864301023ef47e9821f0d461b4c36083af00ee32745bc84c71f3e290c2cb8c4e9faf0d547aec0811f7916ce037807f0b663d745f9834901022fba7eac25f17d92f7e0c7819b17ed0cfe03f8bdf067d0ebe03886431e160fcc1d78c9a9fa7159c651433f81020cfa7e8c9f901263f3e10e86898d461b4c34480ee9f8332842d98c0697bf2f4403f83131f822f7c7e68fcf010231d27e7c2eb0c8a2664037830b18b63e7c03b8b809f9b0bac0c7809301de1a1c37286a11f392f7e5ef818f17993f061758fc11f870c4c0418bdc9f8303a427c8fc30c8617f430384c7091a020c7858cc29ebf19144cc4bd180fe03a4189806f0c8617f43038bd117d616cc0c78c31187e3f047af8fcb8c8619147e1832914293f263218a469f8f0d546174fc180fe2fac0c78c3f00de03a42d98c310bfa0c4c5e886430c8a181c7e08c27061628547afc4c71ebe30da7e0c07f17d6063c61f806f06262f4403886430c8a097c00b83f3186e131c5238c2f06aa020461549f980de19140e481cf13f13dc60a08f710d212d9e5b38f5917153efe03f808318010c4e7df8313031201147e0807f17c208bc5f74fc180fe2fca1d7c365075d3efe0c48f5b1f8206240228fbf00fe2f845f74f9d80de19147aa821d1f3a2fb27dfcfbf031201bc03f807716ce3d647cf8b8b17da03f40468f551ed203aa7e2c3bf0b093f0e32189cc8d5b1b943564fbf9f7e06247ad8fc180fe2eba7dfc18903260bac03f8bf69f7b319c1758bb49f7719141468ad89ef3191460a8f7918953ede14785c49f5f3ebc5f14f8383b23e0a7d7c30b18c13e960ec8282944702545114f9f8c8a09d412d4f8f851e1762189c07f00ee2fac1898b6c9f0f0e3c1014f838c8a09cc12e4bab8c0a17f45d54a8195a20f745404f638c8e19242ec4f478512097a76fc6450fb53b6e247852a984709e435347db83be0a4412f47718ee202b405888688ee31f6c05a877097ab1b4c3384a8b8c8e0484093835e94bf16bc2c44a59877e123247cc435092a116a19dc2bd05a902e605c8a5911f22f5419d8c6714be02145fb4a5f8676319c0c48f7f00f62de24fcc25f189d0cee32386490676240c4fc835d06c20bcc0c48f7f050e3b7c4be82bd15150cee19d8a5f1dbd307615e831493f319144fc4a278b9a289a5eaca59179f2f540448bdc93f3297c4fc48f994b223e460e8bd494b302e452c88f901722964322833106922f5a52ccedf14b2308c52fc9ef0652298a52ccbcf053a328c1a086050bea08d4324855b1db608bc2fe88cf14a20ac41528a5f0b162eac52c4edb855e0bfc15a88ff11e616444804bcf979e308e1578902979f298c76f8c81065227ba5d5c5810b0a109c2e040b981723b7a5cdc1bb06c10c263228308970f076412e4ad983260ce2184c25d04b6004c0378f46817302e41848315057e27ba184c9ef06120c9c13085f50c0a191c32483290ebe298c56c8bd7045608d417982fd17a22f541b0897d10120bac1328bab16ca062c07b80331e9e004c0318b87043202c42ac83a115852b662fa86090c0a19245e78a9712fa07cc2ad8b1286130c2419385f50c121814323864913de0ca45318b9b152e25f476d82ff16522b640c48361056a2c9c2ad8b1303e616446114ad985fa20243048a9712fa3d6c2fa86430c0a1924322815f012e3d8c2ad8b1303e62b645f34f6384920d547bf830d16ea099c60a4edb8c8e0d7c0c48f7f16ee099c60c4b9b8c8617d430485fd0c8e19140f58a8b06be062431d815f02b62ca404b81b703760b8c4048aff173625f2545c1eb15152e6e24b8ebe862706247bf42c38b1a18ba05cc31106260b0c15f82bd01711a0e7a7836281733b6c05c88f9166a2f5c11d823917aa098c5e740b984c22f645a58f5b17763d8c5bc8fb31eb205d45cd8bf701f63d6c5dd8f59173603ac34186870dd61b9433e86a101723d540128c31045a306a7b1c26704ca306c11b8c669db73b6c5ec807f17ee06247bf807716f13d6e0c88f5a8173190c3228f59173602e40b0815d000e017a7acc6430c8a025c0bb815c9db719147ab88f91db60cd40c6807f17993b6e5eb82f3123123e67ab864503263b6c47c83349eaf0a6c146824e91f3064c32288f905520ce247cc19311f20a6c7b14edb8326191414e824f05360ce25edc2bd06212f4e5e9859717b5329e76d8b3498bf16142e24c518852142a60ec29d0c8e1924127829b1ec62ec60388b8f8bc617025b0cb8f17622d840b18b64976305a40b28b86971f2e2c5e6816716cd2b665c780fb1761288e01f819701ed0c361868ad916e11b863218c551e16314a34fc08100f62cb2186c26904ca3042151c643169e3c2c5a6424f8dc223e45b5824f0d3e3d4447c8f890c92191c30285fd054608e42ed85811f6e07ac32286431e1615b418688fd040a3e4c511897518170af4169430d8c863c2c2b6830d1642172c7d8824b18bd0a8e127869f11f23e247a886490c8e18142fe85db0b020a8c60e8c23061a172c2b3828118223e7c47e42a38c0a17d4324855b0482302c151830d0502)) (q (ReplayFast.packedGroup 6 0x2ccc7ef8b5c8d430f845e983af06262cfc6278c271766024c17580ef0d0e1b9435082371822072c10e46bd8c861b844e6468f8c0a17f4629858918c227a21f0c3af07c2010c213828f00e910c611d8c808857109c03a43e18bfa181c7eb848c875f192c3238ff707c22f4c64c842b086211fc1d7811919c211e47ff43af9fee0f845e9842b086211fc1d583af193a32e4652859719422fdc32586430c8e14b464f851315990ebe23f83ab17a60c2c3478f5d17b20eba347c47f07563d347bc4431993200fc074864b0bea18142fe86470c92181c2c48c0d023233840e28ef90d8614340b08fad090608dc27c855b079a176407b80150116025423383a907ea10c41858f89193910c67af81410d221a3c37486ed0d7a1b147ec8431197a17246604ce1807e32c61548074981b192c3218647181a327464d8fe3098e33846504c0d8bfa18142c4830b181a30dc6588ccb0ae63ec27d3c2ab00e9303632586430c8e3034670c50b08ea14c2606c30b0c8a27dc7fd8ce088570f847fb8c0d0776326408c842b0a0607141aa82b5190e17f43028589198a3e266188c9f194a328c2b685970b922c6a662c645061627dc64b4c0d97fa0f847fb8cc509f23ff4074830b181a3d7e7c48fa6981b3d740438c0c998b3d7c64e8cc506162f627afc6470c9614b47af8ca11eba33827afc643098e3f9c7bc8bf7194a144c2cb8acc99330c4c32186050bfa191459e8b4b169e2d741858597141e329c23f85891ec62d321f0c03f051e01d47f4828f062618142fe86070852109c1f08b350906326436143e1884e10a47f483130bfa181c7af83e116aa120c361835519213d7e18985fd0c0e2d3c2418fcf0d87046425481c487c3109c7f4828f1fee18142fe84c707c21bb435d86d10d86046427d850d038a326615a8b798b0a16f2361c42706262f445a643e1898e109c214864b0c8e1b0c7af81191ff6327c64d836b07c20fd41fc83f716f23264015806307960abc7ffc52703893d7e26383130c8619147af8b4a9fd33fa45ee808717993fa67f48ffe980f301c0438cd09fff0a3c01f80749fd33fdc2148ffd17fa3fec60380871fd12ff6661808717f93ff664f808717ed3fee2638f789ff30c4c59b808716a53fde1898b3f047631327facb3504762f5a7f9c3131f92329c11d8c871fe3131c6484fef975616f27ebc42918bd2e3e2148b8e9eef3ddc5e54fcb8a3e12227bbc5971765285650a8bc098c331842b98c26942b0bac4f44313942a0c4c03f8077010630045bf8f7f17b92856040808318e2285403f8f76942b285404080770106190c3228c71193e3d7c7eb4fc99f963f221d7c643075d3fb62c08adc9fd7190c5734fe9885233427f3c6430c8a327c7af8c569eef0c4c1468645066a0d247bb8bf29fc732947f18c309fcb15cc56e4fe38c8618142fe83ab0ae6162456e4fe1851201d27edc03500c12db66138cd516d93f661d583ad07620d941b58fbf0ade332a7eacb7919aa313a50aca151fa93f361468338971f191c3248b8e9f7f190c1f94f6f8c96192402683f9083219145004a15942a0c4c0408077010631c47eb830b1f7e3f647ed8f6f1f993f7e1758fdd8b2e264a7e6cfd909f2191465a8cc31f4e30e402182eb1f9a264c2cb8cd89fb3109465a4fbf942a01fc03b808316fe02046388fd706160c4c022864307563efc2858fdb1fb20fbc60084090a3e0f3a7edc041051601d27dfca1508423efa7ecc3ab18be3e266618cd90b2e3e227ebcb7f19aa315a7e9cc6119aa2e1262fc6050bfa317a7dfc08300ee020450a8fbf198631c45bf8cd51eba315a7c4c3ab0c0a17f43228f8918713f3630285fd051e17147cf85849f4f3e9c5e14fc18066019a5c7c299171d317e1478c5e9f7f10a466c4f9f884a01d25e8c36b0759285650a8bd0944315945104f898b123d8e2b98a2099ab0a247cf4a159f7e28547e08f6319aa01fc0418c9f1fa63e2266ac30b0c863c2c0418cd91f9a020c3218f0b196a159466a4fcd8c0a17f43228fcc9ec73d8c7eac07f0102020c64f8c711fa73ddc6004f639f7e28547e0830b1fa6191451585fd0c863c2c3028589144a16c47b18a2e9fa7311c2fe86431e1618142c486431e1633043228a250ad23392652cf5119493f067e98fd505123f027eac08318ad3f4e04080770106315c6388f9f16fd3f4644c88950b62223a7e7c355190d3f362bf8a249f87332c30285fd0c8a16242b78a2497b3330c32586470c8a14b45ec8bfc9f7f2f447df828f1f83020c0408c709f7f0c4c3218a1508460fcc0088074942b131c50a4bd18106334250ac08319850cfe14a825e86270c4c0418bdd17a2190c3228a151f7e0634041833f0616327a19fc33f01063b7c62b4bd197a2020c7b78cc31f7e131c041818f19a12f465e88fbe9ef3190c3228f5f861628527aec30b0c8a27da5e2cbc5098e2f027a6cce1098e190c7a64cb98c86326c6508f0b098e3272370c6e1098e316a5f1c0710c96190c324805f00ca002c01a83f308252f460c5818f17a12f7e01a805e97b3144c50d4bd381722f4c5f14bd1875627e62fe8607091927de2cb8a2a919b01bc32281c9039e3f522d9c2b104b50ebe65c8cc4867f0cfc0c58fbe867f0cfc0418bc2867f01fc5e8833f075e02041758fc301260c9c0748313119a06742d981cb1f9d23367e68fc28b67) (ReplayFast.packedGroup 6 0x131c2b78239050203ba1b5c08918e90c3632586430c921914141841906d60c2c18683af18e2334413284c711890c3632482830c8619145ba8b81098e231418682390adf191c1ae8fc8875f190c32283f9118627f413284c718e90dae3218b7118b6315c26386888393006c0e44333895214c20e4c1c918e2021460041c98112021c5f740ef80c6104c1e5804f878e120a011c31316a602245a1401b8036008c0278bd319aa2d9403e8bdc809f2f740278cd500fa2d92027cbdd00de01c42e28c5f06262cd403486090c0a181c03e808716ca2f34015804f031603ba011c02306d503be0bc823701460ee40f48018809f01c403786a10b81008e0118313169e08ec64340238c8a006c03781c904be004c004864b01de063c66a81831f0609242fe856f00460ccc2fa86050c8e192430383af083217642c0855b07920f1c31c846507c22d342d9804f05d630e47b78b6c8b67192c0c18fd1027e2d847e48a8b01bd0f8632386490bb233645c28ce507f22a120e4c01b01de15bc011833303921914348830b13ee19243258c4717960bac1f083c7082503be2b7802306660eac077824919aa0eac30285fd0b022efa077c685061603bc2d94685984e2ecc17586bc8b67190c32289931316165c7a6456f803606640c586470ade08ec42b456f8c8e192c29683130c86329c5aa8b530d1e2cda011c01b00e201bc2e285c10ac6008c61b856f17821a1432285b318a91a161758093039e1a1a2b7c18b17f9008e00d807100de170432285b30ade006c1998023031e1a4418586851872021c5f546a185622f8a342c18f06261a84175868516651a86325864907c2104c1e38ff88d23063c62b808717d915c62608530809f19145d78bc30ae22d8a011c5fd0ade0ccc1d5801b0626192c3248607033a008c3488fc9194e1b84027830b07c2104c1e584868d2301c403785c1035a0acc5f140238c96192434884190d420c2c1f0804f05d6008a350c64318ae309c5b886e107f20bac4d4456f803601c403785c10c8a16cc00d819903160ccc1d586a1061615bc361818b0c8e131c7e4823b06bd1b0e0cc818b180d1a86323864b0a5a190c62b8bed0dc2316c347c513159d15c60b283f9109515be323864b0a5a0c4c3218645194e2d545a98b370a2628321f0c6430c8a264c4c583dd130d0cce199836b862610c2199c5fd003601c462f86050b120ccc61b8ccb0ade28540388c5f199615bc2fe86050b12192c321818b1f862b74185813f18aa223c66a81828667006c0388c5f0bfa18142c4864b07c21a3c0c786a10666092466a818306d615c45f5807916d915c61758baf00f22d8a1b5c36b0ae215b41b5c6430c8a26444e3813f10810cce2fe86050b121914199836b186a309c621830b0b2e2882350c5fd0c0a162432586430c8a311c5e58cc105d633942b48991138e3ebc09f8cd503062102347c9f907c3006c0388c5f0c8e062c0cc8b2d04760d7c7f88fc886d70bac5ec830b17650cce322868f06163f720e4c313167e0c2c36140239f8e3f2200dc01b06263fd200dc6a10c8a006c144825f001e191c3248333194a008c1d58f9f1972327c2ec8ca30b923faa011c01b04920ccc7ea8f831836008c61886a1194a3274322828904be072464d836b0ae60f845dd8093000619ac37686bb1f350f8661886a1194a326c2b985fd0c0a16241898b4b003609247ea8c9d0c8a0a2412f8013001e3354325864901ee106464f811302320fe40c28b6110b50cce350864500360a2412f800f19aa0924323864907c20eac7cf83af16f60ccc2ec8bbf199230dc6658cc3181b17245e2c56716412efe32386490bb2192c20c8691177e2d3402782eb1fd630e42e48c42969b2d344f785b113e52efe62382eb0c8633647e98f4d07f226a25bdc01b0c8a0a2412f800f07c23e7c0098647047603dc08c885786be3fca1f0c6a1003633541f086ab0c92192c66a8419075e17f430285890492215c5bd8bbf047630ba5dfc6490c9610641758bc316c62efc1fc8573151d2dee66a8249169a2dec5b68bc518712d363218b4d138d2dee2b98cb516f62f161fc89b4969b278c1ee89ac90af336403e8fd287c317f435086050b12191400d828904be004c0078cd50492192c32483e108320ebc11d807501ee044c08e81190a0606145b08c97169a2db461e8c3917d6145442b83f9190d2d366428bf31916323c2b9851510e90f86350864500360a2412f83e1165b17f430285890626190c59e8b5d169a329c7f246a18c8a006c144825f062617f43038b2d0852109c3508bc516691a8600d8b2d084e10a4322828904be0c4c2fe86070d422d2c5e2c3e109192cb632286c58512097c00780748d43006c66a86a10d57330c03e8b7c8d433f5c66a86450512096c35084c7055e3f22350ccd100fa2e02348c6490c9610643218bc517862d8c344c3f914ed0f86009800f0bfa181c07b811d09050ebe1898b5300fa2cb200dc313075e0f845e986a108621914185801b186e2f0417589988d0f1a24110401b86161b0c00d86c505d61a1611d8bb881df3de4027c4c7178a0bac61f401b8616190c322898b13263ddc2cb83df0126311c0e780ef0d0e1a1437286e90cde1aac3488003049a050400d804f04c2058402f8b84886310c45a54bd98c8a0bac5df8bcb1eee3d8a362cf5d188d1b0e1898645167a))) (q (q (ReplayFast.packedGroup 6 0xc4615f83109187004c10c485b818607ec00c485788ae02ea425c29b0b851bb60cd86d48dd7077410c46e98c32184c18246e7812a03da372c09301d91b86009809f05c6086236ec32706851b6e1b983710c211b5614d83368da7196c77146cf8b4e1aa61cb84128d3707d434d86a88d9b0864363c54100310726018817903911b0e21c8f1c8d7b184c77d46b789ee3c42359c6451e291abe3098ee48d5710b41ff421d8c26087234dc6e90d3519a63758668887b1abc21e46a38d5e1b72350c6af0da91a7e35786ce8d331abc35b46918da61b9a347c6d30db51a3637286cc8cd71bb433546858dda1aca339c6ed0d3110f6363843c800719cc001466f8cde000a335c66b000519a633480028cf713d479946418c261902338c0371e1918fe3098eee8ab718542ad42e58c320b92173c61905cd089e0208226863f191418f44678c2e119a26fc64309bd138632184e089c7190c27144dd8c86137207bc03f01ed156630a85588ac318542b0455d8c2a15722afc6150abd11b630b846c88d3185c23444658c2e1192235c61708d50b8e30c82e285d3186417442e18c320b8231dc6130c7518f6309863e864b184c31e43218c8a0c9218ec64506410c4e322831c81170f6404542a386260a8a31cc6231e7517d630c8f028b67010475b456f86262d3a2b5c31316b10f8601f818b023603da1efc18b007e04447b6436b811e058c0a041c980c2017c0e081c9037d0c262d58280843b12bc77d41c98cca3b2a077c5ab082503ae0c7851f038102e6328835c8117006c7dd864301162b8c04580eb0171022e00d8f7317ae006c1468645067201c419886430c0a17f407582b50b82022a075c01b051a191419c819b1ee63fc2045c5811ea216cc7f540558dd61a3200dc08b003606247bf805501d601ec5bb40eb86d60154632408b80aa0dac632808517e501561b5801b00aa31b404581891efe03ba045c01b06d63e1402ac13d01723d6c324856f046608e404581891efe3dd4143816102e60c247d48649050e190c6158b9516ea30546258fbd004a099c0e5821d11661a8c1ee86d30cf60152045c1c90c8e0d8409e80b91f920f7c2fa808b01d62fbc5f58be705d623347ce86a30da619c403d8b67011a0f82075cf5b0ad63d64075408b8bea190c322815f0116025c31c8beb17ce2e2c17581cb004a08740018bd50d4518e6321864502be025c7ad80eb810a30ac5ca8c151f7a072c7b580ea8beb3d6c5d78085176915be1898b4317c206247bf83130d3e2d0a075c08d01f603aa1b5c31306d608bc1188b46886300541d443e1804a000a1b5c01b062618e421881891efe04f405c8f5b0d0a0dac2b785f50c8e3d6c09e80b903123dfc34285fd0d1e18ec30282370c92156c1b582a9056a3fbc5d58c870c96192420c8b4d07c11a161aa823b0d0915be09e80b90c96192420c86ab0ade3f221b5c36b17711a3e1898b468d0b3f24189864b0c922cf45a78b3305d60f7420c89b48c730c4c218801b027a3d6c05c86471ff208ec1af868519aa192c32484190c711a167fc823b046e191c1af801b190e181430481e91f9200f47ad813d0172192c32483df07ba31345dc836b136a10642098f59005630bc0e78f550d461b4c338838b0032022c0018685171600945f34685810e322a31ccfc9190e0f745dc836b136915be1ee89b486d70bac617401b8626006c1b58b3504662f5a1b5c01b062618e400d8edf0c921a14347836b046608b41408c870ade2e3c662456f8616190c3228c651922131c462826318310dae347830b0d0a006c76f83130ade1a441b5822b168d0dae1898b430c8619243228b3905020daa348c313171e329a2b7c31316862d3c323864916ba177c2b7468f80363b7c1898b3f04663132342c01b04621a12344c18b00e91a1e00b83a88d0b0c4c1178b468c732d2c1198c808adb044c244456b810a01e45ba4023877e122200dc02300362f3a011c01b0046319c0448c9e875f0a542e241c997ee021463340238046006c7b3868516d6006c01181c9075e191c32485df0ad6063c7b386850d0e17d430485fd1f1a04ac11c81bf038a3e4c28f86390ada05e417383048adb1924143856c8d0f3e4c532456d853e241a2b5c6470c92177c30285fd06ba3d9c3428f8d0b023e4c2b586050bea08e4324855b05fe2cac58b8b2113e616342b682eb08fe2f22342c6470c92177c30285fd185631c42c08c0d18f1132626485f08adf0c4c3228b3f16a60c2c2cb8a26875f008c00d86050bfa191c32483af186e31b466585db0b021a1c66443af8c8e006c01186050bfa19242b783af187e176c2c08684875f15bc1d786050bfa191c32485db0b021a1466f86878b962f12342c643098e3fac57185b38b622b722b7cf65075f31d42638c7d1856190c30285fd1f2e3fb21b5c26311890c362a78b088047006c3228023052a097c007830d0c92006c01182950c8e2ec2186c075084e18142fe86470c92178c5bc40238036008c7dc8c6c81df01ec5be40238036008c32480ef08520c341d7828106d608e45b543af8056192c30285fd0c8e19240318413078e178c2c285ba86d71924140823918c90c36321864b0c9219141418419061a0c2c1b58c7116fe099446388c507ba230a1b5c07d01122dd2186cc4b00f62dc2077c0ef06d63342077c30d0056192c2fe86490c0e) (ReplayFast.packedGroup 6 0x1222809c6191da5404631390028b0f198c7ea45838b0e17fc2c1500f89e62fb2806c5ab1861402e21a8458a0131c6c39381f30ea5401e2d08558a00b13a476f4ffb807e00f47fd4fb18c4a3ec2800c043007a0f5264fcc9f0c4a12bc0368069008600fc800850aa007010c01f843f0911327e01f84af193d400622384889fff348c0818cfc9ff71c347fd8cf3007e00f47fec0fb19f93fee01f870d007a342a386c70d0202041c6bd470d9b0e03f46db470b8e161c327fcc04300823fde29f85849feb182c30781e89fe713ac0c34ff18396087a7f7c0e301ba13d42324fed88120fae1b783ea89af135c0af4feb80be3b4c0314fe982ea017a2f0c44906f218422eec5dd0c9e17827f3c19f06853f960d083429fc7108c1bc83ec9fbf2e147de4fdd9fba3f7c3b680b110c93f7e05680b50fad3f763ca882b015e251a386c6ef0df202d4379470b9fba1c2c058870c9fbb02bc056871e8ef71dec02987669fb31eb42c687aa9faf014c0b84fd58c8a19627e9c61d0c593f4633286589f9f12e47a24fc98bda0b5a7e3c5370aa13f0e2f3845a9f7b13c42964fbb8aa617943174fb9831a324222ac5eb08aa15527d8c2ff1ee53ebe32b8fad8306060401880629f5314fc2ac4fa18a6a15427cfc2c9018e0b9a7cec5b10a7616627cdc5ab00ba0a0a7cbc38f073e0062218c00708613e4e01a80669f1b10cc2f84f89814a0b5a7c2c20504fd3e0e10282e89eff012c1234f798c4214ec2f84f77814a116a771c65f1dc53dd629a85f09dc712bc7714517885a145a7b9c65f0c753dbe14e82709edb06f41b14f6b86fe11627b3c4f708313d9615a85e29ec7012c25883bf07a53d7e25884869ebb02c416a4f5b816a0b527acc0a51e193d5625a84649ea3187c3174f4d85763cee05682d49e670aec16a4f1d8cae0a0a78cc62700453c5627684a117d93c4629b85529e1b12445e04f0387ba166277dc49319693bc61ee859e9ddf10d424980b108b53b9632b81829bbf0c047714d39857e3ada0b2c1651a71354630f82ee82cb05946c481671aa134e669c8dde9dbf186432c4edb888e138a765c4911d8535360b481631a99360e2488cb49a9710b40298d6a864b1894259865f064934e66c181691a9505960b181651a713ade125830e9d5319343238e0983ca079c3084e078c22079c1914d3b839619a2672c4e9175d33860e581f499bf0bd466cc0cf05d1335666a850f0a2a382266acea90a26381a668c27500c5101e27784070cb1332e0c7807484af076412b4cc58c3a18ba651c5910aad32862c7862e991732841828ca3031a06fc0e2833109520cdc0358293064605cc0a482e71916082c0fd8cc507a933260398336998b0edc00c4cc3807e327a660c4f109422d8e21f8b62997b14dc2aa4cb98c16161265ac43508b5329e1fc83f71a753296150834099470b141984ca1831a0714643c625190d322e11c82e71915327e0218484993b00dc0714c9b8af6089a64cc0930281321e2558c86992f10d47684857804e215a648c29300e9323e0c68074849b0734133824c99170c143128c878cba3caa19ac19306320cd2202c053080932162cd832704920c4a13dc27b00c505ee1af817b0cb1320627b805d030d31f60de84ed0a6131e629a855298eb0abc1b14c7185f20b8a31fc2ff0c7d31b606582e298cf08141704c6581a60bd41714c618cbe196262dc4ed0cb1315e276846481cf025c0ab40e181ce001c0704c55872e1562629c4650c161562627c4411e8931361498336989711042324c47894a30da621c65b0cb130fe2f68554987b16842f14c3985760b4a61bc4e70882119a61ac44108d5084e10982e69863017420e4c2b8cc60ad42ed4c278736306e21f8468983312443184c15873611b2608c20d05d1303624a8630980f19942934c018a4e2ff60c78ef697ef198432c4bf3809604ea5f7c6610a612fb621f846697d703c47784be7891e149a5f1c66503760d7a5f0c4eb17ad2f762a0855897b30df42324bd7829a137a5eac39b1e312f4e15c82d4979f150c00c4bcd89622f2e02583d69793198c5e2c2b506c50cd614983349787198c32c4bc188b62efe2f386309777069c28e4bb98bca15425dac0d708d51b1e2a186c69767110426e4bb1829a2ebe22384de97570a9c03a4b958be619625c7c19f1db52e2e2508526970b06bc03a4b81891e18c25bfc0d905cd2df6150826c96f702d40b74b79841a0b825bac2fd06c52dc625c8f3a96db076412c4b6b855e0d725b3c1a502d92d9629b859e96c703642334b61886a133a56cc29306322b625aec4e909c52d661f783f306de3ba25aac4f1030d2d4e0158060969f141c22384dc969b064404e81569697135c762452f898214a629786510a512d1e31f864103851b3630881dd0d992d0e22384e509fa137223ac0f708ea04ea59fc097031205cc0ab4b3d8952149a59cc18d03892cde5068ef8966b15243084b3386aa3d3c0bc803104f609e4030899309e6185c5324b2d89ea1962545c28d056d29961ac8658944f10fc23248cd832e0cda110c8cd0441288608a80dc942b066407b4a0d855e3eca344c03f0d1127f629a855493f30c2c0a049f7865e01d24d4c19b130d264e06f80e701320b824c8c4a3087e3d124c5c3670759261e14d8ef4919b3e841d848c78cea3e2c37248c59e0a19ba13ec27d0cb1)) (q (ReplayFast.packedGroup 6 0x2b0c57f8895016a2ca42488cb515c544765b2859f110a179460c511b8b2218bc30f89bea233074c31751179e6627b288ac13d215944267658824a2070c54881806d07c608748849113872e42fa888c53f21f9442632882531e160924884841d00b600642259100a21f06940b8510987b20df488790ed217a2d94443910915ad443e4be8ac306fa442a886c5350b161542885cae3112a442605a843508b942de15790b6a20b10d48205103862a0fcc1bb8f0b220318942578482a1fb188c2bf419d833a12cc85250fb912202d455f50a7816a02c43bb50a586ee0054312904981ee123208fcd85023d3ee615885de9b5f00641668d8b889618420cec6250906183c762819c9b0b108c15885dc833b0cdc18f411f85620c541f9836f06f2156418a811f04ee440208fc31507e643f41bb801104a23c2c03a811f1f72062c80e831e823f0f6418a90f707e600441b780150016039487e9103050e102c12880752092092408f832721f606748828b651b0a2a8c43990e3139d36166c58ab4833b298c0ce8cd5954e21dc565d0e313a506760ce8f2f10d106766c2889310863354761411f8492067487c8daf220a2d9408f8aa3159621cc57880b511f203cc3f3411f956a33548538305023e42944435105a196441466a8b65133e3b0c52a4daf9b5e2b0a883c48f09054126322866121fe19647dc90489b1733546c290e51109361605a81a51b0a02246c550a7a14e221a87ec2b121f9441651e8b651471440e32d85e2a2030fcc1b791009887184c6215101883a19442f150fd862a0fcc18d837906ee191487e50ff8cc214b287ec5e30c9a18442ee8627075d43ee12490f9a1da25f287bc66321eb0acc2f150498bf60c7a362c42320910c563628314a1d30a4c7ef4fe18922117a362c3e707ca13a402e8bb10d8a06140c184df089e3f8414381d9006e43a27f0d0f70512097c7f080090356038a362cbb107ca0f9c0a5814700ba43d43628286a1ef003c035825ea1eb076410390e898c3184c63050f380de071218ac4e9062a2eba878c59d21df16c455e50ed96ca25c2875c2af050d43a612f806b0031439e5b28b18a1cb3b0c41f50e3816a3cca870c0b508b5436658c90d595e6428676589e09b5f2ca4602caff0e233b2c4f7431584920f6409e8711062a428460290dd1b5d428612490d4862b0f64124831512f91c4686c83e507b242841248710a1bf0e5c1e8475f89520f3a388c75f0e221d1c86ec0b521b7167c2f682d4a1b30f9439490a0a1af0e6420e50d5983a28aa18ac59f0bda0c5449450d3831201d2868c2b32091433e1d2841ca19b2d9457950cb96ca167c55188730bda3d6a864c0b505b1431e7ce8978a18b1244861d0b908b5430630e8630a17f08242b050bd96ca2ad285dc2090ab542e62f5859ea16f082414350b583461ef2859c2950bb942c61df8582a15f02d422f50ad834a05aa855c2950bb542a60258132a14f02d40d28d86a14b02d40d28d8ca1470ac42f150a184a2054c03a4c05983a282a601cc030a1e1454602509f928e2d944a54ea788b638162f782d49b5f30744274d8f852a170266ac48f1b5e143c28a8cd508ae363a6d7cdaf1d4e1444702509d8b3e17b429b83151245426e30f891e99b73b0c48f4c039806144c66d4daf88ae36bc2888d8aa1331244249879ca12f069428e4feb8c8a3faa23ac19908e9216e105885a8dc3025437050958b1a3312849c60d063d338600f8ce09ee30a34647409381263dc2848c6610bc5423e2d185e2a11b13b47aa507b89d641ea835c4e720d541160ca9044a073065481c50359e2a40d2806c4f72019422e2c58c7899370a6464d4bb189d62ec26efc4b31bbd30461798c109d9f191403580690022190c03683f30672006a357c2c5062502860ca80a0864b1974357430186020c925a5c19516950a461488ecea0f316942d1908900ca018c83c800b07e142268408062a10f0fbc1f68441210b0dbc2354bd787de0fb400b837717ae0972841c23b0bb94206004800b20ff096403983eca0fb17ac267507b829a138283cc65720ef053483ac4df20e7183c1914a278946289a838c429052a01d2837c53b0b3d41b605282d8a0d7053482950698b2218ca833c4a308c941962588484a0c70d540e150618c1a161282fc2c5063d417621182950b7d416e214819b0a153a0e7418e8f0b2e394a82cc5910b1e2c1a82bc37f1979135e27684668143028426b4987807a261a82ac02d012a044c06f50538882137a828c19501cd413e30886db209b151c00c504b892218b2824c6630bbd3c7e191833883bf077c78f50478052153c1c2504588421364285501989e2198480c50438c4e15fa2dec1d7044d16ee2dd80730b79365e6cb8cf3046e364a7e8c1c11fa206fa820c2bb0be11bee37d8491193e1c1210fc573043d40fe27b8186a07b05d4030469d8d3a087a81dc0a51e2940e626c8158a06f17e42f9848ca06b00fc021848500da01a461b850a997332e42445033811a03b2818c2a1068d40be2748418839f073c335502d89ea2fb2815c0430082189c2c250298c4e1232645c34b1915409e2d08fa8a04b13ec350868aa0470d5c32c502184963ae280fc043007e182c2ff848ca03b180c246501b83e60b6280cc5a50cb115be045856e83a717a416a41d183a607442f850178a7e156a80ac60b0bfe) (q (ReplayFast.packedGroup 6 0x13547ea866122962c442488aeca297450483780b516163c345755149a202451e8a38b11228a22028a3c59f0bd6116422d837d016a3f748a084ad0799451605a8bc0a28344744395137a18e107c32291371886134c8805137a26e19842728b3ca26f0f6486382492246427c20f913521db43b44b051358b3a167c5b285af0a6614ec8218968883f0dd420f83eca24725bc5b2897aa2370f3401783d4a03b1914275814d09be41d42fc844f06ee094c5e18fd507da19840388eff00ae06140c180c90389332621185c48d8b0824140427da18e09f403883f306ee047c78586c50326065c80e83228d8b01c41f983771e160c4c18e86030322123213ec11f218e09f4362831d0daa0cdc15385dc8d8b047c863827d02b2005416683f319920c4a13ec6450cc60acc14082830d8a102c13e83f30bf6005419190cd8626064c0ac50c7823e13a483a815321ee431c03590cd21e30cdc18950db85620a0a866c4e920ea010c01f84db2039431e08f83e509d241d40a9815507ce2eac140828300b607e400c50bd88463ee285ac3df0909263e19d82d50576263a850c1a503421f9a842cec108ca119c1b780c500313d1e3cf8ed7123d3b3600c80dd2109301685a8850976b01c419b4ad389e60e8c5da4acd88ca11ac25e8a0f812e037222ac4f3072a115404b846a88ab13cc1ca8f4508d612ec06e431580e203da08fc3151e16047c27b805d08aa283c54f815f030a060c5668111024a1212566cc9d01c60a1c0048f46953f004c00a825f00e60fca507c06f00e23b32491c0a5067521c600a800b01c5115608f831504920f64602845510e242f48788ac690e32b4c507845510e2094c4aa824907b2248c54f8acd2142431c7ce88f9225e200a863c8f9101942862cf87e50bca3032491c3d912462d942cf85e511f2428431887fb219a123c85bc1b90a512b4e507845510e2017412483d915a642dc12490bc95a744f456983d912462d94579849111f2446c0db87fa941f115412483d9218e436c85e8a0f1591436e32284f718c22b22863c45510e2094c4aa824907b2431c8918a9f141e2b3440780b121b5448e22a887100ba13dc12483d91246167c2f6907d027a4502863c45500ba092485b90c6a23710d47bb8c80a18f191427b8c61228d290e15d82d688ab115452190c7226a2aba863d11b157d290e89a8a42986323e44044a4390e21154129805d12aa3c2c1ec8ae314862bfc6188b130b2218cc24784950a5206e44044c3191f22b344024ad380ba42da22ad13508a92b360dc8c81019202f489b8018953f094c02e9122941f13dc322825300ba255454f8a0e92ab0044863445584a6191422a895515852a7e309865d0cb1255621a805d09ee0f644aa4a4389ee10d45b0813d030a060c0528efb08b62024247811109091d26224801888ab13dc54f8ad315c2184c630865914861974566874909ee11541be8c3088ab017422f8459014a115464081eb033e0a1c14e83468e931d2478584930fc6419488080f1089200641cc900c980b0c5408f887104a609248998c05228a452c8a45155827a067c0c1515384922d928a8c6610a4d453e575848f0c4e4536241860b2085452e1ec90bd07b213dc5b290a115e643fc0dc87fb11f302c447c514989ee1914621914787b2439a8a2c253226609241ec8922980b0c5408f8c05158545060c29139814a0b52602d13912ae30148a051439d8627ba8a0c4f70c8a310c594513f85620a1a507ca0f201944f60dd86651f7944ee2c88f50835706ac03a513988460fcc89bc36f201921c64389135872e4032899c4f70c8a185432c805d17861984891d00d0722283c863c06d07e5283e27b8391074a0fcc00c8071029206140c180bd038921c612483d910e2427a4abc6610bb121c61ec824910e210d402e84f712ab2d8409e8185014a11741be900c90e3255c5b28954823f0c5408f824907b221c450790c7224544c63138482a24b189c2c4512396ca448483e813f143d283e12483d9218e248e5b28ad690e3047c4918871112a092450744ab895628ae3128482941f283c5154871862a047c4388922941f04fc60e4871941e21c454f910b816a0cea83ed07d0b3d248e18a811f1246431e492825f00e60fcc855c3792215427614490aa924b079c0ec855a924709241ec909f124a2d9484e892312aa04fc4154925924a255c416813f16c13b3612f801707e5047e08f8ecd04920f648638ac7158643c689790f0a22f112c00c5103895a120a863d0c704a2047c18a91031d9a449412483d9222e448c898859d0b3e16c42f6912f1eb6223a898cf0b226644c458f51338c3a3282891c899016a3ccc4f9511784920f6488b859f113614cc2f585ed016a448a88bd117112544c629f9042a18f0f6408f8ecd12fa2604863912f872e3ea2896c191013a0562895c879092244a67618844a24f02d42cf85330bd617b4891c2d708ba07ac1be855ea22f02d488b510b86de156287cc94b21db1244862cec312313b3688183151e1609241ec90c51d9a199487c90ed217a437489050f9a18a25f4561910b06fa12a429483cf1df21212766c249218a13bc3228ecd0cb217cc87c9123217a17cc89080b5220e430a892c4230b81448e56188951d9a02d45718435223f441c22d50c5a1f2447c85e90cd218a44865b28886a18b02d486290e6a23f) (ReplayFast.packedGroup 6 0x25041bf840300a622ac49cc65b0bb11a6e621896e89b725c44a0805180a22d92126c41f0e820c1c1ec84db12e22504028c37f0806415c0298051039a1a6c126459d827a2d9a26dd0c716ca167449c88a712ba16bc0298661231609b2269c4df0bf2196203cc74120fe436c03c84d309b62ec443444db84920f6426d8663135e2d9443244db84920f645b2908910ca28e42758bd7029a060c039819f06860c9c79344d380f21d0483f90db0492290c26d81df0492107c1ec84d294870f643a0824920fe436c03c909e89b7237c5369135155d134e5b2906f0b3a2ab42d7858280f3136c33189af00f21d0483f90db03be092420f84d3105a207444081f304d60a742f149af89d623c60a68fd50bf2137a269c24907b2134c275912089a73f542fc85f30bee137c0a68b6520de167452f887e80f3136c3a0907f21b64204844824902c2039403c88f114aa02d4331841f0c8a0f645c78aed18c2134c4d7837f22c6117a4d7c8d5135e07cc5214a5584920f6486e48f187b224f420f83d90b3a167c5b285af0a66452487e896e80f3198c0ef8249083e0f644788a55016a42241ec8aed00f213945af837f1e663f844e94b5f8c52456c5e040799faa17e45af84df027a01e40b54aed91e62a0c0298d4116be3f540b8840109ca144c5764a55816a09243318b650b3e16742f5853b0b5e116c2478491229e139429348f1927a16742cf8b650b5e14cc892914889b71d0483f90db2112077c124841f07b2430c47884db14aa224c5498b1109d605340c2837f09be0294219845c94ab2d942cf859d110a14cc29d85af09d6053452a8b0a972b06e407144db91e21d04861907f21b6077c124841f07b22e545d884db1102452c84a91611111136e1ec824916ca430c8a0911d22da139426d4b95883e0f645ca9123976220b25cac59d0b3e2d942d7853310564524275814d14ab162430084de91e31d04861907f21b609241ec8b9511e229845b28a5491e31d045ca90c320fe436c124841f07b2448c4788b8ea187196c54383ed002e427684e8258971f2404549913516212a1e32d874291e3058412483d911e22a1c27290ca950f02d4124864507b2310c5b28af1150e19845c790c291e30f641248b65016a0694543913720de430c247863902e2014c478513796ca3ccc4d54a8791ea3f5c5435123a24624f45b2859d0b3e45242d7853321f944d60f98d3380a609ba5cac3d90e82107c124907f21b6431c314908102c203948448b95016a2f0424784db09ca134c26a90cb11d6456c2418aed03e6014c30186b31a65136e2478249083e19141ec8baf09b644d424185f30c4e19643308aed212a2bd289ad0cb0cc219642f98482972b0f6420f8249218e077c322893d16ca25742728b650b3a167c4ae91490b5e14cc3308b950b1141fe009801520fd431e8bb90c7127b22a44b5893d06fe43de0298402a1b7420485583ed124a3bfa863d1772269407601980608e831914863901d0e8244dc62184d5063a436c8c190f7066d436e03883ed0016018486d516b857645e289bd0c7203a44dc43791370e8243dc4a88a4122fe1984272916b0bf60c4c1938343033e14b28c5c29d0bb545fe8bf82b905a607ac140829d068e0694555517fa2fe2aaa8c4c2b10501461e876897aa30b12448604fd38b1a3f4a89bd0c7203a1d0487b9183226e13948b590750bf6054c87851378e8243dc3629136a30701cc15383ed0506002c030518183d61582362c2b10d8945fe0d28323062604f41938b67068a013414e8282a26f1d04863841f203a0f648bf913715da21dc53d896122b30dfc8ae5137a2b22bc489b8a7ca2b34604439882922da123c84a915910e946068c080b505b20b540f582b9050a0c8c026813d16f546064ae9137126d45fe863901d22fe2ca4248918122da20b28c0c49122ee43128bfc741218e40741ec917f2302221489b885ea303460452a9137146946060d29183016a42b40b8813d009a0c7414183272301460e4b7893f226f0dfc20191371979460614e8344a2ff1244863901d217645dc8b6c6310bce18cc75f84590a9e221a89bc1eb009a0a1285dc49119b5428e00a917a8e831d048514743884617623a0d0c704a644dc85d82490ca2459c8b687410e8645ea3a0c3d920de1d048bd50bba176428a8bec327068145de05a8f0ca177431c89b90bb12fa40748bb8894a2f73e5c2ac856106f2085400c517983d60b4a8bbc6510cc618548b58baf027a298c05a90ad15fd28ce05a8a3314f645d68b790aca2e7091c8b8cb53050d45be09e8baea2db14fc2ad8559042a0dbc77f83eca2d719842728fd4a17742ec89b51698846177a85dc24907b2167c29990baa2cf113c0aa84dea2cb0f645b25137a1ee44da8b1c625220d45862479159888e44c24b9d09512e545264b5906f12d144de12490c7083e0f64223913722922d945615149955e41bc556859f0b3a189c29985e50b5e120c87e848f0c622aca89bc447226e094412490c7083e40741ec914916ca45642478483090a180c2f98625119a0c7c26a8fd50cc2456c1bf915d1126457e2488876a2bb02d4702ce0508b9456e549849114f54566880914aa2af0dfc22f514b96ca452c1bf845f016a22528a5ca93228a21728a4c447226e094412490c7083e40741ec9149091e120c24286030be6189431388cd063e))))) (q (q (q (ReplayFast.packedGroup 6 0x168c2d083d9156a09340f98a7100a641fa126c5a511c905c64a8805180f2168c20f85a10b4a0f645d8805102e22204416881d146621720b8c5a30b42169432b8171127a02d480d88a882e32a0c4b58f6f11e501461ec824d102a24cc03c85a11762221c40a805102e20932347c68f0d8105c602980b507b210040438170902b01e45d888150b46218240ac051049a01e42d185a1102917be2f782d6902b02d45af424d80f216945d88823049a20548ac8050902b01e42d285a31762014440a80b51e6622ba126c0790b4a2ec402885a1103602d4126405180f20f6444f8050914f0ad42ee489f914e24cc44f48a78b46250244fc5a112e101465d880790b4a0f6418385a10b4620444538051113d1d064a0893312e1134e248895e80f3134c03c8bb110dd1b3661c883a80f301e42748b7b0e821b327dbcec3137d2f3e2b0855b074a2f3a5bdc4d316f619841ec8ac30d362ad25bdc3d909a62dea7c7c1f3187226fa5f3c2b506b92466331891897a70df45e54b7b95862ad45558f610b5e30ac2ee8a41053a2b2e0d28346916b3e3c2f148479f6e178a269c4d30e8201e427486cda2ce13a432283970d9a15642b0814d107b1834359482b891e1af2414c45b08be17bc1be918105ad1b361cb841d0ab23ecc30690df00861b3240cc397083a3ecc1eb46cd8c2a0e5c20e85590ac2182c2ff80330d9918e603781be89a7134c45a807909d21d0440c8acb176220b440e889303e6196c31c837d211e107414e8821809a09c240cc4d3116a1d041ec882910560f64419882103e61a6c32d8c39108d134e45a807909d2134c40c883d0cc2149c478848f22d9246615a908e907b2ec443b849122d9206626988b500f213a43a083d910321984293848f11e21a6c872481987b220a440c882ba2a6135240cd16d0922206484f883c90532ec444344d3916a448c45a807909d219141ec882b10521984293848f11a2053426948d19d862092414c5370b3e092426a9109105120ae5d8882a916b01e43a08919116a234405a84e91596406c3228c4312012b2e3228c431621234627480b51782123c8a89177159522d63a0807912320f6445a8be716ca3d8412485af0bb202d42748bd311a204f40f98b7b197a0134892c37d08392f9e05a8f3313c122d63a0807912320f6445a869b09d202d45f38b8ea1fb0b6416a85ef0bd211742a7862e97cf2f9c5e048b5816a19845c78f33203645dc45a50ed9e66273a48cc4e921fa24644bd86130cb63f5248cc4e90c52449448c8ec317ce43b2892c661230d44860cf8346a1fb43f488a8970a23b0a54189511587b21a6a87ec6610cb643764c190dba176259a863c627077e120a4e1c9c3213e238a161c6210585167622982d4849b3ccc45b407980f21354126886f049a2b0c12680790e82431c85583ed14e22394029842318561d0c520866117a6167455550c7849a1d041ec895114e2239455a90c380a607cc83fcf6104e216bc14e85dc90b308c41e8424d80f2135420f8741049a20cc42c885d103a28cc44090ab07da108c52f89391112224c30e84231272224c3a1866122be18c2519c1f306fe28cc44986398aaa17ac29a84591112123c31c4a338aae16342aa88890bd6458422c485980f21354126841f10b242ac1f6842314be24e444d87430cc2223c8c2887c90b31d0403c84d5049a20cc1ec885914660f6483f886094670f6440d88219042196c34d485989aa2164519509f83e630e242cc85920ff24cc443485990b207cc80d916d20ef115c65e4a3389aa206c8b684910d36198440c493386fe2d94201826720ad13562759076849b01e43a0824d09aa24cc85583ed084624e45198a931202014c5bd813d17a61762519c423185641fc3a186510cc22f4c519813d00a62dea840c74322ee198457f507f8e8645dc33088ea92671d0412684d507b224ca6a0c65b043924ce05a88a91266014c799840306fe276a521c0b520362c4a499d01b150522a605a8f33117513561ec88a9127a42ac1f684231272290c4bd424d80f21d0412684d521560fb4211893912662a6c6a08908935f0ad48b44933926626bc6a0c05316f604f43a18bd38ca241d252fd0170b0608a42ee49af8e86198452f49338e8619848bb88ee89ab093403c8741016a24cc4d784d517a60c8a4d7c9af016a0f646a08b5f00a61a6c5bd840102e204f40cf84df0a5a10cc1bb845b07da14545438af09a8302d433086630cb641d409e8b7b00a628d48568a7c935f02d44d7865111a126be1ec869b11ed234633086630cb641d4476911511a124ce05a83d91e6624cc32889af15db406c4f0493387b224cc1ec8aed1a813dbe029916f16f5350605a8b5f00a6100c0b8837f033e14b45c7d17715e52d7e80d8a8895db198483a813d16f6014c05a917705b207cc53c4a5fa2ee29fa499c0b5126526be34d88b6926723dc46c837f0d3619847f088ee849b01e43a0824d21560fb44d7842314aa18542c38743150e198449f88ab126641d44b280530b3926be85583ed084626bc521ca55148526be85583ed084626bc52ac6510bb1290e30a864507b219643308a4300a6100c1be85590ac23f8c0f58f6f0bb9290e49b849114733b0c48649af8c2a191432c8661114a1244761889c849b0f64126865112e21a6e7b085af0bb1093612687410c8a0f6434d8f610b5e) (ReplayFast.packedGroup 6 0x2c00a89550cc604a432b89ae8253198c766846b08ca04a40928bc49edf185c2d184f30b0d295622a86df00a22954769c3f106de0ddc27a8c3094ab0fc41b7837707de108c02888f30b4a29546184c3f987e0c726c2c4f3087e30c26c1c079187f09242cf4c3188ca30ae235848f16eb02940e946e385ae1b8c2aa4b67814a3cca521c543146f07f42ad41d383a618c24b9ca3700a6234a4b5c61d170124f630e8a8e9273150c100855a91bf11ac1be8cbc914f014c5b347438c4e184222ac74300a21104273906b08aa137a3a1c0510882139c8359167083e128c3a148818c3618c23a1c465186e00e479680dc88ab168c1ca845508d600c420e416f80a6100c0b786e386fa029423546df93220142356c4230bb91a6e7998ec3014a123c233432b89ce110401d803708d505c67c788de823f16848554051823e2b0c028832b02e2168c34d81710656047c1ec86ad0b5e3d8455a46ad8b4624e20b8c0510d5a01441f78073065601c41f883371e16005c0b882590626180c25541718cb605c2195c32b12320cac02886ad87de108c45344db8b4a4342195c051023e0cac26d8ac90b42047c0288f0b21560fcc2118a5f157a18746c144db8b4242ac1f8432b823e136c028874314822b2455083d91e1622041958f608b6b17742c1823107a90cae2e383070b5e158c1b5832b0b690dae3138631091e4532195c6e30d5a1b7c7be85e70bd2187c26782d506560dac1a14881a12a2af23a1c11f15691d0614e912089b7047c4a844c392d625cc4bd44ab86ee30c20cececb122905c62d290bc823f0144785811f0b460fc41bb81710956047c327805102e216942d0819d12fa240c5218c2a833b014408f864f0cae169483c85a10b4605c4293848f07b2130c293848f09b6067421a874103e63afc49e47419ed6236226dcad7086a116c5b080a5016a04f40c28886898725044b8895b04fb0dfc805417180a2047c2d183f107de108c78581710b4a01cc00b825900160dbc00a807120f2195c4538079079a130c0e280e3030d05c6028811f0b46168413e8051023e16942d085a30b8e0f643a08171060e43640ce84db16ea24f226dc8ef126629fa0cec8e9126629da0b8c30709b6067449e411f80a2047c44081710cb6184c44a86910e8530c685284b3090522060288171023e22043308c2b95c625f459488951f7a06e46184881823e01444408f0b185642ac1f9842314be30fa6c1cd830c6130fe5948aff230a2c7a615ca3d16252bb661f82d2947b25f44818b2915da2bfa13ecb1315c62ca457f8a95086a12447b5411f823e05c4028827d0d3742ac54383f284fb196c30983d904fa1a4434d88868d231914769427d8cb61d0a08fc27d023e1984028869109de43fc51e842312ad28f64aa83f316b2002c7f58fe900be17ec19190e9063d1a4608f866100a21d0a13ec11f0cc201443488fb908462d6402e827c8d23198485e83ee823f0144348811f21560fcc2118c2b21560fcc785842307e2297c038807307b2361451e8ae89b0b3c2c6648d83891e0e5c1e64cc98c622dee30e861f13d1047e348805112aa047c1f880172145047e13e80512266047c02e820105092dd624884351ec23f4c22d8b61015616d40a08f7d0dbd1d0e3a183ee8d2322040b880510d212d7e0f98c3913951a461ec90dd16be1a4458c89090d2b07cc61c89f48d23171c18390d51ec243f40558b6102821a5434890950b692d7e5678ae915ae23a4576c49114db07cc75f4a3d96c204f4519c3371e4d24f658c890912662a6a3a0c7411159220602888811b0a0fba440c27d023e2202454c0b1178122061588f9a82e301440b8888121560fcc211893912fa4204594488182e222044be80b5115123ce1f783f100e601c400b801504b201e2454cb132036240a440c16100a2255413e83f1002e00548bd805102c209f40b88880913f059c201488195c62c4c4be8a95086a02d41bf845c905b12444e7482984b20c4a0cec0b5033a3ccc576419d91d2360c477417182e201440ce882921560fcc5438819816a2062414c19d02e202d40288829222a20b2434c1f31e2120b67858b1915ae2a1c21a83f306ee189488f4829816a196c40ccf3313e906760b0819d04fa05c405a805121fa206421183f3001642ac5c7805f16b120660288171016a06740b0827d21fa20b485583f30e861944414848f1031218624783d4905b17643308b8e833b01441f783f100e6108c00b8015033a0964615807100e6058403c419d80a20fc41b78379002a0fbc211807100e605c40b08f0b07b2434403c8249105a21848b482730abe0674873486187b2196c89390e6905b05841f7842321a20fc400a807100e601e4785895704920f64893862904922d940b091470922432a40ec0af0f3d206e2f985f70afd205645a8cc882e301440b883d9102a25c47b085af0bb2196c4c14815a1560fcc54389828ee313bc293424d85720c8a0b8c3d9049a3d842d781708d9b180c306857e82e305c42ec407982b201e2126c05112e242ac1f9874302e3198486d4079866e0c72028c05100f2168c2d085a50cae193c5d88171049a29b443488df00a62abc0f9826f04e2092414e9075027a05b40b7819f0ee243fc5538b6716ea28f2126c17100f22ec4028824d0b4221942d2881703e61b32360c5af0bb909360b8805100f2)) (q (ReplayFast.packedGroup 6 0x150477f90851f9d43663068543135d435618f831d059641e2868c06b066d432e01e80410489249649290789d673aac70785131d65430e7e48312a17b003c0f4825500e941e683c8fce979f07f45e7405180a2104a390c7211f9d42b67618910a15714ec2d8859aa14b187c31650a38b0a15fc11285c0a10b142c80f5081807a010c1e8507f8772160a83cc06b04b141d61af823506c1419e4a989371d8e2582827c18d030140a61cd8c609fd73f2418f4fcf9f92006474ec149135d38067e78e9d0a2a38027e7c5110a1e37f274fcdff1d36144c74f4fc985960b3400c4ed3838a060a18acf0b07de0c542464ecd838a0602592cb25054224026c2c28904b1335630a86450596150c3084c61887e13d48334c3189ea033425d846c97b3123c2364acd9d86275a54ad1790ab920f62ac883d0ac129ee27a89ed887e3b4a26dc58f0ba10dae037819b1e4d05be5d8816f09b6047c1ec8f0b06d62b1c7ce8a7b15790dae08f816f09b63c2c1ec8ac715923e7455e853f0c4e271430f89ed06d52a0e2d3912e91e718542d3869089b741ac78584db02de2a0c8358f0b09ea047c1ec8a951f3a23cc1f783f100e200541bb836f08d6029406680f71e6640a44f44a9593e62cac76b8f3110192a0e8358f0b09b613d458289d70c3e0aec31882d5091e029460a4a7b8a7e188c88889ed8b0a108c14c85c091d70c9c0cf8344919b2c4c1bf8a9482df05bc4818c47162521de18f832305262332255cbd911d505be54184ab06fa05bc08f83d9159a21dc7e489ec90ef23ac43b90f714f52b361cb84aa950712ac1b7839717620fc2467c053221d1efe0f5855c895712ac0b7811f07b2233c3df89ed1206225446a8a9493db43ec79989ea91ab10b402984008f7f1efc27485a7119e12ac0b7864511aa2b0c5948c61112a02d4274917514c523fe15085d491ab2b0c24891451129233e255816f19a91efe255816f19aa3c2c25e87be90bb187430f89e28f9f07ac388c53f0ab912ae5d8811f0e221f3c1f783f100e23c2c594862509551efe3df8b288f9f185432285a709ee19643e7865f16511f3e78586670f7f12bc1e6471182de2bfc25ec71115850e865b381808657191400c82cb209d05be4f6906b09ce110426f813d0c2e047c1ec88d502de0cac1d0837d072a16b43df88ff0d5612f454947bf90ba1aac44844bd8f7e197c7ea43a193da139c220846508d602940b788d5094a240480d8b10865723544f6906b09ce110426f813d07b22bf47e78ecc82df0e6c4f6906b09ce110426f88d5065604f41ec846b08ca02944c883a102d6068c25e816f119e240225eca93097a1f3a1d0c4a511250cae09e84e708820f6457e8ecd0b4e0e841958acc91ab047c4f6906b09ce110426f813d07b2361457f8c3106fa0e5447f86ab1506130c46a48ff952223fc0b788909b0b0e6c6c24fc98d562a526c2c9ed09ce110461849ed93da3c2c21f8fc8950f0dbc1f844db887e136a4f6c9ed1e1636141f783f100e601c400b801506ee096461884f502b20c8c3018a55220e18c252ac61f13dd27b61b7839507e123ce2d383a1087e156427983a108d6169c4aa860d0a860de44d783f3012e01c452a81588dbf123c0e944c383e6328a22ac5a70ab104a60f58270823f01e409484550dbe0fc41b78f0b00a2047c4bd84b90799047e094807908aa1b7c1f8811f07de0de42118f0b0c52410c261412988aa1b7c1f883771e1601e402888f30252136c1f785a507e20dbc1bb89ed05760b54052846b056219448b448f388aa1b7c03c805111e62a1a7e4c4db16512a1e1f783f106ee0dbc5948a870cae3b4e25c846491e71b7c22a83f1002e0fbc1b78377002a108c0388f0b00a223cc3318ed302b226bc301910703a6029423586570bb123ce36f845500a23b4c4794fb99206311e0f98c3913dd2f660f98c3913a529462d18c42919f12f43c247bf988e139c2208a510f7e233c0f98bd88f7f02940568c37097a1efa5ecc16b05ae068c2f687bf0aaa12f45ec4c47a15a02946234f8f8b4a3f52766ca7b10ee05bc475432b865615826c1c627209d2f1684f89ec95a7078c155823c80f32b4c0288079178a0fc41bb8f0b09b52f164aa865b0c2e168c2798691150e0fcc00b801500160ddc1b78ecd097a1192569c051088201e4569841f09b52b4e028807908823f3a515c1f31979136e2528a2a80f32b4c4c1845515a61b7c1f8836f06f20ddc1f784231e1601441ec8f8f00f2136c27a846b178a360c124904316ca167c29d8b0a9b071694158807100e60cdc1418177063901e622a86df07de108c7c784db07e20054038807315a60f6403c824921ce115436f83ef08463e3c26d807107e2005403980790b4a0dbc1bc837700a20f642af81eb04e6177c328846b014a3f246c14f8f88aa1b7c56980511f1e0fc41bb84f5023e3ee458c4fe98462160a7dcc5371e262424371c1f30dc53e3e22a86df15a60fc408f83d916322a6c48490c311353c4e15d89f49397272c84f88e69857069c28c4bc58b4a1562569c12908aa1b7c1f88f0b07b2047c5698970874713cc1d14ad3923e187c1618f6112f216bc1b543a380b20e8c20e4a5589e62b4c00c836f083a05dc23549af86463c4c18f412988aa014452a8f6f07e2005c1b783770016255409484f518564212094cf6f07de0fc400b836f06ee) (q (ReplayFast.packedGroup 6 0x10ee81481290c52024c1628217087629c43a38ac707ba439c56786aa88770b147a48491058a20f421d8bdd9d8626d221dc3dd085a2f7421d82c516f30bdc636443b89223e7421d8b7917761e2a5bcc8ff177616bc126880288770b1410b86150c8a1ce452e8627077e18442c28449087520f621a8a9920160df4883883d08b504a66218ae902522de44ad4c439886315404982c51e913c4e17a8c6c98ab3ec4621cc5518852556209895515b9310e8148c430126299c3b189091592442409e905f1f8a0c9c6528b2a988704a48148c4316f22542621c12916f21ca4888821d027a193c7894bdd858a085c8424b79858a2de256ec2c5042e439c2d08fc5200e2b742ad4bcf88420fba5bcc2f916f12b760a48f86959f0df4553c20d0ab929de16285a721f6052410b90e70ab2156c1c8820292a70f641be8412924b19fc35d483d814a04f489047eb827a3cda39fc01920f201ac19b86ae842f035410b82e687430fb400580e3221d04a616783a11f6204a231dd10f025b00d40c24129926e40a409484eb029a2ec486c836b193e1fac626860f0c060b3427184211e260fb43278faf00160dbc31d8f2b025a2f3c8874129825224dc8149123154e20f429f86230e7e24944e68aa1057630e416a81eb0162156c3f2864f060618ea492c53f124a29dc1ee86ab06fa254c7d44a77936a30e40f589530ab524965639067027a254c567483d954e448c0949029107a4354492843514ee2c8454788fd14ba27a488382a1027a43646214a7795ba0aec53b4add9ef229de4f990bb1369249653b8ae715ba23a4523842d0b6223fa41ec5a7219e20f40a2839717ba1564492860d21ce43441895123825224dc6a08a6312062c9c0d4c2a103520d1a39fc9370c4614fc2d390cf0e7d20f62d3883ca1ab29c45508abd158e42ee1ee8f9ca17331340c68faea0cf2a648838ae6989b0c8c626831e9ff316c47e7c2a10ba5377e1cf855c979f32742ae4129926e3ec409490d9149e23bc5e78b030542275c621c2bb18720d1c16a81eb033e02942ad865703012f3e86c85a1159f43ec2ad82b922f12a9e6a08936907b20f43f5839100d201ac19b90d4946f327c3f5c5a7107a0e947fc4129926e40a40a681290cbe23cc3f58aab027a05ba3f5c65f154e274c15d8ddf1eba1faa094c14d027a40a40948aff02de2aaa4a9c64f043905be53f9107159d04a649b86450b4e13dc621816f1606053486784f7027a293c3a688ef02522b3a39fca371f5104a621a90e70542133c1ec85a70832156c026812882df05bc814873f219e13dc2d3814908260e445e78fce926f0e844c189372052024c0a683a109d62ec427c895120ce254a839c64f06c5254e4a884910a3124de4b383a198aa024c49b8bb109f20e84582814d09d62cac54d842d0a36067c0c18447009a138c1ec84008743024c5d884f918aa24dc4a9814d09d640a41d084910a32419e0cf8f5903010e865388ac7085a146c4e2819f0741254e049814d18aa43644eb874d057642e416982cb059a07ac7cb855c926f05342758936928710841f64937a1b2168480390fb073e0e3c30782cb059a3bfc1f684e2828309242cd4093812605044ac89532052250c24890ac8283024c0a08982860f3b0c48d41d18a7e09320a0cc55012640a40a090bb12a105068148945086a258449b83dd1da213e4833813d21b20c1c48981d11d86257c24781409f8b1684789d0fb107a0b2c1668f968f4f189c7e2409398aa024c3d38ae88b3b16747bc4a95877e0f523e7c2230b091e9e3d38a951652123c21a9109027a2a6c7688f1309f21f3c4fa4a958f4e10d422d80b1014a402c1be8b29221204f489082b915363b4427c89f5101e12c43e7cf7902822c8a3d3d0291591024e0498acf0f9e12445df8ec308b2116c1be80b10f4e18c430d861d138e14fc25883bf0aba161411683d290bb3b0c4e647cfa0522a820f8c4951151024e62a81f10126124421a8ec320160df422d80a5015602dc83987cf027a436489082b915291f3e24884351d8e18c475f87cf10b941ce1be84910a9622bc839813d21b21efc75f507389222d841b483850d6219a40f68ebe860f179430f861d0b3227442d7824d877e410a0e8c53b20de17c4124824c828343641df86270b0a120c0ef907281272bfc53f84351d8e05841838acd092a024c4eb82bb0c3e0bc416982d503a200940a0511f8b42405a85cc9af00120b54052911f21f52f4e2d085608bd714fc7e241f18bd607c48148ac311ca271415d8ec3091e125c3f082d317a60ffa349c2fd027517ae8148a708877088c7e74403834e0d1a0f8d02902c2152c18388db154e29a41ee89b90576187c16a82d303e207b40a085eb087210ec2cf866904ce1ac41c38402828317c4763853d011e05021ffc3dd07fe100c28782672172132a0a0c1410cdf1a4c3375121a1b21acc4d7855f0012447e32b910ea2232d844a083dd12f9443e0318184a2132d8454d83dd1651441e21a8ec6a0fb0f7483e50fd8c62179c22c50fba1b21acc2ad50e9841e1582873c5430a823f3a842d08521b128de1c88a369ff343642d385590ab60e4478b8fce946f3fe451b8fcea1bf10d47bc50db8c3e18744de4c558b4e436c86c8c54a1bb3c2c24150db8b4e433c8428c54a19f13dc2d38059219d05be822816ea10b05240a2814d0a86) (ReplayFast.packedGroup 6 0x2b74235512f86fa11b2893c5091899445688a816ea24707ec105873ea22b0364852c4f51e25237e21f88de9e27128c5f64c5583f6082c00c483d8a8a0ee42c2426b8d6605cc171416f80f605bc1358f1318aa20f424890fb222a21a4852891ea22b43ec2c8911503e6427c82b89cd136a27cc21a900b09ee44861be8050a22b256c4c0827d0cc60ad48478940a1f73b0c4604f1384d605bc03d8c5509223c4c21a82f31eee0b8a789cf130fca3b5c4e64c55a1aa05ba135c16f00f6239462a8f130fc2271424b861f04d618b251ec1eb152d09ae2c88ac7152e0bcc35982e302e62f220b7c07b025209ac87d849102de28f488a843516fa402c13e837d128213dc02884cba0d22602028c5a300a2104c27c83d909954456474907712b5254e66d8ec320ee23020b7d0fb0922450c248816f027a18cc2c88a7b1d8627344da89f320162d8427b85a312a5444619b910985360a5c2c150fb91ca31544e28ed716f21f8203dc129012601ec58c50d5829a0c8c35989af03be053419181e7063e0cbc5d88507217942b617e8bc880f704a4484812900f61a5634a8982959f0efc1e64a5189d605343078603059a2f8427185070a1228cc0358a511f0e0fb420f800b221e018c0c18125159d01ee094807b16090d162d1841c84d70534626836b176101ee856807b04d604a457482c5221209be17982e284d70b1487d407b8252242409490ad165243541a286af04920b14574910905ce07ac137807b04d5442605280cb1df6203a1a2d0d5058a0c9c88486b3028a0cdc14d828d14ce2ba44998a9b068a17745955109858a0b9c065880f1e6a299a86ac2c5029a13ac82f8323189a0c9c124836b09c20f645b290d4a1f705343598a96a15b04a456449c39386253a83bc1f3178b406c83b8ebe96fb124475f900b0a9e18ca289cec311650d161508513068923fe53690ac8a2713dc1508435033e144a410c04b07a51fae5e2897a8a2723fc22d8821014a175c0c085130fd523fe0cf84350a22145479b84cb11fe04f42cb8b7d0305208622d8459014a153c410903ea1cf18c42f2855294f70dfc53d50d98456160a86aca610686069c5bc8806a1a3035410582e6a177445420950859d86244a83cccbd08ae0b62833c23905cd3f16570905714e93ee62d186909c0f10b45dd41299c0e04a40498af29c0f04a44778e0702523ee44eb8c3912cd3a760098e9c9f7307cc4b34f9da13e26e27c3c4eb029a0f9c0648fc894a3071418041299f6204a24f6c13d030110062528bec85f70b344d741a989ee2942094c09313da06a417d8a5715ae2a2458981291a822c5a094c3dd11ee18942168129054210042598f31009a2ad47958347220e19448aa483d9f7225f217dc83d13da350417d4f438c4a3d0a499c3dd126529ee22f9057014a07ac173483d8352381c41e8f8711b2240c1ee86ab06fa0dfc53d88e49f0f3e1c623cc4712f93e1e7c381f3187232f41be89b520ae29ec62a4f8792820f74355893306fa29ec4a8483d93da381c474867b92b607cc61c89cc869b10b428e41a98126191427b8a51069a2c5c1a6809314ae06a447b412991ee04a43fd434d8c8a13dc52889ed069a0bee573890705f626040f98c3913e50bee16282fb0cf6203441e8ac69eb312bc31e4f4981620b62703c625095e0be431e434d8c4a310c1a64303896618941814c7187b20a84138804d197a0df420a4c5592a2291e0f98c3913890d3652389ed18aa0d34638878b115a264477788e498e30d3452381290f3e23ce0f98c390f690d364f684f7148e3154162867b11e60d343c5867b11ca124c0d384af05f20b8c0b98df891e70b14818819f034e1f8421a88f31e6e04f4191818304922df60268b7c91e714444794c5591d204a43f24a478c4a291c621c4b306070c0c31e4a4793da291c3e28c43126a26447778a4098871f14162867b148220f641e8efa95bb0df42aa4a7783023b34037818d1e4d27b6309814d09d629dc3128bb1088e141c2718a37083e0fb416282cd00160dbc88789ed01c6018c2598183159f04442444a7789d6053430986251762111c2848b5d193e0f9c51b8fc900b203247694a378c8a381c4d740c9819201640c249558a6e166a49bc0090026038a215c043085523ce22d883d814a31c22dfc3bb0b7d1e660f982d28e973cc43cc473d81623cca25ec1f320ad0e861bf8fc6869b0b1435982f90be90d2e2438489084a142a180c181022b060c01880e28127024c0a6834b126e28dc1a58093126e0534275902917620dac1808c4d0c1e180c16684e3083e10841f6800b221e038c2598489022a18f2180d029176224dc0a690d909d6185432286250602111c283861109c60b341d0434b869a024c162814d0d66417c19182930bea18541a58bb106d60cda1a6c093029a0b144d7800f14ed05be359816e869713ac0a6834d06963ebc7ea443b9dae1f720b7cf5905cd04a61508402812704a4314809302de13dc1cb85a712aa12f40b7c43b025218a4049816f0e9a2b720b7d029087604a43148093058a2aac581816f1e92293a0b7c8ef15fe0a840b7813d22fa417a21dc1290c52024c21d84f7072e169c4aa843b097b23cc094862901260b147a48666887704a481484bd205204a43148093058a10ec2d08add21f604f43a5873d220e1d1a21dd029025210ec550849110b9)))) (q (q (ReplayFast.packedGroup 6 0x272e53d8a7285430a8442e46e398aa0b82150d06900f62b9c805863106fa186c37184a90541178622485e106f521768348ac6899b3b0c45844bf91ce01ea03cc079097e217426649c389822fba42ec64500f613c42fd86610cb23ee4162896110b9133603c84bf058a17ec03d84f10c8a13342d68659138621765648a5110ba272a528c93f12f622ac4998958938701ec30784f1029a2f8427184ff0a420fb40c1800b00c5133603d88e7058a13c44e18a51139610d4805837d08b602940588a77030204f42668b6109f20f647de8acd8c9e104a53bc1b9101d294634a88aa948f0b14166860f029a138c7c3830092c30b14166860f00f613c40a68be109c613fc1f6800b1f5e2e5488744bf80f6197430184be929721a44a848b389522fba03cc0791296258403d88e7116525864a58ac891cf13f45d8407992961b6c03c4721920a07cc4bf46db80f6116633281bb09e20cca03cc07b09e2449c564807914c22b8421a900b06fa116c05284a905421acc36d82e700a22c92150c43509e204f42668b6109f20f642948175082901e68938ac9054201ec2d186611f721914809807908b213c421a872088b3239c4ac81f300f613c42548bef183e05d435942a19212449c564845912c210d41504a2b89522b3a4b0d12716be25624a9c3bf06fa0f3222cc07b09e22ba421a845906fa116c05282e70d6604f45b083d90826105432781750665252e643807a91e301ec17c832491d706e40b98c8b05c522ce574885d84fa2a6a3f1c07b09e201c42808bd720f51e660a2836a8ebb012c26083d68e43168c22c837d21751c062d1807b0cc20534380800f135d01e62d18ef300f210845ac470189e20534478831f064613fc2808c9085432424533807b09e22cac150870115d2116c05286db027a133c63881eb03e60b9c4c1470180f6053418f832304920a4c380850122ca41ea25fc4bf1e551c0603d814d135e003c03a83e509fe41ea36dc31f11d60602094c4f508cd024e21f869a80f701ec0498af30252180c307870109ea1b6c2478bed08ca400c06b838d1f9109be29d859a825309bc049870109ea04a403d843f1e621b6c24b87ab0d361e5236dc09300f605bc094426f8db609bc38046e38c321acc51b82e708663dda36dc12900f6024c36d860f058a1b8c27a8f310e411b6e094807b01261c0427a843f1e621b6c390c97102de1a6c38bc4970f551b6e38080d905ce10fc27a846b1e6229dc0a28bed091e185c74e81290c8a448c44086da8e0304a403d80930dc705bc2488ab48957125c3eb416f9d862782094c09300f604a458c407b8dc605bc162807b0956258203dc6e302de0b34165860f00f613d4380848f08ce119406b837d0e4228ac38b8a508e4301ec0b7860f09ea1c04247846701ae119437182c505960e3439047018e0201ec27a816f05721f8a380c16f058a1b8c84288b280f71c0403d86e30eba1b8c477475d8f223e72380c6e302de0b144b3407b80f62b34371c16f059a0b2c30781290dc61e6427a885d091e119c23280cd01ae1d7424b838d0e023f223aec75d14a121760b786e310ba252c15c878185a607cc3c0494b90ba1b8c09489010f3213d40b7860f15b92176371816f058a04a4862897a8f331b8c0b782c500f61e64248817182e2252a3ccc6e3228601ea371c16f0572183c459885d0f321b8c66d479990ba22cc3cc8491148e23923ccc85d116605bc15c879921f521760b782cd0596180c307895316fa2174459816f058a2f3c0db90ad09952f3e459816f058a3d1a18acbcf0629336e798904c90bb22cc0b7860f10ba13d47988cdb15ba413687d84970f15336e16282cd0596180c3078cdb16fb13d4247900308ce119406b8a51871a006242ec16f10ba22cc4a98a5111d22df44724a5192a605bc15c879892a705bc16288b312a612444a8495392a6254242ec2c510ba294257ec1b72159237e761871c916722cc03d816f0572183c09489090dc713d437148bb878615fa371c5370dc522ce0b782c50252260a42ecf3109ea0b34165860f20d60534271850914ee28cc06b806b003207141f3806303051f8e251913917d91f3e31386110f1f151482643ff8b460e54209416f87fe05bc3c7479183e641e23c7c8ef213e275a3c2c5470f9d1d2e0a6831e87ff1d2c0b783ff12ce13d42478b6287ff1d2c1ff816f1556259c24a8b790fe11d2e1ff816f159909be06c826e87ff05bc094896502de04a403d8afd01b20b9c0f584f511bd05be3c791350e96125c1ff816f0f0a427c79887ae8f1f44d43a5849707fe05bc27a878f1e621e2a3c7c48f03e60b6465e80a5225d1e1679887848f033b0c45d474b82de13d41ff913516ea3c4a1ffd135222a1e4424b84910f020ffc3a590f88f032284798877887ff14dc89a8791092e123c3c0911502de13d4798843f08ca26441be878f07fe15523c8d135222a336a3c0d135116643540b784f51e6210fc3c8885d091e125c23287810fc60df4515485d9166435442e91348f23445445990d502de3cc43c891351dae24425f3c66317cd449e0a69127176122ce89a816f226e3cc48a0914711663b5c3c05147887e13d456e513782de44d488a8f31226e4506835814d224d44de4518791092e23fa56ec1f315b944d603d84f5025244544c1843f15ba44ce0f9890895bb0b6416980a50bda) (ReplayFast.packedGroup 6 0xaec01f803d026606dc7ad870e9f7b00fc01e800d000a039407181b71f6f0bf409c4b818c4a2e0439387350e8a12c439e87048e6f0cec39b4b818c362e027d7c4a320053e8e27384dc85db0afc19482ec9f3b01841434f878b423dde1cd8fa8914713ac45143ff89e60ffa63ec5a9217d261e0cd8986979f13945e7414b89d6052a49cc5a91271312e2738c4a882f199463e4415882e195c20a421f8ae63e8c10f4b95972a01ea7b3c3bf09620f527a3c2b1040a091a79bc209202d3ca62ac8a431f2d3bfe16482e29de7094418e4e9d896e135a730c43508b702bc22d4e4b851e332a423c8470bb1348e6d08d2301fa374a70fc06f00e2170270dc2ab1b7b16e42ee4d8b8c02180c05143a58b420e948744d839f92006405e814908962f721c9c541072615626bfc1bb179114be275852e9ac315e43084d5383762d52475c5a10c2a156c30288ea8a5f14bc2718b4f032a01d2687c0f3027134063ed858119ef16e412f4cdb8312057a638c03901c529465288a66988f00640a48fea97ef11241bd4bdd81e2028a5ebc285050e0a9c12f4bcf89fa2eba386c70d1a163ff46794bb1887e360a5cac64511d52df6131834096eb189c6c54b618b42156a5afc50b208a2d660cd831e964b0524061818495c72b8c7258d6104ce387a571cae304c609a46ae4ae39aa6099470d4ae181960712265c329123d052e0a584ca95bf35941348e2295330b141714a918322027407b4a7b8496307253bc36f0031041e0838d8d19ee04046bf410794ee34040838dbc94ef03ec07e8d0e92f725ec4554a739f7e006a536c29b0b89272e4e5890894a328c419489f4948f0f9c2094a3389d6113c0a58a331473250c2714a3389d614bc26f83ed02963bfa4fbc14709bd1e463c88da688eb0db44b0413188ea04c24bdc927049625ea4e5cb29049628c24c6c55b0c1a15042a182e712eb030c00c4961858e0b2400c45718ae23b324a5ce710a2a37ca49dcf9f05ce0b1c00c47478e8e1d8c248874c91e313d47608019018a119a475c4f117ed239e5058c0b12a122be02e8f6690d3032c17447918f22375a42ece731cc20cf46fc482b86521eea3f1cd1f1b32041c6f9479181fa34a2380c0990136184234ac071038904960c28125193915c60c78180824b060c09281848adb19440c0452f89d61372289c2bd05762632266c09f0911132e22784de897f0cb44fb426b84d60b82064c07b09e20144247851301910f3e17f832486d710941ea417182e23bca064c051091e01ec27880c90cc2168c7dc85310a4e17ec0d78701189a05d420c817196b20f8c77e40c980a2123c03d87eb099a132c06484bf120614dc47288ad118223a430f91048193132c2668051188e01ec0b881b9091e13c4297857109f21e641b587e30d2a04f46268a3303020324307860300d63f241c583b70ada0f3a34acf3712b61a5457341718f2220ac0b847918fc612543c8879e8fc727143f1909f12991f8e2c8894a899701ec02884cd058a3a7424784cb0a521e642818b7901ee1f8a415c49510111f8e24787e3092a1ed489d880c8fc7271430f862f0b1a164455c83bf0c4e405485146958b2221a2266c4cd0fc61a54484436b80f613c40a6836b189a183c5f08521146601ac523436b80f60dac0d785288fd7313c45747e380f6197441580508e7f189c2c044cd899a0b14028848f00f6132c4788529159213e43cc8c4d027a239c79b8ae8899701ec1628e9d035e217462682e305ce23ac11c84cb0d5e0954868873f0f030edc1ea44cb866e2db4357405180f6014426584a100f613c4289c6651e51132e0288781099601ec278860f0fd6119c5ba8513099601443f587e30f01241e2448a1509051f8e03d84f10c1e119423380d7071a237c7e444cb8fd6014403d84cb09e21f8c78a44cb8f0201443f584cb00f613c45ba8bec91ff187c4f948cd8b1a16444ba48af89e20e547a2846d088622bc327841d082605e446644cb8f02144c26548cd9dfa14a2457c4f10a62149c0bc8efd0829228e0a684e28fc721745f747818a261e043f5805100f613c421f846506fa1f8c4c19133197921760d7817318991e063f5807b0cba1e043018f2a8f0301ec278865d0fd601443c08f1502e614c23f5c051094201ea3f1c7eb12011e0603d8c4d06d606bc7de46db837214c2289c051099b330403d42a1837601e213ecb7b0c5901e61798bc880a31b6c03c8051058a09f415c8781218909f613e8051058a17ec03c807b054219847dc84cd0fc63afc0f9851320163b0c1bf88ae8fc728e41bf87e32016228a3f1c93311fd1336322807b09e217ec33086591f722582150c051058a01e42658a6d1d8641a445e427d80a20b1403c8a5109990146150807900a23edc42e807b0cc213c432286190cb23ee44838ae3119a402a028c2a100f2272c3f180510a2609f446c807b14e61f8c28984f1086a4484805405180f20a844e58a7300f629dc21a827d20160df483b8fd300a228ac49d405180f613c40284a7780f20a844e587e311fe29ce03d86610c323ee453d8bdc8ebf0efc3af49cb939601e2528ca6d12a11f8e0a6870106461f8c62649cb9d862712483c14d21720c7a146c28d066d0a8603c82a11396241c5368980939741a403c485d92fa29b448142a180f212fc150885d20d2272c548827d15bd272e4e5827d1531)) (q (ReplayFast.packedGroup 6 0x19343298ef68c43123c8af86150c2618643108679095625944f38a03229d279e30a86130c2e2d6a4b2c9650c9a194c45a4965891e457c33c84ab13ce25942478aad00e219e43268653108d30062f985f9031e062c2434aada2be454403a49e7891e457c32a864d18023dd44f38b850a062cf24f3c6550c9a14c2255c48f0c2a12ac24a8aad1802279c3f991558b1e1fda556c495092241042c687e68957123c30a8617155a30043ec858d09562a8a3eccaa5092e1f6284cc0ff05e1280e501896f0b1625fa820c491092a1fa24b2c6150c26185c5ad86130c32280c84c89649eeb185430986170c323f744f391550eea3bd643680b11061279e55685910b1a279a3f6c491092a1fb25adcab3158a2aee2c58aba94071854309914f0162202c2c587f893cf12543ff4679a2be17dc2f985f9077e15fc2c2848909060a640cc8ef48c4317dc2f991590c420efc11285848c43456430986211646123c8af86790c2a279c58685911641279e025848f0c9a185c329861918020aac2ed8299048207ac4f38c391291279e2488c3912bd19e624786150c26185c4de89e713b212442c889d118022792310d1590c9a184c3298a0322c2162c33c8621116a27c233cc64d0ca622d48aa46218c42458429a86130c2e186433c886d208220c233cd15922c2162c32686130ca6186433c88b512fd19e6052848f009645e4310915922c2162c29a917b0cf22cec2b3917516b519e607c801d008e19e4346849d08a63dd28bdc64d0c26185c32982990516176c562904188a641028bcc1b70d253dd615d86211eea45828bac6130c320a3c8b5912ea2c318543098b189407123c025858d0b1e280c8b083d4940718542fd864d0c2e194c30c8aad128e0aac2ed829505360a641898241140645be0f58c0aa2c30294247804b22be18543268653092245848b788b515dd45be8af86550c2a19346008883037204cc23f852aa2c3123c30a861922c202d4600896ca2b3123c025915b22b12ab630a861722de163c2c88aaca2df185430b916d9562163455c5169891e3cb28b1c879092221aa8b0c6150c32124405a895ca2b70eec1ea51598096123c8af80a50be617e48ad9159090d456e2478f2d0776457c23f915aa2bf17cc2fc803f008612228adc5f3091e17e424380f300e945666658132a2ab184c30b861922aa162c56280b512fd455630986170c322aec05a8976a2a722342c5889698031954326865318022fba8a8c5f30c9a194c2fc83bb1dee120a8a7c6130c32200405889769103009c440514d9c7e37541758e74a2970bcc5f351498a6e4102596c6171659451e3808018a287414426e514183e63eea89dc253064544e60188066a26f082489ac5a90ab5392e2148e4aa26716842ec512f847e0904025830496b306545ac5127802e003c00490c2a247164443f512189ca13c40ac4fbf89ea3efa88ac02b00c5443e539836f0035288621f8bed08ca00e451051059e2a13b42508f37807211926a4c5a91e6d05a62148d1882cf05a40b38d48a1f7169c2b050f9812e026c26f50e789ea11aa0b4c1691a9143763138785107a006286ac4f308d937762c88fc69a93353c0b18d4882cf059c6ee4fff85be0d8a68cc29b0b8133ee7ff810b0202374a3a5ccfb02161d2a67dcd19020633ea748c01301b9390e14b82409c4b1c0406e4a21812a288270cce190ad238942a78e909c3338642a78e429d3f062c0e24e019c023a7a766cecd03160602546c02d1519434601680e296172bac5568491161543162b38ff10d4a1a8c2c950bba176293c3e281a310a942ee85d887d03421fc285dc1a7034a1dda34ec36f1285073e0e7869ca1730bf4157835d210b193c14048c5918a402a83dc0d305d141e614c85bc8d0f00ec3438218a0ef123c761506b807608627acc6251eb141a64b08019017e0b8a5c5c4ed0cc22e2a7b3c04b1ecd414e2c890e6a09b034c25d8468a01703b41784ffd8c1e180c24347839ffa1e0c248877ea00b238c47684930f113ff624b849511b51b4627d81431efa1b427e9c04b03813efe76084649f7b112c2444ee7898242da6e3c6432009368677e90dc998700ec53b45878b4a161a64fc31f0bf61a442d58f269917094403d4b81813a40e2440c36708ae0e0a3adc4e720a51d2e0808dc68e8f38ec1758e728e6f010c02085828e47189439187471dce1d3439b8763092e1244247806d00d2003400286271986142c3a580dd206a1be23a5c03f007a0034002813301ca312c3ad839b212a1d523a3c74d0e6e1d8c24b87471e621c1a39bc881193e1d8a10fc1cb043d1cce84a86fc8e571ccc216872a8e5f1d84216873a8e4b0e6c80347238c4a1cdc39187270c4a1cd415d84a3227240d2391c7370c4e180403680690e461c9439884a31986142c273869a8e4b1cdc313872300da01a42518cc30a16312c1cd872509ce180434d4725a12a1cba391c74d00da01a4392874b094e330c2858c4b07364254391474b8e3a3b5c37947378c4a186c3a687370e4e306438f473797021d3439b874b0c3600fc01e8fbd191604e46d04fbd8c3600fc01e800d000a36840db80e5191604da6d0cc190df1322e30d8c1905fa1be23a5c74d0e6e186c76a473780da01a45c08cc30a161894301874d007e00f43a28fbd1f7e1c140588493020e1cdc6d08c8b0e9607027dfc6250e6a) (q (ReplayFast.packedGroup 6 0x46e269ac1732375317e21f9104832306447a942a38bfa18142dd8585084e190c7858d190035022e321842918be3c2c00d808b051e0eac151819b1a692ec630b8bb0a17b0b2c85e4b5f88422d7a297c4470a5d2f5e2d28bd6882f12dc20b4a33800e28ca135c2c504d51b8600386e0948f13a4523433389de0cca362c5a90d8940968129032a3cf198c45a4dc59b8a09127d1c43f1e623e8c0ac4f39806e3ce28f2c0dd01c200e4625435186a219628f1c4d91df9297e2d085b7077a297a367c4ef0d9d1dc63308770a3c30f646d64b2d8b4a2cb28efc07b0d2316ac34851dd8cc60ad461e51db884a3cb28ecc0d1073a11a28ebcb4b09113fde29f8ff70afe0a6487d51d5871a11924f6c0a513d93f561df8627087e120a731c5ab1fa9316e30b8c5a8567198c1594e55a39a16cc189489995ce04fc44c4d6f9caa35bc1328e62a3a72c8c59585b1165133b66768d1ea3a3189c24449f78a1227da6a2c05304e122861cb9006809b01344508d449297252c73951cf89120254483463d896618f28e6c297044d472e0c98336a393068479f4bf381962fca2ebc42d0bad43ee21485c09b9710a45364dc3872e43ea23ac04308e9055e0ab815d032a1372026c04d1142370c1348dcaa38f002400980de8f1f0354061878e87e7107427483f3082947163328fd48cdf073433789f8a387060c0188180806700dc0198184a383092c855474981361d22172c2f709da034c233860f0886111417251bf875e29b41895143a2863b6a8dec09702b146ee04b818902b146e601880609ecb194432b8f64a36f42ec0e38df8a36b18644b08a730c21008e2588022a367108c7f651b1802e0972434c2f710d146be363855ca27f12c44104ec98b4619847644c5b8cc2316a6e8c0d51ba143a62d28207227d3ca67948a430d8e3e5c87450f58cc6169487a51ad92c20b9a820c55d0c1a0b9a6efc53f1bbd394e30f89cc9177151445d430b9cea394c1858de49c3b16ac1434dd1842246826b1c4a90909357e00a800b01b920be6af80af016220ba6afc86b015a2532476c90511da10b446b47d9a0821f62691c4211995348670e8d631aaa098c6af4d0b8c9e0d7267ecdd11b3e03f46904cf39a4633cc6bd810919f933ce08280ff19e50ace159835c99f733ec68551ab894e2fb2109c2c90186084a8d4c39b08d2182c80351a785ee3d1a8d2c5ff0c022f52647c21101b60b9a566c651159922be2d588ae85370a6c6474e4d807a0f2c4784e2188122a1a70ece1d1c9a099c7104e1d84d2099470e51a388123ed28d0c2c505cd465e211919695b32b641ad41e183c2089a8cfc28b044d467626283f2a3370fcc1f684e909bd466618f825e8afb15dc2be86109ac315d46b05197851e34d269fcce70a611a3e69f80830d1d34de704825e99cf195c2f1468f8d1e339a2dfc2990b7d34d601e80748d1f34d469f43b38d1e0eca69ac0891a6a08ec69b468f8d1e164a8cac4d91e153f2e7e5848c8ed71da43b584910ee9464e01b80dea323125424b8aa29eeb16941588f7494bb463c512909514a1289652e8a25065227a28c7c9e114ae0ca450f446f88ee11bc308518d91a6230419488caa00b11ec23e81e290571ed441587c49b8b16f41234d0b9bf2342c0828db69af32904527849114cd351e48488ef09222392161c80f10061fec16187b49a870414084810b1af12286450826704c6351a450cd4304ca371233acb970cea32323c1c783200920467ec87b28eff20743f047658eca1dfc40b80b110211dfe05680af11411d963bf8765016a1de24fbc4eb13ed36b627b84129b57329c6d54d3d9a7a36b41fd8d3e9a7b0ff41fb8d3c8ae7338c65d8573188132fe23c80fd176d311601d83a8986730cc2b38569197d30ce62285651865429e1918193062506ce0d9852889a30654268815a903b429c40e883294172714505832914810b9662a82e49e0714ec781518b887e1d0a8c3c2b5048d270e27881b9138517b62f680a50aaa0df460d518589ee060a8c1c3291d6d46060d0816aa2ff083488f517d896a2fba7d4c39b1f52195c513517b815a074a60ac4ed096a30528bac4b509ad41861cd8a269a2f168c2ec4ced9be604046e74ceb81fa3662674cceb1a2e33a41318cec9a2f09941338d169a3b08cc2c246a58c064182351c6a30d49345621f84a1091133ae6758d1504d234728b0c6250c79457e1028868a2b3030407884a7026d45468a782532185453e00c81551fd542b603082849eeb08141404bf389622fca667c64d0ca6178a5ffc58d0ffd200646689690b1e25b233cc6170c321cb437a80b10e390206041808118dd18861b683a8803b333c310801d08ae2ffc0588801091e18543fd8679212a200a400c613091e18543fc86791f4220025ffc48f0c2a184c30c8bff12de19e47d0897697ff18642478615092a2ffc3ca4ef78562423a667c48f0c42184c30b8679157a3314564443d887a000a5ffc6190c261e7433c90950f2d19d63108c92803b007433a4b57891e300c5ff85110a2a333a33ac62100962d5c03f8c08803b123c025801d07a9046e113823c803b046c02580f90c4211fc5ab801d008e19d47c59033178d046e24786210be617e4243811b19252d6e5bd862e955b06f48564a038be617e424349e78c9a194c2ec88b522be17cc2fc8ef700ea109c241496580e2) (ReplayFast.packedGroup 6 0x3ec38287030de21bf426186f28cf32e245fa82eb0cf11bbe020803d17d201fc59d46df807e00f45d6807f16610d5e3998dd30e090cce08384f5144e1c1c19982f30946041c38e82af000a0e5403184f506aa061c230839b20221ca41ab8755212a2b7438c43578e3a1c1c15782b520121d4a199c39507361c7438382af008200f4002800f0e9e1c7438382af000a018c08384f5056a010c020803f007a036417482e3030e354c352834f0e9a04e467e872b0e5e1c74020803f0e5a453209cc7330e0a1d5c8be86f4820f1ccc08381390e09041e38381070e3a0ad43998043007a04e4381833303d6083437e886120a50cce383810705e61ccc006800505d22a5c06f86031f5d04e6383810705e61ccc021803d001a001409c80df09460f52083c709000a003439980dd0e3a1c1c157805f020e1c143878727015a1a3c029873b13221d1439e8734827301a401f803d19e63fec25481c0820f041c39981390dfe1c8a09cc1070e661c7438382af0de61bbc3848005001a037402f86f90e161b7c786868f02721d34029835706aa0ccc37b41078e66041c389871f092a237a389c005001a03743894107800a003439980dd020e1c4e78a8722820f1c743838005001a1ccc06e803f007a1c2c36f8cf3020e0d5439c4709800a003439980dd0e3a1c1c157871b0e261bc438480ad12d6041c25484a30e9a3c3438a496b891e125481a87148eaf1ccc38e8707056a1c0c1798041007a1644121820d0df91d461b3821e8e47128c39141078e0e00fc01e8cf306aa041a3a7c21904851cb61068707056a1d44396874f0ea316342c887568e5b1c1c15a820d0ea11c764b58ae30e5a3bd438e472d95c62cbc3838043007a432c17e83d50dea123c25188a90e592cbe77a8ae392d61c9c38390cb0e6a0aec17e8705008600f41ea84a31eba1d124b5c707008200f417982448cdb1994336475998560b9a07dc10101f62cba39ccd4319de33c2398c4e7186901366748ae3020a0132383c7590e0e1ce4800848f1d861cc23acc73912d6400239cd0010e0e1ce425787588e7340042578cf920021ccc39c8705034e36ea67cd00119f236ee254874c99f34004247851d00d21ccc28681c5008200f467c80831a1133e680084af0e6601a428681c50e72010c01f8cf91b761cd4175834299f301a4399850d038a00f42b480831a2130ae307846a96ff08145bf47078e72400424787332056407c27c8707095230ac3a64cf1807e00f46a18cf901fe33c23b0c32916fa3ae23a9c7610ea6422c3ac474f8b1e1d3a77ac043007a21847614e1d80ba3872399c4b120011bfe27684b52022418439986fe8df71c1437d8dd39d861bd209cc03f059e114401e8f0d0e9a1c1c77a81388e8f1d1c6e9522381b2439c910c60f05c53bd60dc8ef4a43f010401e8242a43b13b4293517d808200fc8a6504d8b423b62762c4ed22f904b601c812c98cb12444b3431188823b1217ac4a701a60bd4188803d007e04da188cc650c1e0bd490e904c85270a4c188504da37641a41c6904ca43b0b1c632521b84360bc2629c1eb1b8512e61cd84b91e56193c3288c52a43313d423652178bfe180425c8bd499ab18543228cd51b5d485630b870108c23ce2909c7db04fd4846329864d0bb139b62e485cf1cd9483e5a98fb309de03ba757c7db0501384e70985151d5d482e275920aa41b014c347520b82fe01ec0af52098b4a4242903cec108d548161dc86cc867b0cf46db4dcd81a211a219ecdcf067a373288bc643222d4136760904ca22f1844227c44f2409008e0118449222d48162268018a40714c40c78526a403103c7ed51ff84ee44ba8a3c1051c2137b60828dec9cd317243fb8bff101533ae6758d1e929f253c4274e0d9cd238342878eb29d5b00f401691469cd31444759415182a214245d74e5f805e0ea26bbce5f1aee09947344e679d5a172c73351fd96462cac2c58b18a3f72c8484a8b16a3f32b242498b04a3ef0cc47e48c4ca3eb23ec482858b11e93fce7f9817ea3e70e2c5234f079e0e1b927f9cff303211b6e32b864f0db547ae2778bdea0a316a48f589391f2d13463078443088a31545bf40a181424144268846697bf10645ef8412a10f357c84351f1896a42342368bcb1257111406e492189263982437c92b104e04fc49046979a92245a334c87d092221ba0fbc6690d2e07da8f7c329068602141a04d7d856230f267accf5020a35f2677c10319dd47ae8f58558a3db20743bf886f015a254277ac005001a00f477a4d81860a36028f5c6c7042a15828f4c849016a271277ac0e5026d28660fc8207003119be1b3866e929f47a442a47df887e315a3cec79d1dea02bc056894e8f3b1f7c3ba80b50f39132e2658928942f28642c78a16940b281c2c78a04a3d30ca44245003857a3d724cac33b1e6626527cac4fd0ee13da611e8d378b6609fa391c72320052e3e55a8b8f110d0c4630185fb0c12183c69b430f86220c3c3728f691f29476630686030c12183c70487db067e16020abc15709c5034606080d10031008e3138022a317185c8c54a33802628ca064c54b019101462a580508fd712d43f551bb89764762889c5ab2225371e2d58dc69177189c45d45bf8af616fa8afc2f722bd2a360898a8c9d3f046474f483d8c4e20f2882c0ff2065309e2518c269767139c5d94f5382f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28423f6c7ed1552125c3ee4ee3a2ee222a767c20f03fa0062766c3491b651b3e1cb86cf1d833c2c1e64e81813631c25d8d0170cae193c2988e810a5915762ae85610c162ec274ec55d208215042a18bf499ab33542ae4e8188e23fda73dc4a9152936ce0688e9c88d7001c1d38db3072618542ac860b0c0a17fc2354e4b818a439a6f4ca270946139c6f484868513096414490b298630e6c6184753873612ec3a94de983360d2a6ebcebf12a1374e2d0841507e610742118651226537364a1811e9b77407414147538726156430585430ea536ce2b0855b074e1b1a6d7c0710385360e79287008b8b13b43308ec5096a480c49d87391d8a177431c85c49ad73e4c88a83d6902b198466185a3102a47aa6b3cbbf1ed5354e052845e95032a045834be9897630dc5f48c4a8faf1f9c24887d69a870e3437b4d3fa3720a1a694c9570cae12a429392030a0601d2691c4bb1e5933c63ad84211a0d27de22389f69467198c68585da828f3b146788b8a822b21c407084eb1466051c08a4d078882139c8a147659fba07cc3b24c558b6e315267ec88711ee014c5444cf99e46160a678c34f06a21772677c4a308d133a630b86110c96119a66dc39d19b60f5a236c39d07ae00b42364cdb805a11a266ac22d07a1332e129828097eb036c5fa45478a8e182c2a280d108cd11ee305847b0afd15de30585770919330e3308d1699633cdc2334c918cc20d0c1a0819f053a34fa59dc6610b461dc439d8b3a88d71d342354c558b7201d2623c2b124112fbe278835717dd30d62db83bd0b0530ae0578fc2983b0e3400c415d812e0572608c4a900ea0eec7964bfd871a42325fac0c700312fa61c680d097c3012c06684bb22f12f660f58ebe9773220c558917712d902fe1798a99058a2a5c0fd820b16d61864322872f0e861cac39480c7017e2eaa3a1c72f0e852ec632b8464975b11243954bab858a2a5c179820b17371acc54c8b85812e037a571c2fd15c52dae16282f318cd04c6164813096c706340e04b5589421f7a59dc66109de14c226bc4f516c504c627881b916aa40647649115026243fa268c0d909a2135a598c05d23092cbe3328b9a95c719947b6419189de0c3a09ac4f1037206040c8813495bb375c69481011bfd29de8438942896f2cb403d42e5896e0b9250cc2cd120d26a61be80a517b1263617e8b6a92eb10fc3954759a1f24792108c1a5212e173c1a341ff88d61d642228443042207fc00c496b854a01d24b2d1b904fd25862e68e8e927701c40df48f189ea30dc233844500211d2e3a588f11bd204146d948f18e96341a1fec8f107fa0fe41fb8d6687fb39e41fe8d6891e335ac74083fb1cf50046008818491bf088c7fa486195223b3242dc193209d1f3e8e382e6800b001490a478f800a481a3b1c00520e11d5e00290d28eab001488b444f800a113a3a9c0051b99008e00280228e9f001466a474d800a3ce2268c00509a11d260028a1881a300140684745800a41423a0c00523ed1cee0028bfc8e7300147d342e5800a0b9239bc005235d1cd600291ac8e670014691472f800a1d22396c0051fbd1cae00287ce8e5300143c74727800a46d2391c00519850a6e002829a8e3f00148a8471d800a453a363c0050d8d1c6e0028dae8e3300144b24715800a32c2389c0051f7d1c3e00290dc8e17001486144ab800a12aa384c00520d11c1e0028e4a8e0b00147944703800a311a37fc0051b0506ae00281aa8a5f001429746fd800a2ec237dc00513191be60028a76897f001425f46f7800a23c237ac00512c11bce002893a8de3001462a46ef800a3f22371c0051fd50cae002832a8dbf00147cb4679800a332a26ac0051921130e0028f7088b700145d54357800a2e121aac00510b50d4600289a8855b00141564203800a080a03ac00500e900660028018869300147604051a0320142199c0ad22310c3e2d58ede85ff30e479981eb014a38743a08c8085df0dfc5dc904a85db12543194139827a092460e410797be017c0058efc81f7125422d406d8b560174142406b977218ba034c2bf0652187c1768ec305de12541874043857e187c2f84041817e00fe00286e2807b001426a8be104a6113a008ccdb030d003e7a9817901ba038404d8f44801b001406a8974800b1c1c00282ff000a3b8c38340058e3a00441998733001e400424780050e0e003407182b500da01ac2e087370079004600283330e0e1ccc006800f01c60bcc90f400f8e0e041c38e82af00d20034002800f0022018c6a9920b030d0046008800f01f6420438381070e3a3b3c27b903f0822408a008c011001e42041be87070e3a0abc15a87331ff61c1438186f10de600fc26186fc807f0ccc399800f1ff61be484081070e3a1c1c1578005072e018c6a986fa8023003c07d908106661c1c083871d1d9e004400282f318223fec1d484f7207e04e42088350801f1c1c38e804300820d5400782e905c61a94800848f007b1d8c396827c801f1c1c08381bb0e9a00fc38e835521020ad4021803d001e0e5c1ea848f06ae33f43958ec30e5d003e383871d06aa0abc020803d000a003c3a740fb8e3a1c1c1578041007a001400786190c2a086407d8355048503ee00286190e3a1c1c157800f0c2a0864020803d01f60d2412140fb8e3a1c1c15790810c2a18641be82b50e6600f436f86ef0cf2) (ReplayFast.packedGroup 6 0x9b470d825b066218a4761848f1a8e35e43bc8627077e3d9c88d8785060a08647278b7d1c4509b648f8999178a302a0b5c27122fe09b470d832b02d609c442a88231092225430f8631091e4084648884f064e1d3c35782f7053e17b2136c16b04e2212443e861f0c6219a424b86d70eed05ae0b5832b04e209b440b848f106a18ac2478c911ece20ac6068a0b0c4e0efc73d8ec51df2345240bc271065605ac70d88170cc23b0c4cc89e113de230412589550b5e34a241ac2c50e9e0bdc36c426d82d60cac138826d102f1d3c40b829f85ee0b145c58ec516b206fa136c32b02d6386c12d829f091e2cec6b589fb11a6298c4b9824b04da02246ad429f82d6386c12d832b13f6234c531824b053e12d46278d6b12e6357214fc29f102f0efc2548e7b159e446c59d823308621c3a14fc4a91ca105ae1958271053e1d3c0b588168ef71dec3d1416b85ee0b1485d8343064e0c4c18f813d02d602948d081fb0511205e138832b053e1d3c17b82c5134a187c318848f0db3189c1df8785135e2a448e88b4b09090a7e19582710db2205c14f86d721760d0c194882b1dae286a14fc29f0db1205e36c832b053e3b0c2b187791e5e2aac0348a1a8ef30ca4505849114350a7e14f87788f9f282c24889d6853f0a7c46047799596275a36cc32b04e21d9436b89a50ef21b6236bc2f70dad1de64158ed7149d1d9631489a50c3e35e4318474f858a17d454c86890d66025c2dc822520fe1bc20e1c04b01a612ec09d81370316070a36cc9fb134a234c69c8a628d130b142fa868923961aca344c2c50bea2db4189432b84e201e4179914b031a1b64195868903810cae8a58079031a0cac0e046d9856a012c12282251eda01d22f6c28916da14f616387ce87e7189c1df8cb8865701e48a5818d155a386c5d5833884e309c488f832b123e16841f99091046e39ea1f9c61f1f0e18c44a88c0d09221e4a195c2710b421c1488f81eb204e0e3c1cf832b187214fc60588350c4e112c3a7432b84e2447c0f58f87187207ac86489c484e314f441983f304e214f42f6891f0c3e18c4247832b0cc23b145c584ed24063c5470d846d033e029419b91f102d60e34230813d12863c9c271886f09963242195c8ad12fa259c30f8631091e185c76b89350f3e4084313843f077e122449491bb227e03c41c6832a8daf012c313843f077e45648dd913f0f0a30722f6c53d106614f413883f3123e17b430f8689114a18c424b8f670ef117b648f861f0d1218c42478d6b12ce0ad430b8ed71282014c3b2879e8a7b14f42f68887213e208a2c9c4971ece1db229ec5ed04e20fcc15d85630b8e205c2c986d90dae3b0c16a8f8b091e029405680a901660b4c61b853d03da23da29ec2bb05a6187c5898a8915ae19ac1ee900b0a7a43142cc4817a13e2364409d09f0576187c76182d5091e029405680a901660b4c61b81ef0a9a17c448188e9039f0f7421c88c5039e2d923c6c2b50cc60aec30f82d30a9a17c42198ce70d3517b64f088c104e207cc75f82d905a6123c2f6476585fa3dfc313843f16ee46ec37546899d8a2e2c313843f077e140c70d86891f9509c63c689510f1a09c441d8865213e205a138c78d156a1e341f9876504e2427c47242719162269c4cd81f300a60a7c13847658f1a0fcc15a8765187222c44d389bf1a660924125898905a60ae47b883128ecb07ac0f988b105760b5441c87648f1b204c3c6883290730bf47bf478d902625f41f9878d1072210e76184950f2920e641c83f3102625f482b89409073204c41c849510851e567b3879490873d9c3cf47939ece1e4a41cc9710a9e43f23c6c90d122a22741bf90f712660f644888f6716861e3448980af1fc1204e4a983f3102630e44a9882303e6221a409c839107e210c25e881292a702d48a2848f12a638125e2c8c103e627821f9c99107e625441f989c518720fcc6c989c487e718a45e283f30c3e3034761848f16763d9c3b54d939ece0aec3b282d4978b0fcc30f90e31ece3034318848f09222cec3c943f39d820fcc412883f10862f1440943f39d820fcc1be8d9312fa32f448a4d9387e63b0448c80b50c52189c1df8f670f0a0c14070906b1b250fce1f98fb3203f0efc1e84ec19d8222dc44e88130a9e4572760cec1104a07cc41f4ec19d82153c4f04ec1a2ba247a68bcf670f1910562588f2c87e7168c20a841d0ca213a48478d171e1616dc1e883f3009208c400a870e8bd7189c2f54c4f872a0ffc6278ec0a02320944548766a0130aec7bc84330d3540061ee837d21ed3fee2d282b1217e08247ed82869b7736ec140443d87ba0f6c21e4ff79d8627927fac2bb23053fae76189d89dc72ae47718af6945f341c61b4899913228ba7efc8ff0c6125d630b89749f9303448d54d5987ba092c0298d5894ef13b4220875b09c613fc53b4f979d7e07ac7cb45ef816a17bc8704f979f2e1c427dfd0af10893ebe35786b3032644427d3cebf123d3e5e1be90fc82af13940ab4b798cc2423a098c2f70c322de4065860902613e4e48a87ab137602c44c74f71856a12fc7b6c5b70bb924ee49d85289ebb45c412043918722115279cc70101bd3cde3ec858f0fd93c361cd8f0c9d9f083474e44658aba3b3c2324f2983d61572786c4b5211a1574767c443088a3b3a77ac80d092a2b1a508c0b11e1923e63db8a0711f2)) (q (ReplayFast.packedGroup 6 0xac42d28287050607e467b42a180f2311c7b388e71ece3322138c00903f23e720a7c015000e1c2c3718251029e01d20b5c2cd089603d40a780a28117121c1e2848c80f3022c03c816b0b4219a403c816b08d618542d08b9501162dec31482a1067a1c1400380630b8a18c46a3886f04e207ac8ee8331060a35e43bc8adf06810cf603c816b08d60a8430a85a1172a022c314870515fa001c05e80631992123c4378d790ef20d0c0cf90a9013a05fa150c07902d611ac30a85a1172a022c31484f71b860e5c45090cf0d52182c30285ff0a821b1c5e682a1066208341828cc9091e21bc6bc83cd07ae36843bc823713ee052c0e2847f129637cc19e81030fe111ae2d084f50e4a0e6c235860b1c961b1a334c66109e2255c42384291679171610686fa89a31ea424a89b889931b7c803416b80f2022c2e284f510ca19a433087eb171612d476284c908da480c27c84d100c61cec0b5814d02e645d435384330b1a2c4c5448ed115ad1cee43288f10d4e02942c68a1f067625c2334c08b10ca01e42e284f500f620d42478c4f0cd21a9c2c68b13201225c2353c73b11f919a606c874e8b8b01e4045883511ce270c35344c98cc206ec89e82b506c2372c2ee43fb8fb216343eb416d89621e020a3c5a3071636b45238f0b07a101e604580790cc2051c61e85a112ae211c213816d085201c415a81bf095214a20b6c4c11e59051e03c808b07f6051c172816d0b89051e03c866107f62e2c762819f096a13b4901846d0116205443291f1071a13242e282b5028e17743b1870b014229dc21f8f15014a19a439d858d0d3625c239dcb0d213e25e2334c82311963cfc47444c98cc22e2c762873b0c9212d427692030c2e012c2648f2c87f7022c03c881507f619a466486a7897a1634343cab5092a1fea25ecabd092a200a1fdc08b00f2205403283fb0d0e163425e468781c233f47ee868e897b2c3454788fd157a2c7c25e897887f7022c42c83fa8cd3130417b8bcb1e5a10c41b686f119b20ea2264c43f1e2a11f46088fc901821d340918ad287f7022c03c88150cc218a42608bcb1e5a1a1c1b683bb0752211c004865724061ce42ee8c9b225d05b60a3914a80f3022c5bd8669132201e42d0839b0ea605b476c81c7217618a41cd8bd303d61c942ff860b0b420e4c1828df50c62123c6b591a9189636846a780a51bee0fec16c894082db19a403c816d091e20d20b6c39b1eca119203cc08b0cd201e4664816d03861a9c1a3caf9092e200a0b6c08b10ca01e4334899116f6204c2c68cfd162623dc52b8af3110e25c429d9009034a0aec273834702da30e456b8263099241ba409c08b10ca19a44c88b0d151e223c409897890cb27842c689e880f3022c42c8cc900f21a9e2c68af3092e1fea03cc08b10b219a466486a700f22c320e1c2f703851e3657584970fe501e603c8865092e1e344af486590b21e343cb46a79fb2125c4e8858d139d19a6045862910d2219441a86a70cd221bc6a38d7911ce16843828a43059a234c4a9895114e22aac7a68f33114e112c3f080a5027a2f724a9c49121c6259a469c2cd11a525264398aa3139e438c4ae46a7906a022c35388e791ce1634481cab509222bca473cabd09222be2469c20d135e025c8d044d389a6252245ac9d1092226f217dc15505f521a63148865106a19a44378d471af21de47978aff2042286a353c5a30e0a370c1cb80150d4e374a432c08b0cc620d415a88590fb2163461e87d7a3221f5a42cc04b05fa205a03cc07905e6452c0c68fd3102d20d60458cc8902f0ad412382450b7a0a6414b8a328f9f111c5d784dd169a107c242416b989a183c5fe86ee8117022c0b5876589ea3cc42da474fa4323ed447846af81b2488c17185ed873a0e3437a45b58c4e0efc251843f239e3c4a1decfb5030d0a862d08615178509b642a820b03f620d20d5c9f7088e052c824408b82d609b42788661035618542d08a5f223e30f44ab88b50e5a08a40458658835705ac13681ab091e386c5f785b7077a16d20d5c16b04da1f3c15084f1116612a40d542a19c360a8430c86610b46330c84790131f7216dc198872d221e29cc04583b910b109b60b585ed04da447c0f5820d0c5601ec432827191ce30e463241ab8c4e0efc40b87850b6e16e443481ab120509b60b582710bda09b4469819f0d5e01ec3b2874f0685234e2478627077e1e1443488d31207240c499c015123311244834903841620d41d4823907a5234e17b8bf290d321a444a82e701aa229639791ce912b183c164890690df275c24889c484db05ac03d86af04d921964eb8c19138917b62f69027223e0df40f5820d21fa375a2f6c2710bd9215617082e901aa1bd240bc627077e1e1440b8583045622ec366800d05cd17b63188ec30bce17b44f04835801a1bd4171481791761b3400682e28f9f3b0c40b8fa68e9f1de43e746af82d601ec1388afd06560bcc3a791dd0d5d205e5e2891e8e9f0ad4331848f077e1d3c62a85dc8e9f06b41b086d78336065c24246af977e18c430f8f930bdb26d47b589c486570ad43318be706c6063470d833884e305ac13885ed15063b0c19545ed891e2b3c54a8627077e00bc1c587850dea003483382e2865701ec2d189e1138a275c4cc89ef1182124487e824b06fa47845b2429f87160ee41e8427192322a0c0b5807b04db) (q (ReplayFast.packedGroup 6 0x2bbc587853b1ef2125c34d8f3309ce02a40598c3915aa0f7421c85990b3e159c0e688c482cf008c4c8816684e312ec5e54167804609c41ff803d1d86123c15d861f213e3ccc61c81eb0a9a17c4219869b0cae192c0b38879092e3d9c3b94167814a10cc234838d19b600f431480ad0c4e0efc3348a95091202745a98eed01e2059c3c390eb06090ffe01e89d50ef2125c1ff4779807a21148bd83ff9ece1ec2138c03d13ba220c15d8f3b1ece1fda011c03d04e216340118af70dfa22e48bb8ab8804700f40118307929a258c2488306804700f413883ff004600f476189c1108a1de42a790ae8dab3d9c36a43ff807a09c41ff8ec311ab3d9c3f643ff938226c41ff8d669173222c2c6888290cb1d3442089d1135a22e44f18865138d234e0748488919b1644453c58f1fd5228601e8869a1823fda432c3dd11a920d6247853f087e2f5240ecbd90e210c1e01e83068f0300f43c08c5300452056409858f0b223b0c2f78c5313b1204e01e8ff70f023b0c2c681eb1b8627723f5c9130922243a1c3c37d1ec5000e0018699070d1e3e4ee858d13c917be61c8841137a22d42f747818f0244ac435478198721de64ea89c1092217ba3a7c4e720c11d3676182bb091e3ca4169473b89a63322394cec3091e1ca2349c1bd0d251ca65b3900e8dfb23344b646f3855e2b8a011c03d04e21fb42c680231dc62332011c62700451b5643588450e7a1dca356cec30b891aa62588a908d4f00f47ef46698dfa006411186a480470efc89f878507160e6400c80f1004517164e789bb122a45dc41f457b92c612444a643ff80f212444ea42118b2218c430f89cf133e084441f427197722bba103c6010c16428a0ffc25311bd053e6e781051a3d01e64e08591137500f603c803d040e053c27a80d903fe0e741c682050de5053e03c803d04e2081c1588f7508d6053c1ff45758946306a19ec39b17a5081e138803d00f2169431482b121ea178c2ee84150ca2081c0fc8349024a0c1419e8575002a03148738e4d20f209122bac0790b4a0ac4314827121ea105401e85e30ca21d241d7c38d144d0cf63288575132236ec1d7833f00e21b5400a86e3012e3c4a0c9c1930da909c601e899100f20ac401e86170b4a1774138833d0af608147ba834123b22dfc5a9457b80f20ac413885a50bc6194487a803d0c5215ec3534271807a1d9403c82b1007a169413882051eea0b146478f9f050e094c00c8b5307720e341e8427180f20ac42ee85a50bc6194487a803d0c5209c42bdc20703f20d2409285b48aeb0d2409280dd00320e343c74125897604942334271a25e45cc2bd8d230609049625d91d501a100f603c8271007a049445782b11f36053e2ee86ad075d049601e827100f240341c588af21ea017427b82b11c3a17743568749029e0cf201ec0790aea00f413885a5188e0a842e281248c431634512457580f215d401e827105423dd470d87db04be004c303c3bf0e1d15e60a480188aeb01e4138803d040a3dd415086190c8a0b148d08253078b1ca43a143719ce201f46b2414f802a001c0a78149059a1d04191818d04ee060a01ec0790c5200f415885a51a92082487a8414807b01e413882a1188e00f4092ccc9091e0fec7968621179500f603c82b10b4a43d413882a10c5200f43538125091e0a54116883d07522b3a092c1eb17b215d44be403d80f20ac42ee85b71c3616942f186510c8e333c87a8271054200f4092411586e2241a01ec27100f20ac42ee85b71c3601d40a285a50bc61944150803d078a063c20f83ed06de06041e8804b022915d64a8894120ae25c2092c3ef00ea05142ba81f91ece189c1df8125032e066c42d872f091904960a7831d0cd209dc09245758c5244bc2bc857b0aea18a489782231ece0c14123871b002a11241bd83cb120d106630f861d13b1105689785b305010f162758153056236f403a42a180ae43a214ac3d507ae0ee41d4427184e20a54038807300f2169487a83370562311c1508ef70d5a17743288413083216dc213838b073210541e2848f1e5a0fea20ac2b11eea081439a86f50b6608fc17b91c701be025c8cc43c580f20ac42ee84270b6e01c403990f5066e18a4303870b082a0f12303c5b323fd09c603c829521ea0ac415082710bba109c20a429580f20a8414a446b856216942358f748543444c7fd429580f243d462382a104e20a5424783fb159e386c31383bf07160e6403a8785003203d47de429580f20ac487a82a104e2177477b86510c9a191c62381c70b4a181c7ba8205075e0a5429e828700ea0cfc02d82c52342037c5ac8097002a026c8cd8d61082609041e590bb1be2022470543c581c218a418280790562311c0e385a5078a1a9e757912e8c0f0a84070807921ea18a41828c47038e0f1415080e100f243d431483050562311c0e38247217646dc6c38de707963f742a78df484e301e4623827107f63322235c5b3040a3d72138c07905621694235848f0c4e0efc1388dbb0d4e17e4303860b0892340488d871a8d4f0efc3139131091206643b185dc8cd324643a4446b80f20ac42d286a708d618647ba820523b219a2353c0790562169423582c5040a19a669f82e688d701e462381c70c520ac42d2830501c245cc1e2c1eb1bae42ec40e8d8682a7054c1e284e10c1e2d621e2c15309c50d067578240867b) (ReplayFast.packedGroup 6 0x10cc8e741ff807a20320f4c03d225101e63538079007a23fc0f4803d03da123c033820f092a238455f8ab12042163450381ff1571083e033803d0f0e20143fb90210b1a1edc3ff81ff858a1b6203cc03d00f223fc0f48067040a14f435381ed158e123c24a87f70b1a1ffc0348627077e1edc8d091cf0e5e00b401c875e83db270424a87b083d300f43e08c0d147d01e601e87ed00f244a401e8ec30f6230ac0f4407980f210ec55441e99daa2752020c2f700822a620cac6f5007d04561058cde80cf019c08a81950b1e25e20cac067007a260208ac023026e04520b3c37d0eb904de29f86151cf612a431383bf0bd628ac3c2822d0dbe405c2258649099a184208ac067004604dc2c88167022a251a0b3c843122904de011811500ce00f447f894d1ece30343cd40a99172163c8914067826e02a42c8858f00ce008c25a84ed08da00f43148f0d23e2416443f89d906fa0e54799869b150a10cc2208ad11502227c763413780ce008c08ac4ed1ece16d2054c0a90046019c01e8f0d022a1e3a054c02300ce13b42da806700463c3401e84b509da11b48f8838d06fa348c0548115857600f478688ff09da1a6c2198c390be2153458b40a9896a13b42a388ff0c2e27ac4ee8537197a07ac0f988bd01520b544ca82b90c8a04546d9857d04a607a208ac1ff069102a605282d11f1a45d2033c0670152163c55e858f03e204543d690e30edd04562c780230eba223c1be915c815302a401e8137007a02a447f8067022a18c424a87ff02ce201208ac03d015223fc60687b0815300f447f80670152045487188911116059e15d859d0c61045601e8ac68153008c3ae837d007a27048ae884480cf02a408a862b1ece019c0b3876910760aec79985eb01fe486a0b3c62b091e008c24a87670576189c1df85eb14561e1410d86df05e2112c46940679ece038408a80a91a922a0c059806702ce06547998f67015a1dfa0cac7a5134e22c4056920c82cf02d424a868f1e661dea08ac0a91a922a0c05980671ece04547618f9710750456070917b022a3b0c3bd868e822b45ec05a8ec30f4902ce1078dde815302a42c88f671fba045405485911ece3f74011803d091e2b3c73d8627077e02cc1c5802f0f0a006422590c70912140c27e8505225a428c03a82250b063464849898e822b2f0401e8ec300f102a601e86d5004600f4054811507160e647b386a7091e189c1df87850032112c86384890a0613f4282912d013e01d411285831b1e346419088f9057a3d6c09bc9c10fba20bc79941159456008a054c0a900463d9c059c4311cf612a431383bf022a397a054c03d11fe18c42478ace804702cc05481370736008c2c7816712be245c76b82710f2d059e0548fa9026f02cc01185910b1e257448a89691dae1e52059c0a90046163c059813713220e6c0b3874d1081059e1cd8c7d04e22194625848f22f63b0c3d64137816602a401185910b1e00f43148aeb13b21ca47618f33150a123c3c680a504e230dc1be8a810d5502ce09b80b3015104de05489910046164409b81670b2621ca0b3c0230b22059c4e78f33015a3d9c3f34167826e123c05480230b22125c0b38f670f9610b421f8fd50c4e0efc54a85b5091213e45a984e71e6644b46a6851a82cf3d9c3d541378152008c2c890e522f6084409b82af00ca3b0c4e788b713561eac029842d097635d209bc591007a3b0c4e789ab0f5610b425d8d2300960bf473385bf048902a6011858f01521cec01180a90b22059c541813682cf008c054816703da065446841ed8152008c0f68945092a1e4a0cacec3122624341a681a31a2d04de4a3819d12b902a601185910b1e00f431481370152065430f8631091e3cdc58583971795065605481370046163c45a8814815304dc54180a8826f008c2c7803d02ce0654183861f05760ffc31885ef1e66123c79b81eb014a2f2c1be8415154a219c53586ab085a0f742028a9d11ba111c09b441589223d6c43a43ff956e22248bb8af4860f26f442088b5115202d43d6845f009612c41be83d6832b059c0118d49032a0aec76181ed060e218c53488db187207ac388837d085e1012183c629092a3d9c7ad876a83db35242478d6b0c52124424b85eb1ece2a543c1876b0f8e08cc6a54195832a3d9c0e7c4d10922125c3d24195832a20ec7b39010832b06541be917b1ece42bc3d24195903a059e01185910b1e18a40548b0b119902a601185910b8a3b0c7b387d68047008c054839b032a00f44b1891b1dae059a0cac02301520e6c3a68195004602a41cd803d13aa2284247849717961ec20cac023015202ce1cd871103d620d475f40a9807a0c1c01180a915061e0440940a9807a073c8b1803d039e10e461c81eb05760b54052848f0fda0ffc5e5837d1dc6008c7ad80a9016629bc55f8f79086604dc47090f703da10f209bc04b0c5224e42d491370dbe18342ff80f11ebe04dc051813305fa065483184148873275424889c087ff00f446a81cf807a21a4011803d0a7e0efc2f58cd506fa3b0c7df89c082cf3aec5e5879a804700f4011891b12c61bf476b8f670f35008e01181671322073a0f7caef0b1a2bda0e7c629007a2a1445c878f0576187c761843f07fe163457b8b1b092e14dc34d8f330be2139c05480b318722b6c0f781ce87ff00f421f8629150a1e3c15d861f1612)))) (q (q (ReplayFast.packedGroup 6 0x179c30f87b5138a03ec42440b3877e189c3c280b280f334741e8403d9ece00f40f481f1004628ac1be8fc700f107c60118a550c5d073e17b86f5085d00f601e8f67039d07a60118f50839f008c09b8f51039d070e1f190a2807f0bcc3078445088600fa01ecf67007906561ce838d17ea0d248ba403d804600f43194137804618ca01ec48f007a0df405fc3bf0c4e10fc8e78c1a807b008c05e85e50c3e154401e40bd804618ba05dce6d1ccd024e27a84a31e26289c65880c5071a1bbc3a4801904a60c8c0bb827e81230894033ce1f21f64122021c5ab017d008e048806700460bc41ff40238086163c01180bb012622d466440bb9ece019e021858f0122008c0338f0d017602f44de891703e21eb205ec067026e024205dc02300ce010c048858f1e1a02ec4de87ad092a3322033c0430b1e008c04980bd00ce26f44e8891714221eb2033c0bd00ce0244021802301262a0c0ca81cf03d2145c27c83bf0c4e06ac0e189c90f5e26fc777897c83d3269c4868a110f45070e04881d10b5e189c1df80930046010c05e819500ce073c28b84f9035618c42f2859907ba24447cb89b6832b073c3d48913115226e205ec0230126073c021858f012202ec4e887ad041a083c6e18a97135a381c4d040bb80d20242049c091012640a4033409383d2024601180430b2202442c78f6713b1024602185910046163c4ec807982de00f63d58495092e26ec10889ce804701e404880bb00ce13d4011803d0eca024a05dc0bb0122008c021858f0b2210fc2518ec30f1a0efc3138195112a473c1738239152902ee04880bb05ca3cc403340938126200205dc0430122008c276858f0b2216d458640798046010c7b38078812302447b38ec30046010c2c88686816722541798a9705c6082c45240918086008c03cc58f0b222c32011c07900463ddc32b839b017501e60118f671d8601e401180910c3e17ac10d80b3017a3b5c3f040bd928a1f5415d90991e6502ce24884950fe102460118069841e083480b82e70c9202cc29f86150bd6088c3a1402380f202440118069073613d405dd07708c901a605d804b007a010c2c780790122008c761848f09a60aec61c8f3303d602948bc80691476070c05e8ab6838724e489b8c7d23de15041cf86ff140902f62c7803d00f623747fa8a0480d3010c01e858f00f20244011861f0922114c52585f100d214cc50b913500f502ee01e80791e6e3b0a048c03d00f2187c17881e91e6e18c203cc13700f2010c2c780910982019c0dc89791e66029485480f10db61c12048cf0d017501e603c8091041a083c17380c3042e1cdc36f82f104f202ee021858f097a3b0a03cc091041e083417886151d8602ec29f80b3202e192403c40bb8086163c25e4091873630548468e9d018e110c1014043807a024405d8405008502ee1cc803d0122010c1788023186210e461889c105e2246c3188f97064102460e180431e6200f41cc80910176187c761857b1e6602f42488ac6817b2bec5778aa908a6452205dc09103860e64021803d05ee09b405d83b922d23b0a05dc2f70d5e10ca048c0431ece010c0e18ec3091e02441cb85a709ee1154382860b0c1a02f407890a9014605d420e4091807a0e641838043038630c4761857b0576152c0b0861f01f23ccc61c8025082a2afc5378ab90a763de404880bb0cfa3e2c8058d3b218a0f6c2cc44158922114c57d8f7915ed070e0218f6700ce0e64021841505ea070a20ac415007a0e64219c1ef1d9645b2218c4b105ee012c5e58f2d02da11d4217c709002600fa20ac04305e2019a1ccc03d073227ca202cf670f1d0e6602184150732019c798842f1ece00f4202916c885f130427e90b6882b010c1cc83ff87fe019a202c981164e2c8457382bb21bd0ffe0dc84c11e5a3b9c36d847f0e0a02f4854439980863d9c183803d23f50c1e02182f1841a083c17b82e0808700f4021830707fe10141ff839900860c1c27a803d0b6a0bc40f743ff808640a41834399860e010c01e839907fe10163b2878e87ff00f418383990086330427a8f150b6a029479988008733010c18384b509ea0e6c23243958a8a2fda183c03d158e00f4183880c869b066c7e643218c3a279213cc2230bd5083e30682c705921b7c55341ed84f2018a021c04300ce00f40f488ff041e07b2183c4950d4d07b601e81ed0c61083e01e804300ce07a477a8ec283d30e6c76740798a7a1d0c1734043808600f403c80a9042200f40f44079841e01e4183803d05a20d3402184b500ce264478a87df014a0e341908fe523020c9c09e905f11310d36529858d14b50c8627e8b4312760fb2183c043041e084627685b4841f010c01e821113aa1ec43c781a3092e083a108c03d0c3e08440f78ed505a108460218067032a10fc2518627077e22548e782e704720f520cac43f0946084203cc04300ce065401e807903d31dcc43c849703d101e6033804300f2065625a82f31e2a317c3ef80c7071a065203cc03d00f207bc3c782f19dae0b465ff87f680f3019c179804300f2123c21f82118c4e0efc8e7889505c501e601e804300f23b0c4ea81a3041f146427c81ff89463f5205fc2f30c3208141578b6b18ce47641404079807a3b0c3d8404380f2019c01e82f30d4e123c0f681ff092a2afc558858d0a6e2ae405f8627077e281c44a804305c6) (ReplayFast.packedGroup 6 0x25c16883bf03f60bcc10585c5041a3d6414e82dd040a07ac30c848f08ee11bc3aa8ce501f62a143a18745114e23d46a288848e8b162c2c8888d1a8a23ea3a1ccc9112e351448240fb808608343a18203151203ec2eb8af08e8708341018b1688df123c11b81eb08de1b363668737114e2c6239bc58b0dfb164459146cd9fbe117a237c48f0ad611bc29985530bd703ec58c45d381f6117a168c043046e0b441ea445f912e2b14572880b12422c02168c043055208a41798205041a072437886e101360a4c0fd820b0b8a12bc247845e83df0b447a081ee88bf08dc05281eb08be0df41e8445f865633248fe432b84fa117c2ab8ab28527189c2c190fb0919072602182370416005406f838d03920a461db83d28393010c10580150946037a021c2f30bea0b841638043056a452c11f832b2399010e2e982f305d20b842fa81c9047e010c70e82911d5d010e179823f05c20b1c02185ea8523193c14941c985e60b843018f73041e174c30c82e90c12183416387371d5a012416485f5076e11b424783cb047e0a443668227239a01bc14c835b01721bf40e4873b1a4209f48e988ed1d611b36301860f0d2f089436645d385e60b8439b861905d21824301860d058e3ab434b829d00923dcc107846d091e174c39dc02323f91a5e1dc86968e6f0bcc8c382f3048e0bcc15482e105921cdc42a873b0df5174e13e91d30ba62caa39dc2a90c06183c1dc86cd80ce1b3239bc2f305521bec17082c900d20efc1cc83d08e531c8c2e98b5b23a51c8e58187ed158e124c405471b81f6474c2e98ac7196a2b9237fc27d23a63a3a37ec35b1a163d3c20e4117822e123237dc2e104860b1c113448385e6091a08bc11709051be6784854706b517ae8e685eb044d1b6e1ef8eff01ed0c1e6d883071a590c5618a801507e11b665ba8bad00311b5669e8dab1b511a9e543801b203a3dea2f4c2450bd237148e686650bd50fa61f480748d07308c34142939a160d8c7a9829304fd17ae2f5835a8b8b1bd42e2469ba44211a234bc2310d491806300837a8cd338ec0828dc88c9319242b385691cfd192671a85651c8118767078d2d0202376213bc2770645134e40284d30ff917c600a800b01bd17be4c982e88bd701bc0e045e9848a47341ae45e79e1e0d8a05dc0bb1d6a39ac2e68eaa8bcb18341bd45c597ea0b8a2dfc5ab1fa116764078b050346226a2ccc24b11c5151e0398f808a370b8417180371dd5145e1df8627112a122417082e30896464a269d08b0fe911ee55b908b155d0f868e9847a87330e6417442e58882151c1b784e283e338747cd900d115e076401d836f0e461c0c0a58a9e83a33f0c316410783e207a408384d300460b9431788ff16f6269446081d10b5e3f3a172c4d3004635245ad417180462d6a083c51b02e2134c4e18661095a07a401182e50b32041c1f0862f16f6394c46089b51092400481342e58a3605c417281e90046270c28b459989a605c43308d7c8b2701845eb44d389a600f6011862f007a2dea269c1e905ca008c2698633123e271422b91188a2f18bc2f48849123e3d6c4e242e582e2146c17281e9004605c448f903b223109e60f58fba82e3164c0b881e90046145c09b417184f2164c0b881e9004618cc317861d150622d213cc59303d2146c0118137070e1fac7e391190c5e0df413c8f6321b5164e4c8817183d2008c0b8857c8a2f18bc30e859282e305c428d851701a6309a28bc0230a3607a40b88f310b3a166428b91191226243441288cf1139167601181e902e2309c052862f2232187434b45999216446428bc0a5184d05c60b881e9004618bc319861d0b26008c0f48633091e05c428d80d30a2e306a2c9c03d11690e1e41689ba82e307a428d802302e2164c31786330b8a18747e383871169164e0f48023123e134c21f911906fa0294677417183d2008c0b8857d90de18ca13cc49108ae3f1c13c41719e62146a083c5a3095a13bc7ca8771020e05c21f0c4e509fa1f3c2728bcf168613f40aa841f0a56121485a83e115310b2e06682cb01a115ee02591a685970b2c12985778646429c8de454d802e0ac43a485a51995151e2208a390eb5146e09b851b03d21ebc24a8497137e274c276821120c2278c84a89da8a3707a43da81e9026e12544e28137092e07a424780230a363c341cd80bf0c5e18744e8451b826e125c0f4848f0046146c1088b5a8a37273c7e3862f06fa187405f89d08a2f0df4269cfc713c11346129870a899b3bf408f44bd81ae031436344bba01a1be445744b78c06225223dc5bb1d1911d633084a91166480c0df446d8c0622541db86f4842f168410b86fa8427084c3a2443d887a42846028a4880830b1402044658c8a12da22ac5ff0aed114e313847a888b118474043918a820e42149c3170525110e322871a887b21443b681a710e510ee41b81a3133910ce3d580ad107d10be3308f8e873300e44c9404396d60abc1798c67040a18640218398882b169462d4405844a0a9411e43ffa14e43c21edc28707b60a121f1c06d1c3a0f6e152825e81cf341c1f6807101ce33c21e1c35703010e6612391d916a63e12034c627077e10fc2518906807b01a401e439784163362190c19521190c1e07e8dd885e30f0c2c442799ea2273a111cbf50de20ba210dc01507862462101c5330c1a28f42a940fb8c5a)) (q (ReplayFast.packedGroup 6 0x101c102829b080e00fc198820d018e082c0e381c9046e08b408a80db08e602bc73a827d1e6e47e213ec74710ba10ec6ff40af94a2282c24a80ae81b70cc424780af1cea09f48fe8b7b0b1a164476a8af6815f253c52880db141602bc0e84115880e082c0638115064311cc28b4115880e08b411b803f066208340f581c70792189c2c28533020e0c845958a510aa642ec08a41c9807e0cc4203820d040a071c23783af076a072406d8cec88e711b428d446f880e00fc0e380c7077e189c21e82e308bf183c16486970d4910f619882dd0a360d546764407818e14f41cc84070bdd10c62c88fde84fb0cc40e3827c880f012412382430516407c113427d887a37ca06dd18f0c422942063c0db0946101c17180c703f6088c1c6827c880f0b742f6869a87d31fbc0d287c281b70b8425182e901b611b21dcc2c515322e1462643b58dc203da1d7c06f02da37121b5cac11d6e28221adc18b0db50d560838a50869b294419cd1d31ced06561fe819510bd0c8619881c7087a2c5c8c781151c050bce01f851b0dce0b740b682468537041c122c7b90f660afc0f6c10710561e243dc8eb7100d06564ff8a75239228d20b6c06f056d05660ac8c4c82a32a44511831e822b37bc2e78dfc807f00fc08a84308087012c0b6403f85e6010c332803f056a2f9c84885dd0cae0d4459e403f85e6010c01f82e905c6082c06c40b395d20d6c564403f8166083410281fb05e6010c30c803f17c619b4278800d046e0d5425f91c5076a07b201fc043016607ec01f82051756010c05981fb007e08341798195064a199411b835d06c60634116820b01be026c04b8015040a1a0c0f586191e42151c19c829b1eae09141be83cb07520f1c35b84070b06450c0a880230642134c745880d1bba1a1a190c0231bca226405d84951d0611ea122c0430cca0bcc0598195046e0d741b1818d06723d5c2a3829b040a07ec790803f041a0c9410580df012e1a0c0f58619048a3c94380861b09522f3c0a88023069a134c190862c869b008c6f28023113202ec24a847b06433c4434342459456010a0cac0b3008607ec01f82051756010c05981fb007e0bcc0ca866506ba082c06f809705ba08147908363031a3c7c14b824482a3054448441958166082c02181fb007e037c106819506420aa4332834d20ea0dac33c4321802a19941eb852709de0ea20cac4a9008500fe2768195007e3d52059c04305e6186454b85f50c1e1824301860d058e0c841aa8f390092120c30c8a970c1a010c30782c705e617d419086030c120d5479c8049055202ca1adce61113502ce17984a901661bea1aac66517c619b40dd84f11f9a066c29640d9895211b2021c2f301b22a640218203856a2f241018be680870bcc021820d0416036417186f5059211b4301860d0c1e0d547b9848f0e7616ec37f4355876e1614048904286572ca454d8ac920ae2c6213ec3b70799036617980d917ce2f240c682b5008608140e0807b0407151c14d85dc81d716c458640d981d6036413e82f3065618fc101825707c1080e07580d90086083413e820319910cae021827d041a0cac25781eb163247f47888b28865709f42478cc884fb010c0758355018607ec10581ef87721cbc3878627012222ea0bdc48b079903ee0f7890881d703ec021820501d605ec5d54257a3f2203a101c7d7212a1f620f7c89b0b3a3f5c54d417b808607ec17980c704460e34251817b076e312c3288fff1e123c0485a40eb8086082c0fd872f01f60b74052820d040a07ac17985e70c9e194432f817b01be146c04b80eb0a2e07bc27190f90bd23ecc12b873b224a080a12bc0151285080e19582030aae2c62101c7ed19461f5a0f7c5e70cbe1be42f48fb3040607041ad884b1e4207ba101cfb300de095c2e181ef8e7607bc3c18729011235da0f7c0bb0ba505468e98d6e81d703ec17985e70cbe010c10681fb0ca205ec16e851b0416037c32381eb0c32123c0a890f909f211cc79c80eb040647f405481ef20a6229a101c20d040617aa075c0fb05e6179c32f804303f619440bd820b01be1864102820d05ba146c0a890f909f2191c2398f390a6611c404b872f09c61be4075848f002a07ac1f6827d048a089419c835b07a2067c1be85190aaa2bca13ec6510c9e3ecc1e5841c82a31cbc37c85e70ca2197c06f80eb091e191c052850b02a20f240e0848d06b6189c425827c82a317a412284550db103ae0378151075e16f431383bf091a03ac0cd835a875f123c052824507920a4c2e1827d8d9a174c74389610e3505ee17980c7075e088a07dc043040a03ec03d817a83db09f42d6417b808603ec1aa82a9046e0edc0d6817b07a906b64fb83e90a5d05ee021820d01f608a41aa82f302f63d6441e873a82f7010c07d835504160edc17980c3046e083410286190ad606b4038854702be09f40f682d10b5a05ea168c65106b2060a13ec38b07a106b602182f31eb208a441e82a9046e01d476e81ad091e09f48e98e1500fe34c20e4cd251bf604046ea40fb85a2010c0e486f101360bcc102820d0dc207ec10585c504520aa411b81eb1eb20efc1dd807501f611c423e818f0336142467d87270a6611bc408874707f6117c39b87f888df3a2c2a987d70ff103ee02181c905a20efc1798f59041a07ec10585c5053a03ec39d87291d1503ee02181c90de2) (q (ReplayFast.packedGroup 6 0x7c30780cb018e007c136803d00160362065cb4309fa09b41ba91030355031e06584ad026900f601e82c5003e319c03d40af956a046c2c88aba812301cc5da403d803e09b4048803d040a0ac47ba87db047d00f604880af1eb200f2057c38f209900f601f8331007a005c12e81651176041c58c80af06fa0dbc1b6838b1f6a031c59185350aa215542b28e951cb235c42cb82671201031e198814e815f007c01f803d0122041c3578b190662059400b825d11760d9405785a3028e17746d6823704620dd40638e19164502be1988b1914622b24057837f048a395a057ca351366235c8108a92812300fc01e8091003e005c0678165015e041c1988f5902bd059601f81071eb229420afd1d32362053a086cac10b322822067c20507c502be01e88ba81230edc00f80af019e3d6400a80170dbe1abc01f810700160244633820522be05941e5846c819f02bc1b9803d208502be057803d021a3d64067410d8a8a18042bf40cf807e041c8e98a51002e0cc40678c6704ba053a067c60f0bc902be7ac80ae818f3a9474b8e29043e391a057c36f06f200fc083803d0662294455380af23a61cec75240af86f2410a048ca510386033a033cf51070d00f600f826d076e007c01e80670122168c0578dac8123019c2dd8091003e00f4057c38b04d9024600f839504d9019e01e801f00ce02440d485fd1e79024600f803f007a09b40838017067e019c7ba8a510662272c7274067803e00fc13683e7002a108c2e085bb1c3e0a6403380910c460652048c03f0cce0a8c809406782be13dc2068ee515c2004201ecf590079010e50d8a4f0652275a01ec03d1e5a12c401ec043007a12dc633403d807e007c02184d7007a02bc88a809103f608dc083825d14a2095c19880671cca35cc1328e5a8123010c04840af80860f52048c01f05d20b84061860f0c06241a033c331231a3a6474d8d7307f22362021c03d003e09b400b80150086319c102860f0c0618341bd83cb02ca10147a38066808700fc01e801f00861abc224809107960dec826860d021a0b82048c01f0d5e00fc048801702ca0834086409180160054247803f066200f400d801f0c3215140838a510d5e11245fb872b06fa0f2c15c81ed018e024416e8ceb1b9e0d6c7da8ff28123354c17440438b76005441e84490c4e024201ec01f007a09b41b78821096200f601e801f04da005c19f8f75015e319a01ec6191fc6007c136804305c208341b79223007e00f4086c1eb020e0caa01ec37706de00f431286430629010e30188950086411400f826d091e180c1b7803f041e12bc05783d1222a04340bf84eb13ee3b4a0bfd223208a31440c7817f014a332454d8ac922ae2c62086c3771c3606b418a40af88463f8c2dd86032145010e24786030572007c136836f06ee002c01f848d01d20d6c0318ff3014a12bc1e88045021a20ac4078d510f69010656390ef158500f631285e0803f007c05780430081007e057803d18ce180c31e80af072e07d400f81cf009613041c5829083eb00f4057857b015e0e5c01e801f039e319c163860d0c12183c1028261007e0cc407c82cf0cce0c3c025838b020e09f4528920523a638ac7498d2b005207d213ec5ab0b760cfc1408285054a102c2e083c106f5007e057803d040a319c1638261007e0cc41cb80f9059e041c2c98a51009609f48e985bb1c5634ac00f81f5808e19dc33981f519c2073472485b31cb909f67b380ae848b041c4e5422d820e2c62111cf5113c107868c78107019d070e0838b2915921cec1d08a9a823745b4562403d807a046c8b041958a8a3c2c0e14165848e467c121411b807a12cc057403d807a082c0fd80af00861c2206dc1071645033e50e89df16220afc06d40b3909e280402988ca807b02cc05782e905c2033c163811b009600f412382430556089c0b2829f0e11059617082c70096090c12382ab044e18345b082e9019e0a5201ec0af007e0cc401e8a5105c20b1c12e8f6723a616ec0a7c9cb1cb9045e1db8116823712c405740db943a3adc47a40c786d6238a059c0af01a641ec17181fb0592088c253838d0d3502be06380af058a17d454c8c67041602ca057c0af064a00fc06d8107101d036e05780c7064a036c1028f830bde0124633803f066200f452886030952225408d83bf0dce01bc0f0824281b7036c01f803d0489036e06380af01b6053c105803f066212a4239810708ea294432b811b046e42420abc23707ad053e01f861905d20b841cc85ef014a183c30482c90062012476483d1020e107c0ab819481b7031c06d820d041600fc19880af095211cc28b8a5d020e16ec19c411b829e39ca06dc0db018e0b843068399154e17bc02482e9015e12a417985170585036e06380af0bde012429e82e9007e12a4179851719f618e415b811a815f3d64203820b040a031c05782c5173502ce5c286b2815f101c102803f053600fc19881c7018e101c102820d016602bc06d8fb306e1036e676851b05ba1f8a059c407040a00fc14d84070416031c1908407007e036c063848f077e189c0b2822d0d4a161461a8e1b0a36182c0838a5900ea14240594165880e081401f8331018e082c0e3843d05c61c3437a8a91053e041c7e08a5102ca226a06dc40704160814063803f01b60ee403786888393068c0d08a4c822b162c40540db807e) (ReplayFast.packedGroup 6 0x87c122424f855e3dfa122c22d042e00340bf82451ece2002122c00d03c2259c4a882ef128108b610b822b85fa0ad47bf42178046085a112c2b50bba2e2c8488dcb1a15078601181e1082e2d6c10881e182fe088c0bf821703c21bcc10fd1412232239405a882283c31bcc006897103c222b210bc217001a47b488c4217801a1e7c1768950842707cc0298d54841f139c172420da42e12e2049c43f0125082e21f8de8840f0034897420589e20f0a0fdc00d0dd5003e018800e83eb13e470641ef89ce1d6461b41ed802a030c39a41e9a28223620f0c62f2282426a0e8c2ad097e0d720e7c2b10681070e30584bd21cd051e15a814681cf28bc61b8c4b06de039a0bfc17f2052070c0f480230af9070e0bf81070376070c011862f0c362ec45bd41c9855e093a0e1c8eb02fd06b647090e3103d05fe0d4817f004606ae7a891e9223106a600680230343426c3174195816a07420bfc137091e03620b2c0f31f6d05662148c0682a327fc1ee8a12828f1684848413596a640f40994131946a29841ee8a4481f7077459a40db8d8e132206cc39b0ab901ce1be857480a3155465e8535163900fe559849315e1007e00c872f012a121a008c9dd0b1e2762006c03f00220be400f8107001a04c402882491eea272a037c10714cd01465188eb913e900f60e480db034e21ea00fc03f003e01bc00682050b4a0ac414391a1058a01440bb803c80a3007c006806f08d6264400f8205234200342d282b1050e00c403782c500220bdc01f8b85007b313418f807114da177200fc2c5001a007c01e820d042d00f6006801f00f61984278861900de0b14322801105f200fc1168051091e00f48df84290a4d00f6006801f0c32191403d803f00220be41168051091e13c433085dd21060f542939203084a1ce200fc06f00220bdc01f801f058a46fc039807101b2108c21481ab0026056429e401f801a004417b82f9007e007c4c8803d01f6029409a403d8cc212d4276803c81f7041c07d401f8022003400f8135a34208d42ee401f80de0b14006801105ee00fc16f91c71caa036400f40db8f860724429406f858a1914006861901b601bc10282a102a20f148d0406f81b6003401f82c5028e01ec330806f0b7216dc1ff872d16da09647918b592179036e006803f00220bdc06d8205056216947ba815123420a1c01885dd058a032c31383bf0e5e12345ac876281b70034162864500220bdc01f814700de16e42db83ff16da3c8c8c5801e80df00fc16281472161007e8d082c50a7a26bc00f8b850e7206a200fc06f04b2429a006c01105f200fc0838b2b007e003400882f901b6007c1068dc30b52084c63e8939073e01841ed40db807e041c00882f9001a0b1409880db042604d48e98b231652242429d8c85194904d6006820d042605fa06dc00d041a065401f810700220be459480db164614ec006820d23a6468416282f70a7a39542cd8165049204d20cac39b1d3905461298134826300fc083801105f2299a06dc03f002200346a482c5028e083438891a105ee0e6c0b2400d807e004417c81071656003401f810700220be48e98131066229442dd822d01b6162c7524131807e004417c800d026204d41248107029f474c5948955163104d610291a1058a00fc1ff8323054a0c2413f8177237104c60838b2b020e1cec5948b2312123fe453340d5834240c2067c3b71ac5032e5488876801b03541028627077e1e1406782e7001a032a067c3bf0c4e004417b845e8197035410280cb019e12a425183bf00220bdc2f88131045e08cc3ed9213061200c41d483d08263004417c803f0cce189c3c2820505ee16142c1860b1c3e0cfc3738a59052631441528dc712c9033e1df86270f0a004417b8135126604c4173819517ea4152065c3bf0c4e1e1406a8205007e041c00882f905ee186416291a1014a05440068135091e128c2548667019e08b4065845516b231348de8ac91b8e455c54d40cb8c8a189c1268b7501961842067c6270b0a160c30580cf0525035601f801105f2007c008814f05b608ac10581fb007e03520d5cb6d07fd03563228619077e1b6467c8fae801b004417b80d5018607bc006414f807e004417c814f003d06a60248240832b189c1df91cf07a600e4397414f829e05fe01f82c5028e468406180d50c0d053e01f82c5028e004417b91a102ca128c0a74165a38e26bc5c2804904823614545831282b32ecc0ac415f82be042c0818cfe82bf34340828db8829f004417b82c52342054409a4147844a077c1ff4135877e3c642429015208610a410341318c060efc44a411b92d6090206cc073012220a2065c4471c3e0562063c3e90ee900f690181bf0a61007e0838909020e2ca45188a67204227d2008c619003e00f427880c7002210bc13588b2802300f406384a9167600f4063801f09e21984254852709fa03641068cc1064a00fc083820503d6004417181e1014a2b247e2843504da0edc1e6837d08b90046105820509e2183c30182c905ba032c031801081b3007c01e80c705c20ba406a813101b1031e08d85f5041a00f4192803f018e041c2dd91d30e763a3a08dc03d064a031c2dd803f020e0cc41a640cf80e6346488e40c7803e18640638645058a17d454c826d0416030c5d640c7803e031c1708c6d05c607ec10580c303de09b2063c627007a))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec01282f7061e37ac07c8c2f031a062c0c88dc9038e03f405c8b331b2905ee012830f1bd603e40bd8191036a06fa0c8c02505ee03e40c88b531f660c944c89113001a06cc0708d9483230c3c6f5818b1b92009417b80f9185e346c33480fd0a4a36547a98f4f0322128407041b582f6009417b830f1bd603e46168c2f036a0c840eacb530b7e3eca0bdc02505ee0c3c6f580f9038e0c845068314804b0c8417b830f1bd605e46ca81751bc2023c0be8161185a30bc01580250652372407f8e3b02f6143428f85251c7a196436884c71c6e0224206827b1c5d05ee07c817b1c6a0bdc1878deb02f2365401283291b9203fc71d83cb1c660d9c01581751bc2023c00180271c7e05840e2818d1c62262c35d8f7d0d0a19ac64c89f9208e0e1429c82c103a9009617b802b061e37ac0bc8d9502ea3784047817d02c205ec71a8c2d185e0c54532834f06b208dc15782a904f638c470b8c9f0822009412d8e330cde38b2195c0230b290ca61878deb1d3e12a417b830f1bd63a7c192818b001a05e46ca81751bc205ec71d8bcf1c7e0f3419486bf0d1a0224717832b016212544ac83331fd2192459143338e0e465c71e84c71c6d0cae286824509310ca671a8bd1076238dc8d98648848b008c71f417b85ee0c3c6f580f906420f1c1e4800d1c6638ec0078d9501fe115c6e4824502ea05f490c8de1011e0ca474f86410a1a37840b08e3f159e11fc5d78e3d0a4e1b4433084c71c6e05ec36780ae86530bdc1878deb01f20c841e4800d001e365471d80ff1b92062c1dd8715062909160c5800d00562d4c02f8245168e444c0d943218106346a17bc07d1aad07de17b86b0800738fc1fa806304c20c5411b8cd10006385c716837f070200a60e681f6800708dc6688e171c5a00a42a781cd00050c560448e2e861f021c71c4307801a0382180c00d01c5039600680e485f31a7471b42f78d72262a084c1091b290bce5d38ba50cb10bbe39988ae827304e40c242e5801612ea13bc3d90d5507b66e882c502922c9413b81ec8557094c06441bb83760d0a150c9231fce32020ddc19f03750a3e1288282844316ac02c84ba83673f7411f879c82af294411f918e828f00343308527028e06cc32b909105560bca0a3c6610a4e13c43b8814700ce139432b921d0a5203840ab828f2122311c15582b5079a0f5c0328757091608ec192879d1b021b546ce82211b450a3e21383cc8443131c53a41578cc2149c278921d01c21dc40a380670cae14a484882b5053a06fc0c5818d02ae0f54022823104760c943ce8d9b1b2e36546d28d991af6072c2b482eb0441055e29486610a4e13c432b9091056a06fc0c58c470ee24874070814700ce0f1c35e82a1060a33ca0a3c6610a4e13c490e87710a520bbc147815700760bdc070823707aa109c1b68757188a051c11a81bf0316063467986e310560b9217bc1b305de0a3c179c42b1e59055e0ab82ef8cc2149c32b909085db24b42c58930809b01340af429f853e25ba174c0091d210b9e31481ab0609085675e862e84030854100801885cb347c0418e7085c7020c03f8dfc830f061c0c1809721a1041608181051a210b860ec800d04310b762fd8322859307cc16442db8dde3132164c00d12390b1e1df8627239d0b0e34a90f30b85057e0af8adc809b01348c642bf8f2233d408480ff19fd0a8e0c382a303090ade18380ff0212340a156c65106c50a96009800704310a8e0c481c485431e243e880e10f3a0194906877484af168452183a50722006209fc13f12b1035e251825701ae0e74873429f92fe162c4bb429b95360dfc564429586fa07ac02842938ca20d7a148ce09215909f62a6801884f313cc209426d806e0862135c39d0ae90966129912684af350c389423d85021f6c11e42459e8a24ac80741258692049202cc4f700b2435a11fc1ab020d08b60a483228357008c0d542299522121a10fcc710839085e04a830083770cec4f68bda835706ac31981bb00d613d45f085b5212a0d1a0ddcf5110dd06ae22c806a834306ec762406b804600340d581e100d606820d5c1ab034101ae279806a842708a439f41e9806e230c06e41e1804609e4033419d833a251a0d6d1b907b501ae319806b13524462033c067020d065629a823e80cf008c033817f0445019e011813703c206b40338a7f092e3d9c3e94067835a04dc2478067032a0abc41c80bf0b6a0e7432b806121d506560ca81e1026e00340f48839053a019410b8f511182084c42442179302175c4b341e9891e003410b8497043e1e7a0d6c1e1026e019c00681ad128229fc24b87d304ae07a20d6c22d05fa06b41224257809610fc8dd82af05fa01847b44245848a3d444f48c7903e62302122c245032a00344c08979085a003426d85b112f909160f08cc515f108fe0f98552845b078409b800d042e125c6628802842f21f44b383330fe106b61578247047e2d4c69b4195a1ea078409b81ad032a0ad453f84970fa6085c7bf41ad83c204dc0ca82b5091e06b424b82171efe087e3c5877703e6014c6b58d54842f0bf48a0878a835b45044774195856a00344b3849710721e7a033c023035a07840bf8067042e06b40bf8887032a2ad210bc1ad001a05fc4b841ad83c208b410b82fd048a087c2c8804b048e0abc2188439213e06b210fc21f042e093e17e824e843f) (ReplayFast.packedGroup 6 0x560fa8e131d65000e5288df2800305ec00a83c7006a38ec71c80031c6e00046ca80251c66009c1b483f708ae0e0c35a868d1c7e008c24e4035879200560018e371c6a2f4435f868d002a1434012803501da38ea01ac4a9002b00046ca8035061e37ac0b080771aae05d46f0808f02fa38e400a818b1c6a000c71b8025185a30bc5e886bb1efa020c04481431a3638bc08c8fab1d3e0ccc5328359056a3fa4720827b043a38fc2d38e68806b00541878deb1c7200d47768320806b38e41878deb002a062c0018c2d185e05ec08c82f716a60754207920e802b37240018e371c6a00545e8402186323e6200ac0011b2a009435f8f052065000e0748e390106346c03b8d5700fe38cc00a80011b2a00ac1e48e351c7e0d9c4c581b507ea40f46f0808f000500560bd8021002a0f1c7194015806a058400a8de100aa38f40008d95011e38ec012845710ae1a0434f80391c7100d603b8d5702f600ac02a8e3d002a378471d80011b2a009403084091c7238cc2878457093600046ca808f004a1b2c364867f1f16215c88281631b9202246f58b371c5d008603b8d5702f600ac71d80011b2a38d4010806107ea10240238e32804338ec71a80011b2a00546f0808f00ee355c0128161004200d471940559c720c8402a80771aae017c02e80011b2a38ec2048e3308ae009c20683f5002a37840478025011a385c04d88570d021a6471f854f0711026e0008d9502c637ac0c780011b2a058c6f58e171c7638cc22b90d51c7e15845a3854f00462aca046c05500ee355c02f805d00023654206840b002a37846168c2f184602340b18deb031e012c7e8408d9c5e01dc6ab80551c7238fc2e7805f00ba00046ca8e3b081238cc22b90d5061e21ac6f5920921ea3b84399405f9c72020c68d8191000201dc6ab8055081238cc6ca80151bc2023c1fa8e39011a017c0b080251c76215c01384570d021a641c48e170a9e38fa046c02b0641015602a800b1285015603f8e33084200046ca80151bc2023c03b8d571c760094030816110ae19f402a83ef098a050a03fc077006a355a023c1f7110100560238e3d00fe058400a407f9c7601dc6ab80471c7a108426c8fed1c6600046ca802500fe372404688570cfa1ae44c591951c6901fe03b8d57008e38f45c0817501d1011e71c80771aae011c0ba81e0808f011c03b8d571c720c8471d80011b2a00945a984091c66435422b804b0ed1011e71c8e3b00ee355c0b083d906422d4c2048e330002365401383f51f66143c09e8025010e02246f58e2f008e09d46118dc91c5a385c0e690250d86133a00ac4d92072005477e404783122e0477c8eed013a448460340398a1e126a01ac03908123f6c000902d006a10241b783a91fb63ed40238e210b52052c10086c70ab5011e204869c80730f2c0bd40219316249442b40018002033408880211b9238e45aa9055064100860888e33004a01fc04b8de1008e346c01088c70071011e03f800102f2044404d8c57008d01fe08880cd000201fc06f8de102f238ec06680010a1a0094372868b0d3e126c22882a91a36048418340df822205e406680e51a6a2cfc62581bf01bd0aa60418e3881cb0444066800100ff37ac072807f1a3503960168b5501c906fe090817a81bf038406f80370be9044671c811102f20f5408881bf008f033402341bf88a238d40bc8e3b00021434012849b0d921ae45e88e37048a13f40df4245a16a14a20dfc4211fda0bda0bcc001096a03342608306819b01dc6ab817901d101de03e8e38808f012c18340399a3600940234001819a38ec03b8e39000214546f580391c7a063c15483d4800303a41ef8dc900ee000471a407780ee38cc088ce39078e0c82000c0cd1c76009400086c901db091424f40018d723e2c1d6800101d903a60f08e38807338e401c81111c720c8406680e909f201dc71983c7090901de71c807703c104466e4825b064101de71c80771bc205cc0c481c102420c8203bc2c11c7a033471d8e3900ee372428780250dca06fc3458e350d4213ec26284c71e1638da03bc111031601da160ce39061e37ac0c7817b0553048403bc0770381096e04a802d02260c02066c4b11c7203340f0c0871bd506fe783898a819b033471c417b864238e2066c039001a038403bc17905ed00e62518e3b1c7200e4066899122c246e46ab8f2d00ee346c1e381211896289c6f586570a2a1d4c5a9848b07fa29f40f08a788073128c4c881bf0736118471f8e3b1c7211440129161007205ec71a83d5001a2a3424291d104b60aa417c417b9fb6355c01283bf04b60fe420f8e368073128c8b08991037e0e6c71f8e3b1c72009401c83d5152a096c20f8e3707f2355c7a98deb0a2a1f9c3f4858d0fdd00e606284a322c226440df838d073600e471f8e3b1c72114401283c70e1e38d412d82a91c6e0fb471f8423004605ec8e98e40855300945e883f90d7e355c3468f53093614546f5425b8f961f442c687cc837f38ec71c80251c66312c1e6848b1c6e0fdc3e485150a1e37ac71e818f18c207020dac3670d761a148238e17032308dc18a4115822a45543fc41158b1a04520bdce3f0da6160c324810980462c8a012ce39061e37ac07c82f7004a05ec0848d1b16a63ecc27786b7055e071a084c17b004a0bdc1878deb01f206440e0852309de38ec8dc81088323)) (q (ReplayFast.packedGroup 6 0x24bc176801480870cc4082815f231e2894021858b080624c479989a2803301f41c6839d094608743288f130c4a10fc327839b0036264430b86f70032026407d8700804b159c012407d98fa02840038a270ca208740a38c610146195c05f84a3189626441e6848b01722d4c2f183fd150a35b403e8e868173128c1eb40a1800e128c0508c6101462d5451380b904720f5a051c2af18c215d42518c4b000e028433882730aee08dc01b81eb144e194421f8b55038e08740a3800d1fde025467d81d48143289c328821d000e02fc4c88c6101422d5405181c700ce00f40a38de718fa0ac40e38147007a37d46fd81150a9e058400689df1e9a25ba051c2af0143289c32b8c611322128c1438b5307ad00864ca8980800f001c13840118c5e004461c8800800f028417e89911e6210fc8dd800701820e6c01080670142128c31f80a30026006c15990b9049207944ba814e818f2ca48e989548147028c09240c1894602847988991000e00841c6843f23761b8c385871f225a094c1658125026a195c87540a1800e00841c6843f2376028406384d10181031e06987348183264479884a3000e019c1cd837d087e030478c80c70c4a2c8c58c910d00962cac2d281ce818f128c21f80c11e323cc44c880a1000e019c1cd837d2376006c30b8e09215a193c2d28f431646031c59540c19e62128c4c880a1000e10fc8dd801b0c2e030470481e3215a195c7898a210226090a060c4811e5902861c6843f1b660e347e4800700420e3479884a30cae118c0ef80f1014602846d790a88147195c90083da814303c421f91bb1e62264425186e302d604d44b58286800f00841c6839b06fa10fc8dd8f310946185c0f580a10dc61c2c38f912d03b2028c78c8125000e1944312898d020e2c8c4fe8b188143006c1c6843f23763cc4251861701ce02840ee8ecd00320344078817b090e04cc0c7834a81433cc425180e7028603c40608d8b0142056c8328189078e04ca0a1c38d0e91046e00c86ef2275028e0c580188043348c1c684a3078e046c010818d032e04cc06087488043046c1e383bb071a07e421f91bb1e62128c4c88ecd17d2049406880190a1603c48ac8ffd0266028c80e906300423c7208dc9911e620eec0a18151071a10fc8dd86ef0236049406880190cae03c405180212159046e1dd8991087e46ec1c686ef078e107c00d86170026094c1918fa3200a046a0a8cfcd1fb6135413f414393220f1c20f838d094606340cd8197176604cc16581510661006e25189910c8a190c3258a27071a2a1c00d833103923cc47e4824f0c862a1c00d86450286075c7e6856f078e1b5a0e4c4a30c8a2644321864b144e2a1c00d83310a8e17f421f86090c0a33a41638a6d039107863318b2c83bf15d41ce801881f7152407d80090521076e16a898283ab1eec605879e82f70f1c1e58fbc818f443458c403d807a031a082c61d020a05ea0e6c25900f506fe3078a18817302e45b182ac836b2e5c5cc86588363189c10d4191a14a1f5a0c5c1db03b2433478b417d969632c4507846682f7340c0858dbe82f31e7c19d87ba82eb2a448eb848482cb027c5ba40078026001c792844282c7008c10a40af8676286a008c78f0b220042054c115001a00d405880af015a02940b190a50151058e8528161a2a6221208ac1150ffe1bf43f94155887e473a012c0251b69054e68991471b8100ee01d81fa82a306c40b24147801a0c12073c4411e8a039a066c65d019901de03b8dcc8287190c353413996aa082a01fd191007d02fe25180be824310043288f42823315e44d741119c0a0df43df82d881db3d842e883f70aa1035e21f80d681d30a9c14740e5a2d605fa06fc65b1af9033632f8042813b1e2445580b111c5026e04e88be80ff02b443d40778016133202dc4ef1cc500c602d85a1095200c202dc661187a140c2828738806319840a385d8805f0544514400b80fe016c330807b09d2168c5ef807f0cc200bc02d80df0062003403d82570cc2047c00591e30cb6198c0838009135e0ae41ec8b0500ee0c9c18e8249020e2c645b2809a80ef041c44d8f2f14cd00be006802f00fe03345664031801a13a4017873100ee00c41a24077805e168c0668278805f13a403f802f00b6198403d8076805f003402d807f0cc60f941f380cd023e002401d802f23c60394144831c81cb066c19b87391c85037e00982fa819b01fc331811f0a120f9c8f182da811b076484e407f811a01fa04ec2c913bd0236046864309d2168c76f811f09b20b7432c409b912625f47ad8ac0811b016c03f85a3213a079c0ef83e50f4e211a03fc5a309d2190c32c85f91146016c27480778b462f7a02dc09b00ee13a403f8153013a116c184805b011a05542d191f30e91027603b84e9169d026e03b84e902a609445a78074811b2d74307913b089d01de03b85a309d2190c26c83e50136023432c409b8bf62d6418f84d506450236158808d07ce168c3a4808f850e421402d82530031023603b83e707ca13640098007059a1c745ac845b211e198c3a0407780ee13a48b384dd089a01fc02d827c80ff168c8174077801a047a030c3bf0c4e01a42518fbc80bf0944196831c80ab00c404b817701b9011e0db84f700ba060c17e82af15b23e6a01cc4f700ba04e40364017802e002c10c403590020a7a012cded1a11) (q (ReplayFast.packedGroup 6 0x2042f985f9009d03f600086150c9a194c6398ccd1806178c66e85cf047e2bba07dc6550c9a14b207ac04b0101020e0008c6301123222040c00101022d440448082814f072c30c89410c26029c407893d0c5d029e05880a71e35020e000808281e7000463b8c2104c63172041cb41010631ba078c54f17c90266000809916e62da41318b6e801f048c00740ef800231a46358c130ea230a2075cc330ae5026e2b48b22810f2e7c2b48b90800300041178087168a020c64440018bee1e9c0004087800217dc11887a680133ccc04d40018012000404386130b76474c67140878c26000430a873a80e72c4c2d88b1680e301c458340098002008c2dd8ce300122c7c30a823f00e303ac58440098c2a00242d8823f162d002630a823f1625000603880010e721c6407d9036800301c403980090c2608ec07a8c93190600042b4810880e301cc11d807116f6324c02584ab0c6101c60048073047608dc038861316460ac430a8613182e000464985691906322404d80ef176e0bac63f84c3010e2fc2077c61704b611e433a40738012184c03982b501e22c8c40780ef01e503ee213921081eb11e44f340f3856203cc37486550c2a193430b86530c32090c5a28001054a15a464e8c830cea32fc0da40f181e2008c079cc21046a324a078c2b500e60024077c1eb0dd2090a039c2b50962279c07992110c2a17cc2fd86130bf212c47af8c010dda2d640ab82e31691002611880ef096208bc15a82310516195430a85fb0c9a184c30b86530c322d1411380090026038c0da81b301e22edc07e8073066220ac63f40f18caa03dc548886100e20812077c28b045e089c07880ef22b61ce2078c0130012185c30c80e30ce903be6008d0e81db14dc07640e9857a0b5453d8c0b014a04f40f591c11646405c38886570b4e18ea073c06b129101fe03f896681cb216400840df883e0f32069c51d12cd034687a8d4901be1b1415882090b66081a063c00b16be047a060c60f189900161c980d10a861564002855a817308fc579403b8c2e077401d826d08d102be3138f63077e1e1483540ad88920edc88040a3839a1c0a050c0a1000623a40518ae90142083456b800d0cf502860518ae901422a84006895b0e7a2732051c0a3047e2b5c07289cc814700344ad40a186061f9204cc09904ce09a46244099981e099460940938c9a0d84374407d822a1c8c1fd803f0b162c8a039c28b0b660ffa032c37d01dd00e6052803880c3029403940558d822552029c93f1062014c455401584120b7c0f58055014a0bf408382d912fa24fc418895912f6005483e405583fa082412e82df1f8202940f58d5f00860fc4247813705b225f449f883112b2249c6ac88aa808708e402183d680a3054c081810b1a09010e16f839b01c100f607086171c4900d60588aaa80632e845c985cd175100be07c820317922f9c197802f21ea01ec0e0402f864a03e41018d7f00622f9c19782b50cc643d42f18b790bba195c032802f01c206cc6d28d9f03a2008c2db842302b2205c6ce83cb194e26cc799893e805f0ad42ee8be7065e0cb411285b700e9008605789668037217c51a81a514f9005609f89268007000c00385b50ca208740348061013e01f41ce80f51522128c21f82c7186e07fc1088765071a142c7848015028e041c01e80a0802b01f44c880030eca07fc0038211094610fc1638c371fb601a403080f50a163c2462885b50ca2195c1df90eb21b231d2001c0211e260034003807d073a006c06e809701320054001802f03560e6c1be89910c2e083c01a85770b0e0924063403585d20294591805103d606b42d28fa1221a00d419d8a2c8043008432b8003003601f41ce8991215a16cc1578f5c804301f400a8003005e06ac14a401b8036000c0f0800300fa003400a802f03560abc591843f094604a4052837d1f42162c0498020805f005403e839b163201f41cd8419017900667d282868007006c00184151e2a0054003814700fa128c4c884510a1a041c1f091d30b76126436486b900322a1c7428bd11cfe0f1c74480831a4d00665a184fd083e0912001c07d001a00642d28015000e051c1ce838d0946264421f81070086000c09480d7018a0294543802f0dde094c08d83ff00aa03a2017c33114a2076c4c18e6f057a00ba001c015020e010c03e8007028e0e741c684a3038e00f46fc80a308c6361c001803d038e1bbc0a380cb1b6e03fc40740a3800e051c006810700fa0e741c689911e26037404c8097014201c41f58df700061b8c36e813080070cc40014043820e01f40068007028e0e741c684a309ce30dc02181ef038e037401e817d0a120264050c741189a000a021c4a3186e0294083807d001a001c0a38991018a27dc07b820f029a2cfc1988a511be6373c739810302f100660838019002a003403e839b06fa001c5918043221a27c47d080a91e65010e886898080330054003807d07360034251843f003225bc3fc89df05760b5405280ad0252221200cc01908322bbc6508aea803310643188497022a18ba00ac00d00fa0e741c6839b000e006c2518991087e185c31f8625190e2dc410e864f0ca23c4c05291cf078e006400982e903f2382414282811ea605dc14e811b02f2010c50a8331002a02844b384cb1c01028616a84030a25005600a8f3305aa0af44c2401592ce) (ReplayFast.packedGroup 6 0x5ba011c23f1e661c5c0e94015803a264404c8089003a05fc5c38023073618a483084a320521d3c6138657234a35ac00a815d0e0a35b404a80b302720c2a044c23f01110266001801d803a05fc0f581630351007611f8ab5020e007422c8099047e05ba04dc04b096245e200ec00d047e0074356809b003a2f0204dc09b014a041c053c04b09821a4a00ec09b014e029400e40a7892206a411f80a721d90076025848f003a04ec17e8106814f026c0d481671c09026e0d4823f001a3f7404d8495013b3ccc3d5409b847e00347ee8bc0813308fc481406b89ee052410f4019829201742d580190441007600e81bd020d007604c809b000f001c4c8806703d601ac00e82cf015e10640728106803b01ac00e899100ce07ac003861f020e0bd405780e481370264035800d01ce067404c806b171d02660db810681271d8460540898046088a023c089008e20645644089801a260a023c0471135021e73e8e79098e378a01cc1eb007100060008d82810b00040b2408380021b62040c00103f501f6000901880f300048ef405b8002398a027c0010d2101160008a36807f00040f1403180022992016c0010cb1002600482d88057260c15e8a30804f000402d401f801a25c200ec00d1229004e0e185410a860e9c08c4001802617dc12680810026000432686530bbe012c00e801f0c2a184c0138c7b195e335c6718c950b9e12ac11c8b150a9e3092013c01f0c2e020402580130002193432985df0c26474c02084ab092a31dc7c88cd2803b020400983c71036007c24786550be6193430986170ca617e40258489003a096c5d48b9f05e612ac013401f8026000432686530bb6007c00980810c2a17dc2f986130c2e00ac66e804b04b632345d182330b0202a2015c081005a08e4015402d802602041e4881b023a195430a864d0c26185c3298c930152096c0da402b81020f241e58013005a00ac671402d802602041e4881b0796047400086150c26185c054823304b603ac0188b8d061a2e72015c081197632b461082330ea2310200fc01f00020422013c5651645007e00f80131036020400086530c9a176c07a83cb004e067c01586130102011430a810a804f0004013803f005a32a40448c68807f004c0008c7b0112335a016c081000200b46318233047203ba016c5cb010a02045fd8bf106ce159411c80f10765009e000802a803f11c400f8a03000202041e48c6b011232ca00fc3ab206d004e04080830472020400f80010c9a194c2f183cb0792020c0978013009e195430a85f70be6184c30b861900f202a463b8c21004e0274079905d04d2104c88a8b82804f020400f80010c9a194c2f180130c2a184c041812f0bee0f2c2f983c900f202a41198c41197632b41b38027009e334c61086170c321e74140900d20ba029c1fb8cc6803f004c00e8cdd009e020c040801f007e08cc016403f803a004a00fc013009e02041e3801d0002193432985e30c2a184c639803f183d004e02780830102000430a864d0c26194c0098233003e31cc60f8cdd005a0f1c2f1803f999a32ac2e7854f162900b661d8cdd0bee17cc3098cb70b0a026a00fc001003e00ae63b808919a5007e0418013003e02041e4802b0c2e096c81b811301f500ae04080830466013c32a85f70be61934309865305e62e8c1e483cb00f2021c591401f810204bc07f401381ea00ac01f80810caa186430b808321a2004c070818710e200b43298001050e123c2f98613003e30041a8876301321ba45978782807f194c000802b050e03d402780830102195430a85f70c9a184c30b82f301261e0c11990910f4e47d2015c613009e03d440780830102000430a85f70c2e194c119807d01fa040c0158b8d0a9e00fc84887a70b7500ae040802b091e020c2f986170c3221c400790d1002603ec00f41038102123c04186550c9a185c329861905e6003c12d8c0902062f1a03ec0810caa17cc32686170ca6186403e82f321a2096c0bd40fd8102123c04186170c322e74007825b17f2040c5de407d8102020c119848f009e000432a86150bee17cc32686130c2e194c30c83c70bc6161403e8b230a62003c043409380022e345c982690d1d013e0418081009e067c09580930c2e020402286150c320b9c07e8ab50ff625c4058810e822702041e580810256067c02280010c2a17dc2f9864d0c26194c1e485e300f2042e054810f022903f624786550c2a185c30c82e70dd2301c3eb409381060204027812b0c2e185430c809305ce1a1a049c0010ca6020c040804f0472063c3b182810256185430c809318e6307c62c826305ce23da049c65301060204027818f085204ac30a85f70c26147c03a81c50532479c31987a70e75013e0278083010200041a8804b012503ee04180810002261c049404f81060204000861701f6013c07e83c9206e096c5c98085171103f630b80810be617e407a80fd04b6121a07fc1271745013e07f8655014a0604040804f07921aa481b404f814a03ec000804f021604266398089199903fe04180ff01020004084812f02262e4c0448ba08227185430986170c3206ca084c08301fe03ec30b8619009e04240858ccd18062aac4b380b510f9042e30b845716ae2aaa084c0ff0102012c07ecba30c2a185c30c82e70fad013e07e804f003a2e7207fc0810c2e186409380e0809f)))) (q (q (ReplayFast.packedGroup 6 0x17fc0224019802a006409780768033005400c8645024a00b4005802301421e6429081832386009c19186ef0276018a013d089027613543714023802a0064092800b0c1e049c19186b3135e0fb412a82ab06ae001c0c191a30abd0066092813702a1005603d800b80ce0054005845900320cd40958145027a0a347cd80468033000c00c83130492034400380150256008c033813d1d8e14dc2cf83d9115e039200cc01502560064011c435017100661628017002a0c6c15c812b027a019c1698ec703d601b4072401580160344003801500320c7482f831f0492094c16680670a6e013c27885ab00ba2cc40c281b91dd212ec1d18c708033002c00c8023004e148459840238016006401180d1000e019c29b801500620194124804e8047066c22c84f100ae00cc0118c4c80631914005807d08b200640cd8169002a046c62683370c06183414b82f100ce04440818f0301c90066001801880470c5c146827e8033008c005845909e200642d5805d166200340c281b910e23ba4096874080330c9c00584590062067c00c805f0686290202fc00b01a21164003837f01e500660058459006206e40118019002a313404881470c060b3407b814d0116021a027cef101c900c600584f10302470c011801908b231343a08603058a0b3408b80e28047002c27880d1000e06bc0cb885b1662470c05280310236030c0628023002d00c6067800a804702e40868e048033002c278860f0646094c00c81af10b6470c39740198c1e002c22c8c4c802b002c27881510016116427880150306008c0d78019018204fa011c4f1063a0c7c128860f06ae04dc0504015801613c402b8015026e00c409a80228063002c278845900ae00540cd801902b61d0200ac0150142049c08d40198016116406880190c8a01f40038137128605a40cd8067083e0de403a8c4d052e180c07380e50b121cdc08180ec8033002c006810e80170344003801901ca013c00580670a6e017c1ee8c3f027a019c001803080bf013c06880070256049408a404f8032039405e80d1000e039c027805f024a047c001813f021a09da02fc01901ce02f403380e507ba034400380e50d56000c086404f825604f400c8067008f000c08e4031a20e02e200cc05d00f2013c333800d00be006481f800300ba16ac023806a8033013c03c866700be13dc2d586450062006202fc05d00f22cc402f82d106a60bbc0f8411580160c7418f82490c1e019c8b2813e81a3045463e80d10ac6040c033853b12721b7c0a08064818f405c0884077825604940a1404f809e13dc32d800b039a01dc0f68dd1097501de027865b0016073445780c700ee0b34172410f809e017427b812b030a2cc40dc8521014211148064109821e01cc084824b0162286c0b0c4931d4d03be077901b1301057602a82d682b7049c09f415983d60034702837d0e22001c1bf801a82af3ccc00e40af80aa0b52039c0f100e6400c05740a7879e003400b801d014e3cca0a9c017016a0202053c00d08b240ec05283cf014e041a080cc0b013100f60908f430c8e00f2026c04d02f1014602881531bb604046974151823e02820a7c4c50a15053626283ee829713141f840a189be02820a1c4e1014104fe27180a082770f9c050413789fe028209ac501014104ce28380a082631424050412f89fa0282095c14d0141049e22680a0824b13ac050412389ce028208fc4470141046605282b6805f003401740fb9db6142a054c00d002d015615e82bb0151006e07a81f301f5002e00180550b4a462462390f503d600340058055064e019c068801b023204f40a680a1023b02e488380e482330c8c15c807185a6005a032c2cd0459006e003801b20ae01c2005c00d0016311c03380d1000e14dc08c81eb0562423c2ee865120b6155408f806482330154158830880ab0ac402a40719556290479780708037006c079c34301e50156124806701a20154003408f8b561d244b5808e822b35240884007800e2c62023c007008d00ae003802a81d3001c074407f800e01fa029c00700a5044e003880e8037001c00d4111800e2c8a087c00712f50436003829a8217001c3904109800e0432083c0070f39040e00391d281ff001c47640fd800e26ca07dc00711ad03d6003893e81e7001c51a40f1800e238a077c007120903ae003890881cf001c59540e5800e2a6a05fc007146102f60038b048173001c56440b3800e27fa057c007119102a600389968133001c5044089800e2132040c007113501ce00388aa80e3001c4364067800e2ca2011cef300e9007600389f48013001c15a8ac9001a005c8e980090a7e044400382b523a616bc29f800d002e0abc05280b50162226c40781b70426405c38886570b4e0ef2004c007001a005c5648009014a02d4058889b0136203a004c007055e002200bc007130500560a580a0802301cc0384007820e001c00e839b04e2001c00e839b017e05c2003c015003a00440118007003a000c0088015003a008c7b78067001a07a4044800d002a00740088f6f0046019c00b864505c208643858f17065e0c44040861b01790226135801c8047198c0d0846480230264006823f004600744c8806703d60224111862b002202a416c8c39015e10ca054c23f003d022611f8ebf003d008e22c801d17c208fc0068971047e02e401180a50322) (ReplayFast.packedGroup 6 0xea009c00301f2000400e8021001a259c0708013092600f4007c04f1b1900060278000800f17245dd4001801a012c010808b00ca000c00680f90046193c323800f00022a4403b40018006011400680f902be01fc8688007000205ec63e400f8006003449b806f001e05cc1ef802507b6097c03a8282804b006418f80251ff9012e010800d12ce00c40278da68063000c24980310095022e001896701f2038401b8d89007b069c0d1803c8113000c4a84087809e0b1c0318f1880cb00340108065115a00bc48f897d204203544948833002a01ea032c00d130200860018f33002a27140b089d68023013c00a8045077e06fc03280111e32121464590fb08a5006600180230ca2047c043812b026604c4029813f004221c4166808f0031021e08f804f0046194402282290141021600180128103124c005401b800231c2007c00f003501fe119801a808f011c00d407d8476006a03cc22f003501d611a801a809b08e400d404b868600fa013c01b0096009c011404b80860134025801700aa01d4039c04b006e19440394075877e01d2012c055004901de32882170ad901d60228489090a009408f407387be018a038c4cb005d00c60d38493007d00460088030800b02b4002406f802243ca036c011054501a600882c280cf00440c940658022032a031c01110c10186008882a80bf0044505405580221a52029c0110ae101466a08004809f12bc002404d9e560012025c65d0009011e31a8004808b189400240438c46001201fc011148100f600888268077004419840378022071a01ac0110f7900ce00887c4805f004449a402d80221e82015c0110ef9009e31b80048047087400240218022313200ec0111671006e7ac8004802f0c0c0024015990e0012009c005060600344a891ed1e662712008cfb10009002e01a89668013159c7f886a30655001e00284af07e5001600180a9000a004c05f40058022001400580bf22de0014010800b055e001c17e81b7009641cc11e40078226400c05c40058042116400a82cf000a171c00b800703d6370c0338009022601cc08480e90046026405881588013005c00381eb00ce370c00285c7002a008417e81b70096091c14e80090baa03fc00d82bd14f63adc09e832705263eb200dca1b085a02ca003c0150042001c00d4017804e007400b801b82263d240804017804e0084003c0551f12026a002c02101ce43d40158017002a02a400280f10132302c0f991dd000d0016054800501ce005c01080b10059005e0068021003600bc002c00d002e039c01090f5000a02ba017c2fd020d00ae0538020803700cc015802f003602a2019c0e7004243d4002402f8042039c017802c8057039c010802f0456044a010c0210172004c0548081221602fa010c02100160012010c06f06aa02fc054802b0375004e0098004803b001c0f980ea80230cec0068010803707ac605803305b1004e0068013000602e2009c00b002e020405a8156800b02a400e8003000a01ec03380270026169c32b864f0036044c39e80b88037000c25681b90172039429584f9192e04ba002c0050152000c167801182a602e2002c1570151000e00880030946001400d800d0736309c8308725067a16840528651234a15042a181eb006e023401081390e16057400b4021812a036a00dc011000e000c0068017008e03aa002c01b094610fc0028f67058d001600d84a300062644008800d00420e6c81490611e96036489c8657024646940f5806701be00ec07a8053000a0f740218d68807741b400d4021801a00440018007003602940778111000e1cdc0758195002d006e00880030946309c60d800706fa003400d81110a6a1554886810a8037128c5f68123087e3c5478c81ff0332006c8ed814e803710fc2518f19077e189c0948011000600345f68123184e001c3258c1b06fa3c544c8811300d205d4042809f0a66019c02285550036042c1ee86ab00fe0082008c011024100960c7814e802318946218d4100062644006820d0c4a129431f843f043a055464382c70c8e19441db83bb0076289c1e3802501ae3aa401f824102da0a3476e81c50dce449c24383ed01f604f401e804d020a01440af874b002228942c581f3130101363cf87bb10562f6a01ed18d02be1e2a012c4a50c7e00343128155043a19445139161078e10fc658820d0006191c01d83bb058e321c4c88d41014a00f406e8a2122720ba40e3860d012e01340b6822f051a3b746268179020a01440af80cd144a253c0d18024809b071c12085b3239a3954026404783e60b640308aec8047008c0884033811202d404c402b824a00ac0198047192e019a023c4f5017100ce27b80e4805713e427881250cae004c27a84f701ca02f403780b9086a003401580071ed614441aa8342805713c405e84f50172049400b8657002600ac777811300e207ac258870517d6156a00cc14b1286049405040138032004c05c8435004e019c00e800d002e30e415d81eb1ef2031a011c067020609ba009c027004607ac005855b0c1a004a011c00d0046005a018c31322120ffa016cafd0225009e00a802d000e00c4072800d002e009c4c880b8806300340168007002e07cc576837d06fe2d5405c402d801603aa013c02700160322013c1f3187203f41bf8aec804730e400e40198256002c00c860b0c1a)) (q (ReplayFast.packedGroup 4 0x1f841bf8009221a200a004c7b50012427c3c5400980860efc3c2804f0362008c32886470c9e021c305860f08961e9c041874900f2015c143400780022032002c001001a001400180850f3e02d4070809d010a02d48ae8015006e4324799854f005a1ea40d28d90800b1ddc000c00d0006000400280b1138a03e48f68007064e017c61c8003002a000405889c5007e029407c804f0046193c3288063001e04ac0a48705156a07cc47282ff14e2004456183dd00823d82003c003000a0004058803f002a3cd400540059302000c0048007011201c407c800123da0c9c00a89670926029407c804f0046193c3288063001e05243828519003e13e42428005077e028c4bc80490b160462007c31f00a63ff2004c0150025001e003802701f200040528015009e008c00e806900e60afc03e804d00fe003c75080bb1d46389c0048e44801f00c44b340078006000400a800701022542003c023002a259c0278001014a003c2b68981005e069c7078dff000e019c708400f800603e48f64001802a000c010800d12ce0004044849300ca009401e80f9006e03840074025801a259c0448493130200341938071039a004c4b380d3085a25042d58059201a0e2c381401392ce069c01740018006004c00080f9004200344b38065004a3bec4a840258032) (q (ReplayFast.packedGroup 3 0x54000880d000600040068005000e002413087e10f3e152c3da8c7d1a920aec1be8803101238148558f79016e02ac21b8029187100263cf87b500061e2c3f0809321c61eec03d8776800f00040194005800200343cf8009006a001401581f3187200b2002c0010012001c002800d0f3e00b400587bb1e6600e4605400b8006002a004c009000e0014000800d0f3e003c3dd80610541003e00180090017001400384f7001a16ac02e80150c8a016c023800b03060614013805510e2006c00c919d0835002e00185ab00ba13dc035806c80130004006879f0f1623cc3fd4007802a0034000879f000a001c3fd87d30006) (ReplayFast.packedGroup 0 0x51002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33640 : (runProg 6 (evenMask 217) (s33640,get4 s33640 0) p33640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h100 h104 h107 h116 h117 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33640 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4896,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R (R Z5541 u63 63) u127 127),Z897,Z897⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6332 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2956 121),Z7458,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R Z5043 u117 117),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R Z1124 u94 94),Z5738,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2235 107),(R Z6536 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3420,(R (R Z7754 u28 28) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z551,(R Z5308 u117 117),Z551,Z551⟩,⟨Z1439,Z5850,Z1439,Z1439⟩,⟨Z2431,Z6760,Z2431,Z2431⟩,(R Z4034 u117 117)⟩,⟨⟨(R Z701 u94 94),(R (R Z5416 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1730,Z6092,Z1730,Z1730⟩,⟨(R Z2661 u116 116),(R Z7058 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4776⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4935,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z943 u3 3) u23 23),(R Z5577 u117 117),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u71 Z2018 71),(R Z6394 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z7520 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),Z5198,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R (R Z5767 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u107 Z2269 107),Z6592,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3503,(R Z7792 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z583,Z5327,Z583,Z583⟩,⟨(R Z1497 u94 94),(R (R Z5867 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2490,(R (R Z6843 u28 28) u104 104),Z2490,Z2490⟩,Z4286⟩,⟨⟨Z770,(R Z5438 u91 91),Z770,Z770⟩,⟨Z1755,(R Z6150 u104 104),Z1755,Z1755⟩,⟨(R u126 Z2809 126),(R Z7133 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4800 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4961 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5616 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2115 121),(R Z6442 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3123 u116 116),(R Z7596 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z470,(R (R (R Z5221 u63 63) u91 91) u127 127),Z470,Z470⟩,⟨(R u57 Z1253 57),(R Z5784 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u100 Z2286 100),Z6652,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3649⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5372 u63 63) u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5986,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z6898,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4570⟩,⟨⟨(R Z806 u72 72),(R Z5470 u91 91),(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1803,Z6212,Z1803,Z1803⟩,⟨(R (R Z2875 u117 117) u127 127),Z7201,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4835⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5011 u63 63) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1076,(R Z5648 u117 117),Z1076,Z1076⟩,⟨Z2171,Z6492,Z2171,Z2171⟩,⟨(R u126 Z3304 126),(R Z7693 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z489,Z5274,Z489,Z489⟩,⟨(R Z1336 u94 94),(R Z5833 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2345,Z6708,Z2345,Z2345⟩,Z3821⟩,⟨⟨Z652,(R Z5399 u117 117),Z652,Z652⟩,⟨(R Z1656 u94 94),Z6032,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2612 u116 116),Z6988,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4722⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z6288 u116 116),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7322 u28 28),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R (R Z4867 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),Z5549,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1957,(R Z6342 u116 116),Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z7465,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5047 u117 117),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u71 Z1158 71),(R (R Z5742 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2239 107),(R (R Z6550 u28 28) u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3428,(R (R Z7762 u28 28) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z561,(R (R Z5312 u63 63) u127 127),Z561,Z561⟩,⟨Z1458,Z5854,Z1458,Z1458⟩,⟨(R u107 Z2440 107),Z6780,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4054⟩,⟨⟨(R u71 Z733 71),(R Z5421 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1738 u36 36),Z6110,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2665,Z7073,Z2665,Z2665⟩,Z4782⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4945,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R Z5582 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2023 71),Z6406,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,(R Z7537 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z446,(R Z5204 u117 117),Z446,Z446⟩,⟨(R u84 Z1213 84),Z5771,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z6610 u104 104),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3521,Z7812,Z3521,Z3521⟩⟩,⟨⟨Z588,(R (R Z5339 u63 63) u127 127),Z588,Z588⟩,⟨Z1554,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1554,Z1554⟩,⟨(R Z2502 u104 104),Z6852,(R Z2502 u104 104),(R Z2502 u104 104)⟩,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u8 Z778 8),(R Z5456 u91 91),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1763,Z6166,Z1763,Z1763⟩,⟨(R u126 Z2816 126),Z7146,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4806 u91 91)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1023,Z5632,Z1023,Z1023⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6450,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3197 126),Z7604,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z477,Z5233,Z477,Z477⟩,⟨(R u121 Z1271 121),(R (R Z5788 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2313,(R Z6668 u116 116),Z2313,Z2313⟩,Z3725⟩,⟨⟨Z631,Z5377,Z631,Z631⟩,⟨Z1637,Z5994,Z1637,Z1637⟩,⟨(R Z2556 u117 117),(R Z6922 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4634 u117 117)⟩,⟨⟨Z811,(R (R Z5484 u91 91) u117 117),Z811,Z811⟩,⟨(R u100 Z1853 100),(R Z6228 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2884,(R Z7217 u28 28),Z2884,Z2884⟩,Z4852⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5017 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,Z5710,Z1088,Z1088⟩,⟨Z2186,Z6502,Z2186,Z2186⟩,⟨Z3317,(R (R Z7725 u104 104) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z493,(R (R Z5291 u63 63) u127 127),Z493,Z493⟩,⟨(R Z1340 u94 94),(R (R Z5837 u63 63) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2382 126),Z6717,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3854⟩,⟨⟨Z663,Z5403,Z663,Z663⟩,⟨(R u1 Z1666 1),Z6046,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R Z6995 u28 28),Z2623,Z2623⟩,Z4741⟩,⟨⟨Z859,(R (R (R Z5502 u63 63) u91 91) u127 127),Z859,Z859⟩,⟨Z1908,Z6298,Z1908,Z1908⟩,⟨(R u57 Z2941 57),Z7407,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4921,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z5563,Z907,Z907⟩,⟨Z1969,Z6356,Z1969,Z1969⟩,⟨(R u121 Z2964 121),Z7485,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5051 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),(R Z5747 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R Z6560 u28 28),Z2254,Z2254⟩,⟨Z3445,Z7769,Z3445,Z3445⟩⟩,⟨⟨Z573,(R Z5319 u91 91),Z573,Z573⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5858 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2461,(R Z6791 u116 116),Z2461,Z2461⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5426 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z6118,Z1744,Z1744⟩,⟨Z2677,(R Z7080 u116 116),Z2677,Z2677⟩,Z4791⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4950,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1002 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2051 u36 36) u39 39),Z6416,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7588 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z456,(R Z5212 u91 91),Z456,Z456⟩,⟨(R u84 Z1221 84),Z5776,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6632,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3632,(R (R Z7848 u104 104) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z593,Z5349,Z593,Z593⟩,⟨(R (R Z1601 u91 91) u127 127),Z5962,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2506 u104 104),(R Z6883 u116 116),(R Z2506 u104 104),(R Z2506 u104 104)⟩,(R Z4350 u91 91)⟩,⟨⟨Z790,(R Z5461 u91 91),Z790,Z790⟩,⟨(R (R (R (R Z1790 u3 3) u36 36) u39 39) u43 43),Z6180,(R (R (R (R Z1790 u3 3) u36 36) u39 39) u43 43),(R (R (R (R Z1790 u3 3) u36 36) u39 39) u43 43)⟩,⟨Z2826,(R Z7168 u116 116),Z2826,Z2826⟩,(R Z4810 u91 91)⟩⟩,⟨⟨⟨Z265,Z4985,Z265,Z265⟩,⟨Z1051,(R Z5639 u117 117),Z1051,Z1051⟩,⟨Z2136,Z6464,Z2136,Z2136⟩,⟨(R u126 Z3202 126),(R Z7648 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z481,Z5245,Z481,Z481⟩,⟨Z1296,Z5823,Z1296,Z1296⟩,⟨Z2325,(R Z6680 u104 104),Z2325,Z2325⟩,Z3752⟩,⟨⟨Z638,(R (R Z5381 u63 63) u127 127),Z638,Z638⟩,⟨Z1641,(R Z6010 u104 104),Z1641,Z1641⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6937,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4682⟩,⟨⟨(R u1 Z825 1),(R Z5489 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6244,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z7252 u28 28) u104 104),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,Z4857⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5032 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5716 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2220 107),(R Z6516 u104 104),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3325,(R (R Z7736 u28 28) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u107 Z523 107),Z5298,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5841,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u126 Z2390 126),Z6733,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3982⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5407 u63 63) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1694 65),Z6056,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2631,Z7002,Z2631,Z2631⟩,(R Z4747 u117 117)⟩,⟨⟨Z881,(R Z5506 u91 91),Z881,Z881⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6310 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7440,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R Z4888 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4930,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z915,Z5569,Z915,Z915⟩,⟨(R Z1974 u104 104),(R Z6364 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7492,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5055 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R (R Z5751 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6572,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3489,Z7783,Z3489,Z3489⟩⟩,⟨⟨Z577,(R (R Z5323 u91 91) u117 117),Z577,Z577⟩,⟨Z1487,(R (R Z5862 u63 63) u127 127),Z1487,Z1487⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6802,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4234⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1751 100),(R Z6132 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7128 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4795 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4955 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1010 84),Z5611,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2100 57),(R Z6432 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3118 u116 116),(R (R Z7592 u28 28) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z461,(R Z5217 u91 91),Z461,Z461⟩,⟨Z1235,Z5780,Z1235,Z1235⟩,⟨(R u100 Z2282 100),Z6644,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3642⟩,⟨⟨Z597,Z5367,Z597,Z597⟩,⟨(R (R Z1605 u91 91) u127 127),Z5976,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2516 57),Z6892,(R u57 Z2516 57),(R u57 Z2516 57)⟩,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z797,(R Z5466 u91 91),Z797,Z797⟩,⟨(R u100 Z1794 100),(R Z6196 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2858,Z7193,Z2858,Z2858⟩,Z4824⟩⟩,⟨⟨⟨Z291,Z5006,Z291,Z291⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5643 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6478,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7653,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z485,(R (R Z5267 u63 63) u127 127),Z485,Z485⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5828 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2336,(R Z6688 u104 104),Z2336,Z2336⟩,Z3794⟩,⟨⟨(R Z647 u69 69),Z5395,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1652,(R Z6024 u116 116),Z1652,Z1652⟩,⟨(R Z2607 u116 116),Z6976,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4702⟩,⟨⟨(R u65 Z843 65),(R Z5494 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7288 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,Z4863⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z5039,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1114,Z5732,Z1114,Z1114⟩,⟨(R u107 Z2224 107),(R Z6528 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3355,(R Z7742 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z546,Z5304,Z546,Z546⟩,⟨(R u84 Z1435 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2401,Z6749,Z2401,Z2401⟩,Z4010⟩,⟨⟨Z689,(R (R Z5411 u63 63) u127 127),Z689,Z689⟩,⟨(R u65 Z1704 65),Z6068,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,Z7038,Z2657,Z2657⟩,Z4768⟩,⟨⟨(R u84 Z891 84),(R Z5517 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1928,Z6318,Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R Z7449 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4897 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z899,Z5545,Z899,Z899⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6334,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),(R Z7459 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z5044,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R Z1126 u94 94),(R Z5739 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2236 107),(R Z6542 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3422,(R (R Z7757 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z553,(R (R (R Z5309 u63 63) u117 117) u127 127),Z553,Z553⟩,⟨(R u84 Z1440 84),(R (R Z5851 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2432 107),(R Z6762 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z4038⟩,⟨⟨(R Z702 u94 94),(R (R Z5417 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1734 u36 36),(R Z6094 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2662 u116 116),Z7059,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4777⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4936 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),Z5578,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2019 71),(R Z6396 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z7522 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,Z5200,Z436,Z436⟩,⟨(R u8 Z1198 8),Z5768,(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6596 u116 116),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3505,Z7793,Z3505,Z3505⟩⟩,⟨⟨Z584,Z5334,Z584,Z584⟩,⟨(R Z1498 u94 94),(R (R Z5868 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2493,(R Z6844 u28 28),Z2493,Z2493⟩,Z4290⟩,⟨⟨Z771,(R Z5440 u91 91),Z771,Z771⟩,⟨Z1756,Z6154,Z1756,Z1756⟩,⟨(R u126 Z2812 126),(R Z7134 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4802 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4962 u91 91) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5628 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2117 121),(R Z6444 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7597,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z472,Z5224,Z472,Z472⟩,⟨(R u57 Z1254 57),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z2288 100),(R Z6656 u104 104),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3663⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5374,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5988,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),Z6903,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4574 u117 117)⟩,⟨⟨(R Z808 u72 72),(R Z5471 u91 91),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u107 Z1805 107),(R Z6216 u104 104),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2876 u127 127),Z7203,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4836⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5014,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1077,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1077,Z1077⟩,⟨Z2180,(R Z6494 u28 28),Z2180,Z2180⟩,⟨(R u126 Z3305 126),(R Z7696 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z490,Z5275,Z490,Z490⟩,⟨(R Z1337 u94 94),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2346,(R Z6710 u116 116),Z2346,Z2346⟩,Z3822⟩,⟨⟨Z653,Z5400,Z653,Z653⟩,⟨(R Z1658 u94 94),Z6036,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2613,(R Z6990 u116 116),Z2613,Z2613⟩,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z5499 u91 91) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,Z6292,Z1898,Z1898⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7354 u28 28),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,(R Z4879 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4901,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R (R Z5550 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1959,(R Z6344 u116 116),Z1959,Z1959⟩,⟨(R u121 Z2961 121),(R Z7479 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,Z5048,Z387,Z387⟩,⟨(R u71 Z1161 71),Z5744,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2240 107),(R (R Z6552 u28 28) u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3430,(R (R Z7764 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z564,(R Z5314 u91 91),Z564,Z564⟩,⟨Z1461,Z5855,Z1461,Z1461⟩,⟨(R Z2451 u127 127),(R Z6783 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4058⟩,⟨⟨(R u71 Z736 71),(R Z5423 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1739 100),Z6112,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2667,(R Z7077 u104 104),Z2667,Z2667⟩,(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4946,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2024 u104 104),Z6408,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3079,Z7538,Z3079,Z3079⟩⟩,⟨⟨Z450,Z5206,Z450,Z450⟩,⟨(R u84 Z1215 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2274 107),Z6614,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3522,(R (R Z7844 u104 104) u116 116),Z3522,Z3522⟩⟩,⟨⟨Z589,Z5344,Z589,Z589⟩,⟨(R (R (R Z1579 u15 15) u23 23) u63 63),(R (R Z5872 u63 63) u127 127),(R (R (R Z1579 u15 15) u23 23) u63 63),(R (R (R Z1579 u15 15) u23 23) u63 63)⟩,⟨Z2503,Z6855,Z2503,Z2503⟩,(R Z4326 u91 91)⟩,⟨⟨Z785,(R Z5458 u91 91),Z785,Z785⟩,⟨Z1765,Z6172,Z1765,Z1765⟩,⟨(R u126 Z2818 126),(R Z7147 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4807 u91 91)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4968,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1032,Z5633,Z1032,Z1032⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6452,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3198 126),Z7639,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z478,(R (R Z5234 u63 63) u127 127),Z478,Z478⟩,⟨(R u121 Z1279 121),Z5817,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6672,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3726⟩,⟨⟨Z632,(R Z5378 u117 117),Z632,Z632⟩,⟨Z1638,Z5996,Z1638,Z1638⟩,⟨Z2560,Z6923,Z2560,Z2560⟩,(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5486 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1859 100),Z6232,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2885,Z7227,Z2885,Z2885⟩,Z4853⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5018,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5712,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2187,Z6506,Z2187,Z2187⟩,⟨Z3319,(R Z7728 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5294 u117 117),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1358,Z5838,Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z6719,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3866⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5404 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),Z6048,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,(R (R Z6996 u28 28) u104 104),Z2625,Z2625⟩,Z4744⟩,⟨⟨Z864,(R (R Z5503 u91 91) u117 117),Z864,Z864⟩,⟨(R Z1919 u69 69),Z6300,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2945 57),(R Z7413 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4885 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4922 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,Z5564,Z908,Z908⟩,⟨(R Z1971 u104 104),Z6358,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7486 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5052 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5748 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2255,(R (R Z6562 u28 28) u116 116),Z2255,Z2255⟩,⟨Z3446,Z7775,Z3446,Z3446⟩⟩,⟨⟨Z574,(R Z5320 u91 91),Z574,Z574⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2463,Z6792,Z2463,Z2463⟩,Z4190⟩,⟨⟨(R u71 Z745 71),(R (R Z5427 u91 91) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z6126,Z1746,Z1746⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7085 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4792⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4951 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1004 84),(R Z5604 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7589 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z457,(R Z5214 u91 91),Z457,Z457⟩,⟨Z1223,Z5777,Z1223,Z1223⟩,⟨(R u107 Z2278 107),(R Z6634 u104 104),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3633,(R Z7849 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z594,Z5350,Z594,Z594⟩,⟨(R (R Z1602 u91 91) u127 127),Z5964,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2507,Z6887,Z2507,Z2507⟩,(R Z4358 u91 91)⟩,⟨⟨Z791,(R Z5462 u91 91),Z791,Z791⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z6188,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R (R Z2848 u23 23) u39 39),Z7188,(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,(R Z4811 u91 91)⟩⟩,⟨⟨⟨Z267,Z4989,Z267,Z267⟩,⟨Z1054,Z5640,Z1054,Z1054⟩,⟨Z2140,Z6468,Z2140,Z2140⟩,⟨(R u126 Z3204 126),(R (R Z7650 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z482,(R (R Z5246 u63 63) u127 127),Z482,Z482⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5824 u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2326,(R (R Z6682 u104 104) u116 116),Z2326,Z2326⟩,Z3756⟩,⟨⟨Z641,Z5390,Z641,Z641⟩,⟨Z1642,(R Z6012 u104 104),Z1642,Z1642⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6955,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4686⟩,⟨⟨(R u1 Z827 1),(R (R Z5490 u91 91) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6248,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7253 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R Z4858 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5036,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,Z5729,Z1103,Z1103⟩,⟨(R u107 Z2221 107),Z6518,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3327,(R Z7737 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u107 Z526 107),(R Z5299 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1431 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2391 126),(R Z6738 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3986⟩,⟨⟨Z679,(R Z5408 u117 117),Z679,Z679⟩,⟨(R u65 Z1695 65),Z6058,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z7005,Z2632,Z2632⟩,Z4748⟩,⟨⟨Z882,(R (R (R Z5507 u63 63) u91 91) u127 127),Z882,Z882⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6312 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2949 121),(R Z7444 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4889⟩⟩⟩,⟨⟨⟨⟨Z35,Z4931,Z35,Z35⟩,⟨Z917,(R (R Z5571 u63 63) u127 127),Z917,Z917⟩,⟨Z1975,Z6368,Z1975,Z1975⟩,⟨Z3018,Z7508,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5056 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R Z5752 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6576,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3491,(R Z7787 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z578,(R Z5324 u91 91),Z578,Z578⟩,⟨Z1490,(R Z5863 u117 117),Z1490,Z1490⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6808 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4246⟩,⟨⟨(R u71 Z751 71),(R Z5433 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1752 100),Z6136,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7130 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4796⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4956 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1013 84),Z5612,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u57 Z2102 57),Z6434,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3119 u116 116),(R Z7593 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z462,(R (R Z5218 u91 91) u117 117),Z462,Z462⟩,⟨(R u57 Z1239 57),Z5781,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2283 100),(R Z6646 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3644⟩,⟨⟨Z598,Z5368,Z598,Z598⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6893,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4546⟩,⟨⟨Z800,(R Z5467 u91 91),Z800,Z800⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6200,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7195,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4825 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,Z5007,Z292,Z292⟩,⟨(R (R Z1073 u69 69) u117 117),Z5644,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6484,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3301 126),Z7656,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z486,Z5270,Z486,Z486⟩,⟨Z1316,Z5829,Z1316,Z1316⟩,⟨Z2339,Z6690,Z2339,Z2339⟩,Z3799⟩,⟨⟨(R Z649 u69 69),(R (R Z5396 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1653 u94 94),Z6026,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2608 u116 116),(R Z6977 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5495 u91 91) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1877,Z6272,Z1877,Z1877⟩,⟨(R Z2926 u116 116),Z7289,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z5040,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1118,(R Z5734 u117 117),Z1118,Z1118⟩,⟨(R u107 Z2226 107),Z6530,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3378,(R (R Z7743 u28 28) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z547,Z5305,Z547,Z547⟩,⟨Z1436,(R Z5847 u117 117),Z1436,Z1436⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),Z6750,(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,Z4022⟩,⟨⟨Z691,(R Z5413 u117 117),Z691,Z691⟩,⟨Z1706,Z6076,Z1706,Z1706⟩,⟨Z2658,(R Z7043 u28 28),Z2658,Z2658⟩,(R Z4769 u91 91)⟩,⟨⟨(R u84 Z892 84),(R (R Z5520 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,Z6322,Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4893 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4898 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),Z5546,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6338,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2958 121),(R Z7463 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z5045,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R Z1127 u94 94),Z5740,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2237 107),(R Z6544 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3425,(R Z7758 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z555,Z5310,Z555,Z555⟩,⟨(R Z1443 u91 91),(R (R Z5852 u63 63) u127 127),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u107 Z2434 107),Z6763,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z4042⟩,⟨⟨(R Z703 u94 94),(R Z5418 u91 91),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1735 u36 36),Z6100,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2663 u116 116),Z7071,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4937 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R (R Z5580 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2021 71),Z6398,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7532,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z440,Z5201,Z440,Z440⟩,⟨(R u84 Z1209 84),Z5769,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2271 107),Z6600,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3506,(R Z7796 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z585,(R Z5336 u117 117),Z585,Z585⟩,⟨Z1499,(R Z5869 u117 117),Z1499,Z1499⟩,⟨Z2499,(R (R Z6846 u28 28) u116 116),Z2499,Z2499⟩,Z4294⟩,⟨⟨Z774,(R (R (R Z5442 u63 63) u91 91) u127 127),Z774,Z774⟩,⟨Z1757,(R Z6162 u116 116),Z1757,Z1757⟩,⟨(R u126 Z2813 126),(R (R Z7135 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4803 u91 91)⟩⟩,⟨⟨⟨Z141,(R Z4963 u91 91),Z141,Z141⟩,⟨(R (R u84 Z1021 84) u116 116),Z5630,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2119 121),Z6446,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7601,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z473,Z5227,Z473,Z473⟩,⟨(R u121 Z1268 121),Z5786,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,Z6664,Z2295,Z2295⟩,Z3690⟩,⟨⟨Z628,Z5375,Z628,Z628⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5990 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),Z6905,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4582⟩,⟨⟨(R Z809 u72 72),(R (R (R Z5472 u63 63) u91 91) u127 127),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨(R u100 Z1846 100),Z6224,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7204,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4837 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5015,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1079,(R (R Z5651 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2183,(R Z6496 u28 28),Z2183,Z2183⟩,⟨(R u126 Z3306 126),Z7701,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z491,(R (R Z5276 u63 63) u127 127),Z491,Z491⟩,⟨Z1338,Z5835,Z1338,Z1338⟩,⟨(R u126 Z2377 126),(R Z6712 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3823⟩,⟨⟨Z654,Z5401,Z654,Z654⟩,⟨Z1659,Z6040,Z1659,Z1659⟩,⟨Z2619,(R Z6992 u28 28),Z2619,Z2619⟩,Z4734⟩,⟨⟨(R u65 Z854 65),(R Z5500 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z6294,Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R (R Z7360 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4882 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4902 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),Z5559,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1960,Z6348,Z1960,Z1960⟩,⟨(R u121 Z2962 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z5049,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5745,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2241 107),(R Z6554 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3441,(R Z7765 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),(R Z5316 u91 91),(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨Z1464,(R (R Z5856 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2454,Z6784,Z2454,Z2454⟩,Z4082⟩,⟨⟨(R u71 Z739 71),(R Z5424 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1740 100),Z6114,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2668,Z7078,Z2668,Z2668⟩,(R Z4784 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4948 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),Z5584,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2044,(R Z6410 u28 28),Z2044,Z2044⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7568 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z452,(R (R Z5207 u63 63) u127 127),Z452,Z452⟩,⟨Z1217,Z5774,Z1217,Z1217⟩,⟨(R u107 Z2275 107),(R Z6622 u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3610,(R Z7845 u104 104),Z3610,Z3610⟩⟩,⟨⟨Z591,Z5346,Z591,Z591⟩,⟨Z1581,Z5956,Z1581,Z1581⟩,⟨(R Z2504 u104 104),(R Z6879 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R Z4330 u91 91)⟩,⟨⟨Z787,(R Z5459 u91 91),Z787,Z787⟩,⟨(R (R (R (R Z1787 u3 3) u36 36) u39 39) u43 43),Z6174,(R (R (R (R Z1787 u3 3) u36 36) u39 39) u43 43),(R (R (R (R Z1787 u3 3) u36 36) u39 39) u43 43)⟩,⟨(R Z2821 u117 117),(R Z7158 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4808 u91 91)⟩⟩,⟨⟨⟨Z247,Z4977,Z247,Z247⟩,⟨(R (R Z1044 u5 5) u23 23),Z5636,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u121 Z2126 121),(R Z6456 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),(R Z7641 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z479,Z5239,Z479,Z479⟩,⟨(R u121 Z1280 121),(R Z5819 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6674 u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3729⟩,⟨⟨Z635,Z5379,Z635,Z635⟩,⟨Z1639,Z6004,Z1639,Z1639⟩,⟨Z2564,(R Z6927 u104 104),Z2564,Z2564⟩,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6236,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2888,(R Z7238 u28 28),Z2888,Z2888⟩,Z4854⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5019,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5713 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2188,Z6512,Z2188,Z2188⟩,⟨Z3322,Z7729,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),Z5296,(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5839 u117 117),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2386 126),Z6720,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3868⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5405,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1689 65),Z6052,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,(R (R Z6999 u28 28) u116 116),Z2626,Z2626⟩,Z4745⟩,⟨⟨Z869,(R (R Z5504 u91 91) u117 117),Z869,Z869⟩,⟨(R (R Z1920 u69 69) u117 117),Z6304,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z2946 57),Z7419,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4926,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,(R (R Z5565 u63 63) u127 127),Z909,Z909⟩,⟨(R Z1972 u104 104),Z6360,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7488 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,(R Z6566 u28 28),Z2258,Z2258⟩,⟨Z3447,Z7776,Z3447,Z3447⟩⟩,⟨⟨Z575,(R Z5321 u91 91),Z575,Z575⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5860,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2472,Z6794,Z2472,Z2472⟩,Z4214⟩,⟨⟨(R u71 Z746 71),(R Z5428 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1749 100),Z6128,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7097 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4793⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4952 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),Z5606,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2089 57),Z6424,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3104,(R Z7590 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z459,(R Z5215 u91 91),Z459,Z459⟩,⟨(R u84 Z1226 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u100 Z2279 100),(R Z6636 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3637,(R Z7851 u116 116),Z3637,Z3637⟩⟩,⟨⟨Z595,(R (R Z5351 u63 63) u127 127),Z595,Z595⟩,⟨(R Z1603 u127 127),Z5968,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2509 57),Z6890,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4362 u91 91)⟩,⟨⟨Z794,(R (R (R Z5463 u63 63) u91 91) u127 127),Z794,Z794⟩,⟨(R u100 Z1792 100),Z6192,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R (R Z2850 u23 23) u39 39) u63 63),Z7189,(R (R (R Z2850 u23 23) u39 39) u63 63),(R (R (R Z2850 u23 23) u39 39) u63 63)⟩,(R (R (R Z4812 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z4990 u63 63) u127 127),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1060,Z5641,Z1060,Z1060⟩,⟨Z2145,Z6472,Z2145,Z2145⟩,⟨(R u126 Z3205 126),(R Z7651 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z483,(R Z5264 u117 117),Z483,Z483⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5825,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2330,(R (R Z6684 u104 104) u116 116),Z2330,Z2330⟩,Z3757⟩,⟨⟨Z644,Z5391,Z644,Z644⟩,⟨Z1649,Z6020,Z1649,Z1649⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6957 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R Z833 u145 145),(R Z5491 u91 91),(R Z833 u145 145),(R Z833 u145 145)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6252,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7255 u28 28) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4861⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u72 72),Z5037,(R (R u71 (R Z333 u69 69) 71) u72 72),(R (R u71 (R Z333 u69 69) 71) u72 72)⟩,⟨Z1105,Z5730,Z1105,Z1105⟩,⟨(R u107 Z2222 107),Z6524,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3351,(R (R Z7739 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z532 107),Z5301,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1432,(R Z5843 u117 117),Z1432,Z1432⟩,⟨(R u126 Z2393 126),Z6739,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z3990 u91 91)⟩,⟨⟨Z680,Z5409,Z680,Z680⟩,⟨(R u65 Z1698 65),Z6060,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,(R Z7027 u104 104),Z2652,Z2652⟩,Z4749⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5508 u63 63) u91 91) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,Z6314,Z1924,Z1924⟩,⟨(R u121 Z2950 121),(R Z7445 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4890 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4933 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5575,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R Z1976 u104 104),Z6380,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3020 57),(R Z7510 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5193 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z5763,Z1182,Z1182⟩,⟨(R (R Z2266 u36 36) u43 43),Z6580,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3500,(R Z7788 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z581,(R Z5325 u91 91),Z581,Z581⟩,⟨(R Z1495 u94 94),(R Z5864 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6818,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4254 u91 91)⟩,⟨⟨Z754,(R Z5436 u91 91),Z754,Z754⟩,⟨(R u100 Z1753 100),Z6138,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7131 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4797⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4959 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5613 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2105 u43 43),Z6436,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3120,(R Z7594 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z467,(R Z5219 u91 91),Z467,Z467⟩,⟨(R u57 Z1242 57),(R (R Z5782 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2284,(R Z6648 u116 116),Z2284,Z2284⟩,Z3645⟩,⟨⟨Z599,(R Z5369 u117 117),Z599,Z599⟩,⟨Z1614,Z5980,Z1614,Z1614⟩,⟨(R u57 Z2524 57),Z6895,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4550 u63 63) u127 127)⟩,⟨⟨Z803,(R Z5468 u91 91),Z803,Z803⟩,⟨(R u100 Z1797 100),Z6202,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7198,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4832⟩⟩,⟨⟨⟨Z293,(R Z5008 u117 117),Z293,Z293⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5646 u63 63) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6486 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3302 126),Z7659,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z487,Z5272,Z487,Z487⟩,⟨Z1322,(R (R Z5831 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2342,(R Z6694 u116 116),Z2342,Z2342⟩,Z3800⟩,⟨⟨(R Z650 u69 69),Z5397,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1654 u94 94),Z6028,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2610 u116 116),Z6978,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4714 u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z5496 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z6276 u104 104),Z1879,Z1879⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7297 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,Z4865⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R (R Z5041 u63 63) u127 127),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1121,Z5736,Z1121,Z1121⟩,⟨(R u107 Z2232 107),Z6532,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3412,(R Z7745 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z548,(R (R Z5306 u63 63) u127 127),Z548,Z548⟩,⟨(R u84 Z1437 84),(R Z5848 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u107 Z2428 107),(R Z6754 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4026⟩,⟨⟨Z693,(R (R (R Z5414 u63 63) u117 117) u127 127),Z693,Z693⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨Z2659,Z7044,Z2659,Z2659⟩,Z4771⟩,⟨⟨(R u84 Z894 84),Z5534,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1937,Z6328,Z1937,Z1937⟩,⟨(R u121 Z2954 121),(R Z7456 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4894 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4899 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),Z5548,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1956,Z6340,Z1956,Z1956⟩,⟨(R u121 Z2959 121),Z7464,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R (R Z5046 u63 63) u127 127),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R Z1128 u94 94),Z5741,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2238 107),(R Z6548 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3427,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z557,(R (R Z5311 u63 63) u127 127),Z557,Z557⟩,⟨Z1447,(R Z5853 u117 117),Z1447,Z1447⟩,⟨(R u107 Z2438 107),Z6779,(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R Z704 u94 94),(R Z5420 u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1736 u36 36),Z6108,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2664 u116 116),(R Z7072 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4781⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4939,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u91 91),(R Z5581 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2022 71),Z6404,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7535,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z443,Z5202,Z443,Z443⟩,⟨Z1212,(R Z5770 u117 117),Z1212,Z1212⟩,⟨(R u107 Z2272 107),Z6608,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3519,(R Z7809 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z586,Z5338,Z586,Z586⟩,⟨Z1553,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1553,Z1553⟩,⟨(R Z2501 u104 104),(R Z6847 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z4306⟩,⟨⟨Z777,(R Z5454 u91 91),Z777,Z777⟩,⟨Z1758,(R Z6164 u116 116),Z1758,Z1758⟩,⟨(R u126 Z2815 126),Z7141,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4805 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R Z4964 u91 91),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5631 u63 63) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6448,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3195 126),(R Z7603 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z476,(R Z5231 u117 117),Z476,Z476⟩,⟨(R u121 Z1270 121),(R (R Z5787 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,(R Z6666 u116 116),Z2310,Z2310⟩,Z3706⟩,⟨⟨Z629,Z5376,Z629,Z629⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5992 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2548 121),Z6906,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R Z810 u72 72),(R Z5483 u91 91),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u100 Z1848 100),(R Z6226 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2878,Z7211,Z2878,Z2878⟩,Z4849⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5016,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1082,(R (R Z5652 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2185,Z6500,Z2185,Z2185⟩,⟨(R Z3315 u127 127),(R Z7723 u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z492,Z5290,Z492,Z492⟩,⟨(R Z1339 u94 94),(R (R Z5836 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2380 126),Z6713,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3824⟩,⟨⟨Z657,(R (R Z5402 u63 63) u127 127),Z657,Z657⟩,⟨(R u1 Z1663 1),Z6044,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,(R Z6993 u28 28),Z2620,Z2620⟩,(R Z4736 u91 91)⟩,⟨⟨(R u65 Z856 65),(R Z5501 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z6296,Z1902,Z1902⟩,⟨(R u57 Z2940 57),(R Z7401 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4903 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R Z5562 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1968,Z6354,Z1968,Z1968⟩,⟨(R u121 Z2963 121),(R Z7484 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5050 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R (R Z5746 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R Z6556 u28 28),Z2242,Z2242⟩,⟨Z3443,(R (R Z7768 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5317 u91 91),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5857 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2459,Z6789,Z2459,Z2459⟩,Z4114⟩,⟨⟨(R u71 Z740 71),(R Z5425 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1741 100),Z6116,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2671,Z7079,Z2671,Z2671⟩,Z4788⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4949,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1001 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u8 Z2046 8),(R Z6412 u28 28),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7578 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z453,(R Z5211 u91 91),Z453,Z453⟩,⟨(R u84 Z1219 84),(R Z5775 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6626,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3613,(R (R Z7846 u104 104) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z592,Z5347,Z592,Z592⟩,⟨Z1582,Z5958,Z1582,Z1582⟩,⟨(R Z2505 u104 104),Z6880,(R Z2505 u104 104),(R Z2505 u104 104)⟩,(R Z4346 u91 91)⟩,⟨⟨Z788,(R (R Z5460 u91 91) u117 117),Z788,Z788⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),Z6176,(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨Z2825,(R Z7164 u104 104),Z2825,Z2825⟩,(R (R Z4809 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u8 Z259 8),(R (R Z4978 u63 63) u127 127),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5637 u63 63) u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u121 Z2128 121),Z6460,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R Z7643 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z480,(R Z5243 u117 117),Z480,Z480⟩,⟨Z1288,(R (R Z5822 u63 63) u127 127),Z1288,Z1288⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6678 u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3732⟩,⟨⟨Z637,Z5380,Z637,Z637⟩,⟨Z1640,Z6008,Z1640,Z1640⟩,⟨Z2576,(R Z6936 u28 28),Z2576,Z2576⟩,Z4674⟩,⟨⟨(R u1 Z823 1),(R Z5488 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6240,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2897,(R Z7248 u28 28),Z2897,Z2897⟩,(R Z4855 u117 117)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5020 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5714,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2217 107),(R Z6514 u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3323,(R Z7735 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z5297 u63 63) u127 127),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5840,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2388 126),Z6731,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3974⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5406,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1692 65),Z6054,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,(R Z7000 u28 28),Z2630,Z2630⟩,Z4746⟩,⟨⟨Z873,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z873,Z873⟩,⟨(R (R Z1921 u69 69) u117 117),Z6308,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z2947 57),Z7435,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4927,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,Z5567,Z910,Z910⟩,⟨(R Z1973 u104 104),(R Z6362 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5054,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5750,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,(R Z6568 u28 28),Z2261,Z2261⟩,⟨Z3488,(R Z7780 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z576,(R Z5322 u91 91),Z576,Z576⟩,⟨Z1484,(R (R Z5861 u63 63) u127 127),Z1484,Z1484⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6795,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4226⟩,⟨⟨(R u71 Z748 71),(R Z5429 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1750 100),(R Z6130 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2735,(R Z7118 u28 28),Z2735,Z2735⟩,Z4794⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4953 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2091 57),Z6428,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3116,(R Z7591 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z460,(R Z5216 u91 91),Z460,Z460⟩,⟨(R Z1232 u72 72),(R Z5779 u117 117),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2281,Z6638,Z2281,Z2281⟩,Z3641⟩,⟨⟨Z596,Z5366,Z596,Z596⟩,⟨(R (R Z1604 u91 91) u127 127),Z5972,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6891 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4414⟩,⟨⟨Z796,(R Z5465 u91 91),Z796,Z796⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z6194 u28 28),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2857,(R Z7192 u28 28),Z2857,Z2857⟩,Z4823⟩⟩,⟨⟨⟨Z290,Z5005,Z290,Z290⟩,⟨(R Z1070 u69 69),(R (R Z5642 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2151,(R Z6476 u104 104),Z2151,Z2151⟩,⟨(R u126 Z3207 126),Z7652,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z484,Z5266,Z484,Z484⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5827 u63 63) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2334,(R Z6686 u104 104),Z2334,Z2334⟩,Z3793⟩,⟨⟨(R Z646 u69 69),(R Z5393 u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1650,(R Z6022 u116 116),Z1650,Z1650⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6961 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4698⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6256 u28 28),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7261,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,Z4862⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5038 u117 117),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1108,(R (R Z5731 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u107 Z2223 107),(R Z6526 u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3352,(R Z7740 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z5302 u63 63) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u84 Z1434 84),Z5844,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2394 126),Z6744,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4006⟩,⟨⟨Z683,Z5410,Z683,Z683⟩,⟨(R u65 Z1703 65),(R Z6064 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R (R Z7029 u104 104) u116 116),Z2655,Z2655⟩,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R Z887 u20 20),Z5513,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,Z6316,Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z7447 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4934,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5576 u63 63) u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2016 71),Z6386,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z7518,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),Z5197,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u8 Z1196 8),(R Z5764 u117 117),(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6584 u104 104),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3501,Z7791,Z3501,Z3501⟩⟩,⟨⟨Z582,(R (R (R Z5326 u63 63) u91 91) u127 127),Z582,Z582⟩,⟨(R Z1496 u94 94),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2487,(R Z6839 u28 28),Z2487,Z2487⟩,Z4274⟩,⟨⟨Z758,(R Z5437 u91 91),Z758,Z758⟩,⟨(R u100 Z1754 100),Z6142,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7132 u28 28) u104 104),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4960 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5614,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6440,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3121 u116 116),(R (R Z7595 u28 28) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z469,(R Z5220 u91 91),Z469,Z469⟩,⟨(R u57 Z1248 57),(R Z5783 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2285 100),Z6650,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3647⟩,⟨⟨Z609,Z5371,Z609,Z609⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5984,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u121 Z2535 121),(R Z6896 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4562⟩,⟨⟨(R Z805 u72 72),(R (R Z5469 u91 91) u117 117),(R Z805 u72 72),(R Z805 u72 72)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6208,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R Z2874 u117 117),(R Z7200 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5010,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5647 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6488 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3303 126),(R (R Z7680 u104 104) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z488,(R Z5273 u117 117),Z488,Z488⟩,⟨Z1328,(R Z5832 u117 117),Z1328,Z1328⟩,⟨Z2344,(R Z6704 u116 116),Z2344,Z2344⟩,Z3820⟩,⟨⟨(R Z651 u69 69),Z5398,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1655 u94 94),Z6030,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2611,(R Z6980 u116 116),Z2611,Z2611⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5497 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z6284,Z1888,Z1888⟩,⟨(R Z2928 u104 104),Z7298,(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z4866⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z5042,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R Z1123 u94 94),(R (R Z5737 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2233 107),(R Z6534 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3413,(R Z7753 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z550,(R Z5307 u117 117),Z550,Z550⟩,⟨(R u84 Z1438 84),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2429,Z6755,Z2429,Z2429⟩,Z4030⟩,⟨⟨(R Z699 u94 94),Z5415,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1729,(R Z6084 u104 104),Z1729,Z1729⟩,⟨(R Z2660 u116 116),Z7049,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4774⟩,⟨⟨Z895,Z5540,Z895,Z895⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6330 u104 104),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2955 121),Z7457,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4895⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33640 ok33640)
