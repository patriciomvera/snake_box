import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s32764 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117002666804314123) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 1008916274136809530) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 1130507970141470742) (lf 125907571875973) (lf 125907571875973)) (node (lf 58830516477995) (lf 828750302701420570) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 221195) (lf 8043591147639215128600) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 8855464081656258527296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849541) (lf 1130511270018580522) (lf 121509793849541) (lf 121509793849541)) (node (lf 17249018041) (lf 891817192172601406) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161207443) (lf 8412526031313100505116) (lf 14161207443) (lf 14161207443)) (node (lf 16174817455) (lf 1117004866230616140) (lf 16174817455) (lf 16174817455)) (node (lf 14295802005) (lf 7231844327605877866504) (lf 14295802005) (lf 14295802005)) (lf 3195163)) (node (node (lf 12416458905) (lf 9150611975841031946284) (lf 12416458905) (lf 12416458905)) (node (lf 32438948806682) (lf 1117024657037197418) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101321423) (lf 8781370831999322030092) (lf 15101321423) (lf 15101321423)) (lf 1035911486239457304))) (node (node (node (lf 1335431) (lf 1026940568519524363) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 1008926169741606970) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512067) (lf 1130514567479771162) (lf 13490512067) (lf 13490512067)) (node (lf 62129856897071) (lf 828752502127362080) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 918828892453732493) (lf 7379562404179991855128) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515657) (lf 8486421118188385828936) (lf 1515657) (lf 1515657)) (node (lf 778319) (lf 1130511271360757822) (lf 778319) (lf 778319)) (node (lf 69826438225983) (lf 891820485338775620) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525670547) (lf 8412670146501176623132) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 1117009263874359380) (lf 3959840787) (lf 3959840787)) (node (lf 1843401) (lf 891813890416492552) (lf 1843401) (lf 1843401)) (lf 3162411)) (node (node (lf 86871888846994) (lf 8412580087702768582708) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953575609) (lf 1130511267736879112) (lf 12953575609) (lf 12953575609)) (node (lf 7181475939) (lf 909804097522712588) (lf 7181475939) (lf 7181475939)) (lf 954857684640038923))) (node (node (node (lf 4630814725) (lf 1080989262411497483) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 126450951569466) (lf 11208532131) (lf 11208532131)) (node (lf 4899512329) (lf 134700912672800) (lf 4899512329) (lf 4899512329)) (node (lf 16175194349) (lf 7305793446681575456800) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302663) (lf 9150503878454858579992) (lf 1302663) (lf 1302663)) (node (lf 11678343330) (lf 8486511190180933402696) (lf 11678343330) (lf 11678343330)) (node (lf 6510207049) (lf 138001997692998) (lf 6510207049) (lf 6510207049)) (lf 3252619)) (node (node (lf 7822230220957885309060) (lf 1026906485403975708) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098977826827436180) (lf 119855224012890) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909840411) (lf 6051198665889813790732) (lf 52232909840411) (lf 52232909840411)) (lf 3162443)) (node (node (lf 86322065875085) (lf 9150539922645040398388) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644392003) (lf 1130496974353940492) (lf 6644392003) (lf 6644392003)) (node (lf 1099008066820260004) (lf 999900282278887444) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116991672695062580))) (node (node (node (lf 581639) (lf 8264843990133075312664) (lf 581639) (lf 581639)) (node (lf 12148056227) (lf 9150503900445091135552) (lf 12148056227) (lf 12148056227)) (node (lf 113813212455107) (lf 1130496976098770982) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 891813892429758502) (lf 1859795) (lf 1859795))) (node (node (lf 1187981) (lf 8486529178191163850776) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 1080973870188331080) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 630578721601978376) (lf 14698586323) (lf 14698586323)) (lf 3326221)) (node (node (lf 18143619768329) (lf 8412616112101741101100) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622837) (lf 1080987064327864416) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 8781325796003048243212) (lf 14832853197) (lf 14832853197)) (lf 3309935)) (node (node (lf 4228112411) (lf 8855473082258443518004) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 138001058529300) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387704486) (lf 720658410730946582) (lf 130857387704486) (lf 130857387704486)) (lf 954868679756480523)))) (node (node (node (node (lf 155659) (lf 1080976069815566412) (lf 155659) (lf 155659)) (node (lf 53328528744465) (lf 1080973869248479290) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377182341) (lf 1130525562327777302) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830449360938) (lf 828753601236353050) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 42334217805837) (lf 810731502924365848) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368227) (lf 8855473088855513284672) (lf 1368227) (lf 1368227)) (node (lf 130305886871693) (lf 138000118644778) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056429) (lf 909834889216999492) (lf 2056429) (lf 2056429))) (node (node (lf 29139004465171) (lf 810733703289798684) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953428113) (lf 8412724220483030745172) (lf 12953428113) (lf 12953428113)) (node (lf 1728663) (lf 828752500516749320) (lf 1728663) (lf 1728663)) (lf 3211553)) (node (node (lf 32437539397651) (lf 1080958476085968940) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823350956079) (lf 1130480481410842632) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008928926708908190) (lf 7453232280287582666764) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 83571944439832))) (node (node (node (lf 1597603) (lf 119855828156506) (lf 1597603) (lf 1597603)) (node (lf 8264866511433774596240) (lf 1117012562409111610) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15503794375) (lf 1103472079396962336) (lf 15503794375) (lf 15503794375)) (node (lf 110621361578709332299202606) (lf 7453250305681208459296) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647185) (lf 864774699795087384) (lf 647185) (lf 647185)) (node (lf 58827026571307) (lf 8043735289215570313288) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 1130525565012131902) (lf 7449731147) (lf 7449731147)) (lf 69826371108926)) (node (node (lf 99516071190661) (lf 954848891365916700) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466531) (lf 8855446081551400173658) (lf 1466531) (lf 1466531)) (node (lf 1646745) (lf 1071957875511640072) (lf 1646745) (lf 1646745)) (lf 3277119)) (node (node (lf 119857371898002) (lf 7527172400960118521908) (lf 119857371898002) (lf 119857371898002)) (node (lf 141300197744801) (lf 1130525561388253192) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 6051225691885624573972) (lf 15369789603) (lf 15369789603)) (lf 1080958476085461003))) (node (node (node (lf 13221568645) (lf 1080990361923141643) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 131948912394298) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 1130494776941264932) (lf 110514274869385) (lf 110514274869385)) (node (lf 974899) (lf 828753601907441700) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 9150539907251877609496) (lf 1695903) (lf 1695903)) (node (lf 3020242956) (lf 1026930673317609544) (lf 3020242956) (lf 3020242956)) (node (lf 7584096333) (lf 138002266128458) (lf 7584096333) (lf 7584096333)) (lf 3326211)) (node (node (lf 1252013892092182534) (lf 1080949679992946716) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819308695) (lf 8486529217773582450784) (lf 12819308695) (lf 12819308695)) (node (lf 51683154018330) (lf 7010429357724455305228) (lf 51683154018330) (lf 51683154018330)) (lf 3211601)) (node (node (lf 121506572181645) (lf 981883683269722164) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 1130512367516958732) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 909808495569223700) (lf 1892455) (lf 1892455)) (lf 105557411708939))) (node (node (node (lf 1630343) (lf 9150287705672744402968) (lf 1630343) (lf 1630343)) (node (lf 12148121765) (lf 954868682575216704) (lf 12148121765) (lf 12148121765)) (node (lf 981897982156300482) (lf 1130511269750145062) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2040053) (lf 1071957877524906022) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1026904286380720152) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 8265123241897275113548) (lf 1564847) (lf 1564847)) (node (lf 1728707) (lf 7453151213295266594824) (lf 1728707) (lf 1728707)) (lf 3260687)) (node (node (lf 84122774184073) (lf 8265060173910305767468) (lf 84122774184073) (lf 84122774184073)) (node (lf 2039993) (lf 9150621013826612281444) (lf 2039993) (lf 2039993)) (node (lf 15101304989) (lf 6272586616372495335436) (lf 15101304989) (lf 15101304989)) (lf 3219847)) (node (node (lf 6375858207) (lf 1116991671688314932) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 1130514567077117972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 828755799991205910) (lf 62129454243941) (lf 62129454243941)) (lf 105560230330379)))) (node (node (node (node (lf 548883) (lf 1008922871206674443) (lf 548883) (lf 548883)) (node (lf 87046201075363972919820304) (lf 1035940071326974010) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670170696942895236) (lf 1130491477735243802) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676941) (lf 7453250302382673575962) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017453136196747268) (lf 900803493190123544) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1368229) (lf 1116998268758081600) (lf 1368229) (lf 1368229)) (node (lf 990904631520952460) (lf 138001998348358) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105565) (lf 108864000032838) (lf 2105565) (lf 2105565))) (node (node (lf 46732801155093) (lf 8486367050803601473564) (lf 46732801155093) (lf 46732801155093)) (node (lf 1974465) (lf 8486529211176512684116) (lf 1974465) (lf 1974465)) (node (lf 14967005383) (lf 828753600028393480) (lf 14967005383) (lf 14967005383)) (lf 3178789)) (node (node (lf 50031738707987) (lf 1116987274044571692) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732696719070832476190) (lf 1103472077786349576) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101321437) (lf 7453250294686092181516) (lf 15101321437) (lf 15101321437)) (lf 85765799510027))) (node (node (node (lf 1409359877) (lf 1035951068658057312) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671490523280) (lf 123152416636986) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1646665) (lf 1130496975696117792) (lf 1646665) (lf 1646665)) (node (lf 131957436235950) (lf 891813892027105312) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 385055) (lf 8412616101106624823320) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 9150539933640156676168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 1103490773510832196) (lf 13893198023) (lf 13893198023)) (lf 17248952545)) (node (node (lf 117108525670533) (lf 9150566931048665137180) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557179412) (lf 8855464095949909688410) (lf 3557179412) (lf 3557179412)) (node (lf 16711852233) (lf 7453376393276635529224) (lf 16711852233) (lf 16711852233)) (lf 3227973)) (node (node (lf 15944730714125) (lf 8855337974269622157364) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559265) (lf 1130534357481406472) (lf 17248559265) (lf 17248559265)) (node (lf 1876069) (lf 7231844334202947633172) (lf 1876069) (lf 1876069)) (lf 864790088797028363))) (node (node (node (lf 11074183301) (lf 126452293746699) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 131949851967546) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1130507971080994852) (lf 1663051) (lf 1663051)) (node (lf 64877763379250) (lf 101166076461092) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1140957193) (lf 8855419023669752184856) (lf 1140957193) (lf 1140957193)) (node (lf 11611185293) (lf 1035937872572366920) (lf 11611185293) (lf 11611185293)) (node (lf 12396716463577138528272) (lf 1130534363252768862) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 3227913)) (node (node (lf 10268893331) (lf 1116978477951549468) (lf 10268893331) (lf 10268893331)) (node (lf 104465954128038) (lf 1026943868799320160) (lf 104465954128038) (lf 104465954128038)) (node (lf 120410684874907) (lf 8191020978444014092300) (lf 120410684874907) (lf 120410684874907)) (lf 3162463)) (node (node (lf 990878240020267148) (lf 8855446060660679245876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 1130534357749841932) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 7010456384819777716246) (lf 61029808365639) (lf 61029808365639)) (lf 125351036928011))) (node (node (node (lf 9740205138888510980100) (lf 8043555118842196099096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 9150566950839874437184) (lf 15369412773) (lf 15369412773)) (node (lf 119860459299010) (lf 1130514568285077542) (lf 119860459299010) (lf 119860459299010)) (node (lf 8523817079) (lf 999900283755282474) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422773267) (lf 1080947480969691160) (lf 3422773267) (lf 3422773267)) (node (lf 16040452267) (lf 9150593979034708475980) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 675614717875765256) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 10268893321) (lf 8412670155297269645356) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 9150666049822886068324) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 8781343810401557757964) (lf 1826911) (lf 1826911)) (lf 83566776221707)) (node (node (lf 14966595743) (lf 1116991672091082804) (lf 14966595743) (lf 14966595743)) (node (lf 125907571876035) (lf 1130491477466808342) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454243913) (lf 101165136936982) (lf 62129454243913) (lf 62129454243913)) (lf 105561572507659)))) (node (node (node (node (lf 1204357) (lf 1080980466318344203) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 112158642372666) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027628456416746422278) (lf 138001058578458) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1957999) (lf 7453340374375221149722) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 83569997725720) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368201) (lf 1116998269160849472) (lf 1368201) (lf 1368201)) (node (lf 1062970472097415308) (lf 16443179112) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153058959936815324) (lf 122058139566174) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 86321931657363) (lf 9150485866255372320796) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 1026937271729553492) (lf 1466419) (lf 1466419)) (node (lf 1843413) (lf 7305676339897124077576) (lf 1843413) (lf 1843413)) (lf 3227943)) (node (node (lf 85232590957989897410068490) (lf 98963160514612) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1130496974085505032) (lf 1581121) (lf 1581121)) (node (lf 17248821409) (lf 909828289194442764) (lf 17248821409) (lf 17248821409)) (lf 981870486713761803))) (node (node (node (lf 2483134469) (lf 1117015861950873696) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 1035953265466703930) (lf 2886000675) (lf 2886000675)) (node (lf 7047028807) (lf 1130511269347491872) (lf 7047028807) (lf 7047028807)) (node (lf 131407076245678) (lf 7305766425083811184672) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187975) (lf 9150485864056349065240) (lf 1187975) (lf 1187975)) (node (lf 95669055742114) (lf 8855419050058031251528) (lf 95669055742114) (lf 95669055742114)) (node (lf 16040714439) (lf 1130514570432561222) (lf 16040714439) (lf 16040714439)) (lf 3162371)) (node (node (lf 7822122132367603810436) (lf 9150593952646429409308) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 9150621008329054142554) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711753881) (lf 999873891047030792) (lf 16711753881) (lf 16711753881)) (lf 3227975)) (node (node (lf 15944663597068) (lf 9150503893848021368884) (lf 15944663597068) (lf 15944663597068)) (node (lf 5033730115) (lf 1130488178260787212) (lf 5033730115) (lf 5033730115)) (node (lf 57181383442468) (lf 7453250299084138692628) (lf 57181383442468) (lf 57181383442468)) (lf 1008905281637974068))) (node (node (node (lf 1105927) (lf 131950456062064) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 8486403099391829803072) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1130525563267301412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 891802893152731172) (lf 2007219) (lf 2007219))) (node (node (lf 139273) (lf 8486511163792654336024) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 1080973869248757832) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 5903588682303826657288) (lf 6107603027) (lf 6107603027)) (lf 3178765)) (node (node (lf 1302679) (lf 1116987273641410604) (lf 1302679) (lf 1302679)) (node (lf 104465551376534) (lf 1035951068054077536) (lf 104465551376534) (lf 104465551376534)) (node (lf 9224362949183415074970) (lf 828744804203675660) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3318163)) (node (node (lf 2214846487) (lf 8855464075059188760628) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 1130493676355878932) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526599) (lf 7010483406417541988374) (lf 131407143526599) (lf 131407143526599)) (lf 136348502523962))) (node (node (node (lf 13490069641) (lf 7084360455804573614104) (lf 13490069641) (lf 13490069641)) (node (lf 125906229436549) (lf 8855446067257749012544) (lf 125906229436549) (lf 125906229436549)) (node (lf 5167996941) (lf 1103512761730449446) (lf 5167996941) (lf 5167996941)) (node (lf 8121139304) (lf 8191264189316566958122) (lf 8121139304) (lf 8121139304))) (node (node (lf 12013707411) (lf 9150359765465805717532) (lf 12013707411) (lf 12013707411)) (node (lf 1433773) (lf 9150621000632472748108) (lf 1433773) (lf 1433773)) (node (lf 5704810516) (lf 693629116385280008) (lf 5704810516) (lf 5704810516)) (lf 3277079)) (node (node (lf 10805780629) (lf 9150566939844758159404) (lf 10805780629) (lf 10805780629)) (node (lf 32439015923739) (lf 126452293779558) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 7010483400919983849484) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 918817895927611416)) (node (node (lf 12819095703) (lf 1116998268757737530) (lf 12819095703) (lf 12819095703)) (node (lf 117111747322053) (lf 1130494776001740822) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 8191246163922941165590) (lf 66527500738633) (lf 66527500738633)) (lf 1035937874518523976))))) (node (node (node (node (node (lf 155653) (lf 109960223506504) (lf 155653) (lf 155653)) (node (lf 35736342732825) (lf 1026930672914726970) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 1130511268676403222) (lf 125908377247941) (lf 125908377247941)) (node (lf 60480320979018) (lf 7010483408616565243930) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 352267) (lf 8264952076524132401176) (lf 352267) (lf 352267)) (node (lf 1324114368157466630) (lf 9150611986836148224064) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871749) (lf 1130512369530224682) (lf 130305886871749) (lf 130305886871749)) (node (lf 140754200461496) (lf 909831590682116158) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12013756563) (lf 8486313007608072929308) (lf 12013756563) (lf 12013756563)) (node (lf 1581229) (lf 8412697198885266473044) (lf 1581229) (lf 1581229)) (node (lf 9003002017000365523092) (lf 7305631303900850290696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244315)) (node (node (lf 12416393353) (lf 1035922479409578028) (lf 12416393353) (lf 12416393353)) (node (lf 1564735) (lf 131949851967594) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 6272631652368769122316) (lf 15101321375) (lf 15101321375)) (lf 1035911484024225803))) (node (node (node (lf 1597575) (lf 1035947767908483083) (lf 1597575) (lf 1597575)) (node (lf 123708011454621) (lf 1035947767908483130) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007083520195) (lf 1130525562596212762) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826438324327) (lf 7231862355198526914592) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 918828892453707908) (lf 8486367048604578218008) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166211170440) (lf 8855355999663247949896) (lf 101166211170440) (lf 101166211170440)) (node (lf 909391) (lf 1103490773108179006) (lf 909391) (lf 909391)) (node (lf 69826908110942) (lf 909835983359918150) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 117110136283283) (lf 8486457122796149047324) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482931) (lf 9150666041026793046100) (lf 1482931) (lf 1482931)) (node (lf 2040033) (lf 909828288926007304) (lf 2040033) (lf 2040033)) (lf 3195179)) (node (node (lf 981871590655615122) (lf 864790091615698996) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691389089) (lf 1103490769484300296) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 8781559983183671934988) (lf 7181492323) (lf 7181492323)) (lf 1008900880973791243))) (node (node (node (lf 9463472261) (lf 1117018060974129252) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 1080990361923141690) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 137999447556128) (lf 57729259970569) (lf 57729259970569)) (node (lf 140753663541484) (lf 8191246169420499304480) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1433735) (lf 8412670144302153367576) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 9150593976835685220424) (lf 1417261) (lf 1417261)) (node (lf 7584096335) (lf 1103512763877933126) (lf 7584096335) (lf 7584096335)) (lf 3260675)) (node (node (lf 1237015) (lf 1035913683316555804) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 9150666044325327929434) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 50033349713947) (lf 6124985642184786214924) (lf 50033349713947) (lf 50033349713947)) (lf 3195211)) (node (node (lf 88521223348365) (lf 954862085505450036) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 138001058463756) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 101165002719252) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1116991671687872523))) (node (node (node (lf 1122439) (lf 8412417942723020161048) (lf 1122439) (lf 1122439)) (node (lf 15369281699) (lf 8265096213702441074752) (lf 15369281699) (lf 15369281699)) (node (lf 120410416455883) (lf 134702523793446) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 909828290939273254) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 1026904285038542872) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 1117002667207360584) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 5903624711100845686792) (lf 14295916739) (lf 14295916739)) (lf 3162383)) (node (node (lf 18143619751945) (lf 8486403088396713525292) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581241) (lf 1117015861346893920) (lf 1581241) (lf 1581241)) (node (lf 14832853149) (lf 5903651734897633214476) (lf 14832853149) (lf 14832853149)) (lf 3342703)) (node (node (lf 6375596059) (lf 9150620987438333214772) (lf 6375596059) (lf 6375596059)) (node (lf 46734412128261) (lf 1130507970007253012) (lf 46734412128261) (lf 46734412128261)) (node (lf 127008761233574) (lf 8781370837496880168982) (lf 127008761233574) (lf 127008761233574)) (lf 981890277923356683)))) (node (node (node (node (lf 286731) (lf 1080976068271767563) (lf 286731) (lf 286731)) (node (lf 53330676293657) (lf 1117002666804314170) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172896167502018) (lf 134700241584150) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175177957) (lf 828755800259641370) (lf 16175177957) (lf 16175177957))) (node (node (lf 80999653353768227677749252) (lf 8855247886883911794712) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503515811) (lf 9150620994035402981440) (lf 15503515811) (lf 15503515811)) (node (lf 121509793800333) (lf 1130534359763107882) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056413) (lf 107764488405060) (lf 2056413) (lf 2056413))) (node (node (lf 46732801122323) (lf 981870486714007580) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174817453) (lf 8855446078252865290324) (lf 16174817453) (lf 16174817453)) (node (lf 1827015) (lf 7453223270889304653832) (lf 1827015) (lf 1827015)) (lf 3244321)) (node (node (lf 50029725442067) (lf 1116987273641803820) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823216705583) (lf 1130485978969063432) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 828755799320117260) (lf 1843297) (lf 1843297)) (lf 83571339624459))) (node (node (node (lf 873787397950718084) (lf 119855223881739) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8265006124671624773784) (lf 119855223881786) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15503777987) (lf 1130493677161185312) (lf 15503777987) (lf 15503777987)) (node (lf 132507192058063) (lf 8191120068630932701216) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 253963) (lf 7527172385566955733016) (lf 253963) (lf 253963)) (node (lf 58826892337187) (lf 8265096218100487585864) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989319) (lf 134702925938750) (lf 6375989319) (lf 6375989319)) (lf 17249018097)) (node (node (lf 117108257235077) (lf 8265123215508996046876) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466515) (lf 9150593986731289870426) (lf 1466515) (lf 1466515)) (node (lf 2039961) (lf 7305766411889671651336) (lf 2039961) (lf 2039961)) (lf 3350935)) (node (node (lf 1286173) (lf 8043681235024925491252) (lf 1286173) (lf 1286173)) (node (lf 12953526433) (lf 134699302060040) (lf 12953526433) (lf 12953526433)) (node (lf 15504007363) (lf 6051252713483388846100) (lf 15504007363) (lf 15504007363)) (lf 1116987273641295879))) (node (node (node (lf 10000375941) (lf 1117019160485757030) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 136347495776314) (lf 12013854883) (lf 12013854883)) (node (lf 13490512009) (lf 1130496975964553252) (lf 13490512009) (lf 13490512009)) (node (lf 811091) (lf 7453250307880231714852) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 954846692342661144) (lf 1695919) (lf 1695919)) (node (lf 24741830492172) (lf 8855464086054305038408) (lf 24741830492172) (lf 24741830492172)) (node (lf 7584096329) (lf 1130534361910591562) (lf 7584096329) (lf 7584096329)) (lf 3350935)) (node (node (lf 1252017190694215686) (lf 1116978477548781596) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 12416508055) (lf 1026943867457142880) (lf 12416508055) (lf 12416508055)) (node (lf 50033282596890) (lf 7231790286609372577804) (lf 50033282596890) (lf 50033282596890)) (lf 3244369)) (node (node (lf 720662262378037388) (lf 8412724202890844700724) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 1130514566540247052) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 1071938082557460500) (lf 61029942616135) (lf 61029942616135)) (lf 109960223064122))) (node (node (node (lf 1122313) (lf 702645113209454616) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 8265123235300205346880) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300482) (lf 1103490771497566246) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007269) (lf 7305793449980110340134) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 8855473066865280729112) (lf 1543675923) (lf 1543675923)) (node (lf 1958063) (lf 8855419052257054507084) (lf 1958063) (lf 1958063)) (node (lf 1728659) (lf 666607518621007880) (lf 1728659) (lf 1728659)) (lf 3293455)) (node (node (lf 101715094462613) (lf 9150503889449974857772) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622809) (lf 1035953267077333092) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 7010456379322219577356) (lf 14832804045) (lf 14832804045)) (lf 83571943604235)) (node (node (lf 10805829787) (lf 98964503085108) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115941660810297348) (lf 1130525562193559572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755045) (lf 855785094336987158) (lf 66527500755045) (lf 66527500755045)) (lf 1080969471201902603)))) (node (node (node (node (lf 548899) (lf 1026937269984591883) (lf 548899) (lf 548899)) (node (lf 87046201075363972919787536) (lf 112157300195386) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172895966150788) (lf 1130493676758532122) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676909) (lf 8191120065332397817882) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 918817891968040984) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416508069) (lf 105561572851776) (lf 12416508069) (lf 12416508069)) (node (lf 1062962225558880396) (lf 134703731900490) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007277) (lf 1071965575314260038) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 8855301932278463594524) (lf 46732801187861) (lf 46732801187861)) (node (lf 1974417) (lf 1026937270387376212) (lf 1974417) (lf 1974417)) (node (lf 14161600663) (lf 7305658325498614562824) (lf 14161600663) (lf 14161600663)) (lf 3227941)) (node (node (lf 85231410240267290920763402) (lf 900818886352912436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575599) (lf 1130493675550572552) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 8191120057635816423436) (lf 17248821471) (lf 17248821471)) (lf 864776894657298443))) (node (node (node (lf 2483101701) (lf 1035951066443415563) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 1080987063388209210) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 134702523744288) (lf 4899528773) (lf 4899528773)) (node (lf 1080995317645164718) (lf 909828290536620064) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647199) (lf 8486403077401597247512) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 954873080621727816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1130512371275055172) (lf 14966972619) (lf 14966972619)) (lf 17248952513)) (node (node (lf 117110136348821) (lf 981870489130188828) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140413874196) (lf 9150612001129799385178) (lf 29140413874196) (lf 29140413874196)) (node (lf 14295834777) (lf 8191246156226359771144) (lf 14295834777) (lf 14295834777)) (lf 3342661)) (node (node (lf 18143888187405) (lf 9150485879449511854132) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119008) (lf 1103463281961631756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 55531981545509) (lf 7305631310497920057364) (lf 55531981545509) (lf 55531981545509)) (lf 954862086109429812))) (node (node (node (lf 13221666949) (lf 131948912394251) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 136347898544186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 1103490771363348516) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056437) (lf 1071957877390688292) (lf 2056437) (lf 2056437))) (node (node (lf 2214731789) (lf 9150566928849641881624) (lf 2214731789) (lf 2214731789)) (node (lf 15906218125) (lf 8855473093253559795784) (lf 15906218125) (lf 15906218125)) (node (lf 12396716473472877428752) (lf 134706147213416) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 3260681)) (node (node (lf 10671562903) (lf 8412526040109193527340) (lf 10671562903) (lf 10671562903)) (node (lf 104465954128022) (lf 1035951066711900256) (lf 104465954128022) (lf 104465954128022)) (node (lf 9224371956933029675210) (lf 666609717644263436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211615)) (node (node (lf 990879889489035404) (lf 9150593965840568942644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 1130485979774369812) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780423) (lf 7453178242589612261398) (lf 65428391780423) (lf 65428391780423)) (lf 7114014731))) (node (node (node (lf 9740205143287027277830) (lf 774702705905336344) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369281669) (lf 981890280339488832) (lf 15369281669) (lf 15369281669)) (node (lf 119860593516738) (lf 1130525563401519142) (lf 119860593516738) (lf 119860593516738)) (node (lf 8121147495) (lf 1071957877793341482) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 1116976278525526040) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 1008918475173527628) (lf 12819226791) (lf 12819226791)) (node (lf 5704925252) (lf 6272586614173472079880) (lf 5704925252) (lf 5704925252)) (lf 3162391)) (node (node (lf 12416393367) (lf 9150539918246993887276) (lf 12416393367) (lf 12416393367)) (node (lf 12953526425) (lf 1080989263351119972) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701915) (lf 6051252709085342334988) (lf 69825498701915) (lf 69825498701915)) (lf 864774700399067160)) (node (node (lf 10671579287) (lf 900825483422728250) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 1103472078725873686) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 1071957876451164182) (lf 66527500755017) (lf 66527500755017)) (lf 1008916274136809479)))) (node (node (node (node (lf 1335429) (lf 1117009264881107028) (lf 1335429) (lf 1335429)) (node (lf 106113677893785) (lf 981901273039798330) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217785703672605851654) (lf 1130507970409906202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929895) (lf 7305793443383040573466) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 774704907479523460) (lf 1080947480969297944) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1515685) (lf 8043699260418551283784) (lf 1515685) (lf 1515685)) (node (lf 1695823) (lf 16845832296) (lf 1695823) (lf 1695823)) (node (lf 69826975227999) (lf 130854232637544) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 99516071190675) (lf 900805695837372444) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 8855473099850629562452) (lf 3959857203) (lf 3959857203)) (node (lf 1745097) (lf 7453250292487068925960) (lf 1745097) (lf 1745097)) (lf 3260711)) (node (node (lf 87421711769747) (lf 1116991671687921716) (lf 87421711769747) (lf 87421711769747)) (node (lf 532542) (lf 134702523547656) (lf 532542) (lf 532542)) (node (lf 1153045214564941984) (lf 101164465848332) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1035913683047514123))) (node (node (node (lf 4630618117) (lf 123153758814219) (lf 4630618117) (lf 4630618117)) (node (lf 3422871587) (lf 125351439925306) (lf 3422871587) (lf 3422871587)) (node (lf 4899528713) (lf 1130512368859136032) (lf 4899528713) (lf 4899528713)) (node (lf 1974385) (lf 7453340377673756033056) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 900803496814116888) (lf 1302673) (lf 1302673)) (node (lf 95669055742114) (lf 9150566955237920948296) (lf 95669055742114) (lf 95669055742114)) (node (lf 16040845519) (lf 1103503967784779846) (lf 16040845519) (lf 16040845519)) (lf 3187075)) (node (node (lf 7822230220957885309074) (lf 1008892086894460956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1098979476296319140) (lf 1035947769519194202) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867118911640) (lf 5534689831825006821388) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3260743)) (node (node (lf 17594132365324) (lf 8412670159695316156468) (lf 17594132365324) (lf 17594132365324)) (node (lf 5570601027) (lf 1130491476795719692) (lf 5570601027) (lf 5570601027)) (node (lf 55531914428452) (lf 8191120062033862934548) (lf 55531914428452) (lf 55531914428452)) (lf 1026919677798285323))) (node (node (node (lf 73735) (lf 131949851967499) (lf 73735) (lf 73735)) (node (lf 10773348923200854310916) (lf 900825485704495168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291179273090748661770) (lf 134701181108260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 828755801064947750) (lf 2056419) (lf 2056419))) (node (node (lf 270353) (lf 8855446045267516456984) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 1117002666804592712) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 6272523563778688778248) (lf 5704933443) (lf 5704933443)) (lf 3195149)) (node (node (lf 1253401) (lf 7379562415175108132908) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 1080987063388291168) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956382669815962) (lf 7010438364923710062604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342687)) (node (node (lf 4228128799) (lf 9150611980239078457396) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 1130494775867523092) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 7231844335302459260950) (lf 127008828350631) (lf 127008828350631)) (lf 136347495383051))) (node (node (node (lf 13490135177) (lf 7379508360984463310872) (lf 13490135177) (lf 13490135177)) (node (lf 8412526040113556504708) (lf 9150593972437638709312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 1130534359494672422) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121139304) (lf 909820590197129258) (lf 8121139304) (lf 8121139304))) (node (node (lf 14161191059) (lf 7379508363183486566428) (lf 14161191059) (lf 14161191059)) (node (lf 16174669997) (lf 1035940072937799756) (lf 16174669997) (lf 16174669997)) (node (lf 14295916741) (lf 6125039683181291503624) (lf 14295916741) (lf 14295916741)) (lf 3293463)) (node (node (lf 10268876937) (lf 8412724198492798189612) (lf 10268876937) (lf 10268876937)) (node (lf 34088820293674) (lf 9150666050922397696102) (lf 34088820293674) (lf 34088820293674)) (node (lf 12913288357382577569822) (lf 7305631306099873546252) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 954846692946640920)) (node (node (lf 14966579351) (lf 918844280247222330) (lf 14966579351) (lf 14966579351)) (node (lf 125907840344261) (lf 1130496975025029142) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642313) (lf 891795196571336726) (lf 66528037642313) (lf 66528037642313)) (lf 109958276907019))))) (node (node (node (node (node (lf 286725) (lf 1026932871938015243) (lf 286725) (lf 286725)) (node (lf 53328528777241) (lf 1035937872303685690) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 1130512368188047382) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320978986) (lf 7453205266386399789082) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 614411) (lf 8412526029114077249560) (lf 614411) (lf 614411)) (node (lf 1324114368627269638) (lf 1026926276613275712) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 112713566560397) (lf 1130514568553513002) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056411) (lf 1071961177267748926) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 8855247889082935050268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417361) (lf 8855419056655101018196) (lf 1417361) (lf 1417361)) (node (lf 1827027) (lf 720650714149552136) (lf 1827027) (lf 1827027)) (lf 3277083)) (node (node (lf 6789122479188201341064) (lf 9150620983040286703660) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356244527) (lf 136347898544234) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070927) (lf 828752500785184780) (lf 14967070927) (lf 14967070927)) (lf 1080947482513244184))) (node (node (node (lf 1335443) (lf 119853881704459) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 119853881704506) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893181639) (lf 137999044902938) (lf 13893181639) (lf 13893181639)) (node (lf 61030076833839) (lf 828753601639006240) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 139275) (lf 8855301930079440338968) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 9150503904843137646664) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1130512370872401982) (lf 5302214727) (lf 5302214727)) (node (lf 69826908110910) (lf 999907975907491910) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 86321931657349) (lf 8855392004271011168284) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170915) (lf 1117009264277127252) (lf 12148170915) (lf 12148170915)) (node (lf 1843353) (lf 999900281473581064) (lf 1843353) (lf 1843353)) (lf 3244331)) (node (node (lf 119857371906203) (lf 9150449850652492824628) (lf 119857371906203) (lf 119857371906203)) (node (lf 12953575585) (lf 1130512367248523272) (lf 12953575585) (lf 12953575585)) (node (lf 15504023779) (lf 828744804740546580) (lf 15504023779) (lf 15504023779)) (lf 1026915279751708683))) (node (node (node (lf 10000343173) (lf 125352782102539) (lf 10000343173) (lf 10000343173)) (node (lf 12013838499) (lf 1117019159478976570) (lf 12013838499) (lf 12013838499)) (node (lf 7047028745) (lf 1130534359092019232) (lf 7047028745) (lf 7047028745)) (node (lf 974947) (lf 891800694129475616) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 8486457120597125791768) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 1008916276150272072) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510190665) (lf 1130534361642156102) (lf 6510190665) (lf 6510190665)) (lf 3293443)) (node (node (lf 10256524826167014998022) (lf 9150620974244193681436) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416606375) (lf 1080983765792981082) (lf 12416606375) (lf 12416606375)) (node (lf 51683154083914) (lf 6272559594774731063308) (lf 51683154083914) (lf 51683154083914)) (lf 3342667)) (node (node (lf 121506840682645) (lf 8855419039062914973748) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624713411) (lf 1130507969470382092) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1071957876316946452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 98965107228724))) (node (node (node (lf 1237127) (lf 8486204919017992585240) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 8855392024062220468288) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 138001058676774) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 999900283486847014) (lf 1728691) (lf 1728691))) (node (node (lf 1187977) (lf 8855464059666025971736) (lf 1187977) (lf 1187977)) (node (lf 1433771) (lf 8855392030659290234956) (lf 1433771) (lf 1433771)) (node (lf 14295916691) (lf 828743704423596040) (lf 14295916691) (lf 14295916691)) (lf 3211535)) (node (node (lf 17593863929864) (lf 9150485875051465343020) (lf 17593863929864) (lf 17593863929864)) (node (lf 12953526425) (lf 1035953265735155812) (lf 12953526425) (lf 12953526425)) (node (lf 15101305045) (lf 6051225687487578062860) (lf 15101305045) (lf 15101305045)) (lf 3252619)) (node (node (lf 4228112407) (lf 1035926878798266420) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 1130511268542185492) (lf 55531042021381) (lf 55531042021381)) (node (lf 130857387475110) (lf 828752501456273430) (lf 130857387475110) (lf 130857387475110)) (lf 1008911876090232843)))) (node (node (node (node (lf 548875) (lf 112158642372619) (lf 548875) (lf 548875)) (node (lf 87045020344130017658339344) (lf 109959619084346) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7822338331541218279556) (lf 137998776467478) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175177933) (lf 7231889373497756303386) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000833945388945089052676) (lf 9150395792063801491480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433767) (lf 1035933475868033088) (lf 1433767) (lf 1433767)) (node (lf 130305886822541) (lf 138001461477438) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105589) (lf 1071964475802632260) (lf 2105589) (lf 2105589))) (node (node (lf 29139004497941) (lf 1116978477548388380) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174653585) (lf 9150593983432754987092) (lf 16174653585) (lf 16174653585)) (node (lf 1826967) (lf 738665112659066888) (lf 1826967) (lf 1826967)) (lf 3277089)) (node (node (lf 50031738724379) (lf 94566456573996) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705567) (lf 1130488177992351752) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510338081) (lf 7231889365801174908940) (lf 6510338081) (lf 6510338081)) (lf 774704900767711243))) (node (node (node (lf 1089541) (lf 1026943869403299936) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624773776) (lf 1026943867054456890) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15503843527) (lf 1103473178908606496) (lf 15503843527) (lf 15503843527)) (node (lf 132507192058031) (lf 855785095008075808) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 385035) (lf 7822320290746845429784) (lf 385035) (lf 385035)) (node (lf 58827831877675) (lf 8486457146985404858440) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 138001460822078) (lf 7449731143) (lf 7449731143)) (lf 17249018081)) (node (node (lf 117110136316053) (lf 8486484144393913319452) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 1008926171754922074) (lf 1482805) (lf 1482805)) (node (lf 15101239497) (lf 7305793433487435923464) (lf 15101239497) (lf 15101239497)) (lf 3178821)) (node (node (lf 18143888236565) (lf 8265042163909842763828) (lf 18143888236565) (lf 18143888236565)) (node (lf 17248559289) (lf 137997836943368) (lf 17248559289) (lf 17248559289)) (node (lf 15504007331) (lf 6125039689778361270292) (lf 15504007331) (lf 15504007331)) (lf 94566456066059))) (node (node (node (lf 11074117765) (lf 1117019159478976523) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 8456585274) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 134702523777060) (lf 13490495625) (lf 13490495625)) (node (lf 811059) (lf 8191120070829955956772) (lf 811059) (lf 811059))) (node (node (lf 927837191354318982) (lf 8265123213309972791320) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 9150611991234194735176) (lf 11611234469) (lf 11611234469)) (node (lf 6510157841) (lf 134705073422430) (lf 6510157841) (lf 6510157841)) (lf 3178761)) (node (node (lf 1252017190627065862) (lf 85770363551772) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819259543) (lf 8855464099248444571744) (lf 12819259543) (lf 12819259543)) (node (lf 122610245066955) (lf 7305577262904345001996) (lf 122610245066955) (lf 122610245066955)) (lf 3260753)) (node (node (lf 990879889489084564) (lf 8486511179185817124916) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161600707) (lf 1130525561656688652) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 5903651740395191353366) (lf 61029942616103) (lf 61029942616103)) (lf 116553870163979))) (node (node (node (lf 9739988966106397196292) (lf 6641602569237720039448) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 981890278997311552) (lf 15369347237) (lf 15369347237)) (node (lf 113263389532354) (lf 1130512369261789222) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007253) (lf 891803992664358950) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 9150620972045170425880) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 9150566957436944203852) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 828744803935240200) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 10268893333) (lf 918828890439909420) (lf 10268893333) (lf 10268893333)) (node (lf 12953526453) (lf 1117018059967381604) (lf 12953526453) (lf 12953526453)) (node (lf 14832803997) (lf 7305604284502109274124) (lf 14832803997) (lf 14832803997)) (lf 702645113813434392)) (node (node (lf 10805829783) (lf 9150666023434607001652) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115943860034904068) (lf 1130534358286712852) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273498697) (lf 882806692101259286) (lf 57731273498697) (lf 57731273498697)) (lf 1116998269764829248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035944469373550603) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 1080976068271767610) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167501956) (lf 1130494776270176282) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906480301) (lf 8781415875692177211418) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293049477) (lf 981868287690752024) (lf 95118293049477) (lf 95118293049477)) (node (lf 11208532105) (lf 9150666030031676768320) (lf 11208532105) (lf 11208532105)) (node (lf 1062970472097464460) (lf 138002266783818) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007261) (lf 111063023288394) (lf 2007261) (lf 2007261))) (node (node (lf 83417800140907063963435012) (lf 9150449837458353291292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174817425) (lf 8855464092651374805076) (lf 16174817425) (lf 16174817425)) (node (lf 14966907031) (lf 747672311913824264) (lf 14966907031) (lf 14966907031)) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 981883680853540916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575583) (lf 1103473177297993736) (lf 12953575583) (lf 12953575583)) (node (lf 15101321377) (lf 765688909446594572) (lf 15101321377) (lf 15101321377)) (lf 900805696441352220))) (node (node (node (lf 4630585349) (lf 123152416636939) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 1117015860944044090) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 138001058627616) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957436039342) (lf 101165808025632) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 647215) (lf 900803495471939608) (lf 647215) (lf 647215)) (node (lf 90068884532267570048622602) (lf 8265123239698251857992) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 1130525565414785092) (lf 16040714443) (lf 16040714443)) (lf 17248821441)) (node (node (lf 117110136283269) (lf 8486511165991677591580) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557064724) (lf 1035947768177016922) (lf 3557064724) (lf 3557064724)) (node (lf 15101141145) (lf 891787499989942280) (lf 15101141145) (lf 15101141145)) (lf 3162439)) (node (node (lf 17594132414484) (lf 900818889976905780) (lf 17594132414484) (lf 17594132414484)) (node (lf 1597507) (lf 1130484879725854732) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 720657311219318804) (lf 57731139018789) (lf 57731139018789)) (lf 954862082686615563))) (node (node (node (lf 13221798021) (lf 8456585227) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 7822320312737077985344) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1130512369127571492) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 7305793448880598712356) (lf 2007267) (lf 2007267))) (node (node (lf 139277) (lf 981868290106933272) (lf 139277) (lf 139277)) (node (lf 1062944631225090188) (lf 9150620998433449492552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716473472877395984) (lf 138004682096744) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 3293449)) (node (node (lf 1253527) (lf 9150395803058917769260) (lf 1253527) (lf 1253527)) (node (lf 101167016493206) (lf 8855473106447699329120) (lf 101167016493206) (lf 101167016493206)) (node (lf 9224371956933029675162) (lf 8781316788803793485836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244383)) (node (node (lf 1302559) (lf 1008905281033994292) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1130488178797658132) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 6125039690877872898070) (lf 61029808136231) (lf 61029808136231)) (lf 131948912001035))) (node (node (node (lf 10268778629) (lf 9150359763266782461976) (lf 10268778629) (lf 10268778629)) (node (lf 125906229502117) (lf 8412724209487914467392) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 134701315325990) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 7453367404769078444074) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 9150666008041444212760) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 8486529206778466173004) (lf 16040452263) (lf 16040452263)) (node (lf 5704925204) (lf 828747002958528520) (lf 5704925204) (lf 5704925204)) (lf 3211543)) (node (node (lf 88520954912905) (lf 8265123224305089069100) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711688377) (lf 1117018060370149476) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 6272613637970259607564) (lf 69825498701855) (lf 69825498701855)) (lf 864774695634010123)) (node (node (lf 12819095707) (lf 981890277923356730) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 1130493676490096662) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 7453340372176197894166) (lf 66528037642341) (lf 66528037642341)) (lf 1008916276754251848)))) (node (node (node (node (lf 1597573) (lf 116556688949259) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 1008922871206674490) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736546106405347334) (lf 1130511268944838682) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826572574827) (lf 891797395594592282) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918820095555379332) (lf 1116976278525132824) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1351817) (lf 8265060189303468556360) (lf 1351817) (lf 1351817)) (node (lf 647243) (lf 134706147819630) (lf 647243) (lf 647243)) (node (lf 69826975227967) (lf 7305793463174249873470) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 117108257235091) (lf 8486421093999130017820) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187619) (lf 9150621005030519259220) (lf 3557187619) (lf 3557187619)) (node (lf 2040021) (lf 855785093397463048) (lf 2040021) (lf 2040021)) (lf 3309863)) (node (node (lf 120407194837147) (lf 7379562419573154644020) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362584096) (lf 138001058430984) (lf 4362584096) (lf 4362584096)) (node (lf 1859683) (lf 7453340366678639755276) (lf 1859683) (lf 1859683)) (lf 85770362912779))) (node (node (node (lf 2483200005) (lf 1035953265466703883) (lf 2483200005) (lf 2483200005)) (node (lf 3422904355) (lf 1117018059967332410) (lf 3422904355) (lf 3422904355)) (node (lf 57729259986953) (lf 1130514567882424352) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211049) (lf 855771897110446112) (lf 7584211049) (lf 7584211049))) (node (node (lf 1433745) (lf 8265060162915189489688) (lf 1433745) (lf 1433745)) (node (lf 11678351531) (lf 981894678385999944) (lf 11678351531) (lf 11678351531)) (node (lf 1071978770998051014) (lf 1130525565549002822) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3195139)) (node (node (lf 7822230218758660702340) (lf 8855464061865049227292) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 1080983764853407834) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (lf 3293511)) (node (node (lf 88521223397525) (lf 8486457135990288580660) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 1130493675819008012) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 855785094202769428) (lf 125909316706469) (lf 125909316706469)) (lf 98963160465419))) (node (node (node (lf 188423) (lf 6641530511643681980440) (lf 188423) (lf 188423)) (node (lf 10773348927598900822020) (lf 9150485886046581620800) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385855918090) (lf 1103512761596231716) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 855785095410728998) (lf 2056403) (lf 2056403))) (node (node (lf 9731940489) (lf 9150593950447406153752) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 109959619362888) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 828739306377019400) (lf 6107586579) (lf 6107586579)) (lf 3244301)) (node (node (lf 18143619768341) (lf 864785693569187884) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515701) (lf 123153758896224) (lf 1515701) (lf 1515701)) (node (lf 15101305051) (lf 7305586270103599759372) (lf 15101305051) (lf 15101305051)) (lf 3342697)) (node (node (lf 6375612447) (lf 1026919679543509044) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 1130496974890811412) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 7305631311597431685142) (lf 131407143297191) (lf 131407143297191)) (lf 8456192011))) (node (node (node (lf 7379382255801213173892) (lf 7527082313574408159256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 1008911878103760960) (lf 1368103) (lf 1368103)) (node (lf 5167947789) (lf 138001058709546) (lf 5167947789) (lf 5167947789)) (node (lf 991350) (lf 1071950177185366058) (lf 991350) (lf 991350))) (node (node (lf 10403111059) (lf 8043591149838238384156) (lf 10403111059) (lf 10403111059)) (node (lf 1581231) (lf 9150666036628746534988) (lf 1581231) (lf 1581231)) (node (lf 14832804037) (lf 6272613635771236352008) (lf 14832804037) (lf 14832804037)) (lf 3326231)) (node (node (lf 12416393365) (lf 9150593961442522431532) (lf 12416393365) (lf 12416393365)) (node (lf 34088820293658) (lf 1080990362862747750) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101321435) (lf 7453205258689818394636) (lf 15101321435) (lf 15101321435)) (lf 1008889888475185176)) (node (node (lf 14966841503) (lf 954873077803057210) (lf 14966841503) (lf 14966841503)) (node (lf 125908377215173) (lf 134702523662358) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004680) (lf 6051252716781923729434) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1117002666804314119))))) (node (node (node (node (node (lf 548869) (lf 112157300195339) (lf 548869) (lf 548869)) (node (lf 53330676293661) (lf 109958276907066) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 1130514567211335702) (lf 125907840311429) (lf 125907840311429)) (node (lf 60480320782378) (lf 6272631660065350516762) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1155085) (lf 8486313005409049673752) (lf 1155085) (lf 1155085)) (node (lf 10847144907794593103878) (lf 1035933474525855808) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849485) (lf 1130525563669954602) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105595) (lf 891820490707484740) (lf 2105595) (lf 2105595))) (node (node (lf 1220629) (lf 9150395794262824747036) (lf 1220629) (lf 1220629)) (node (lf 1974445) (lf 9150566961834990714964) (lf 1974445) (lf 1974445)) (node (lf 1728711) (lf 6272631650169745866760) (lf 1728711) (lf 1728711)) (lf 3178785)) (node (node (lf 1269787) (lf 1035922480751755308) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 1117024657439916144) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070879) (lf 828753600296828940) (lf 14967070879) (lf 14967070879)) (lf 1116976279532273688))) (node (node (node (lf 1597587) (lf 1080983764853276683) (lf 1597587) (lf 1597587)) (node (lf 7084274890716363292816) (lf 1080983764853276730) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 127007486189767) (lf 1130534358689366042) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826438324303) (lf 828755800662294560) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253969) (lf 9150449835259330035736) (lf 253969) (lf 253969)) (node (lf 32438747504683) (lf 918844283602698312) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 1130514569895690302) (lf 6375989323) (lf 6375989323)) (lf 69826907979838)) (node (node (lf 99516339658901) (lf 9150539909450900865052) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 1008926170412744794) (lf 12148170899) (lf 12148170899)) (node (lf 2040009) (lf 101164197412872) (lf 2040009) (lf 2040009)) (lf 3309867)) (node (node (lf 119857237680274) (lf 864790092957876276) (lf 119857237680274) (lf 119857237680274)) (node (lf 17248559295) (lf 1130514566271811592) (lf 17248559295) (lf 17248559295)) (node (lf 15369789635) (lf 675621314945531924) (lf 15369789635) (lf 15369789635)) (lf 94565113888779))) (node (node (node (lf 11074084997) (lf 126450951569419) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 126452293746746) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 1103473179177041956) (lf 13490512069) (lf 13490512069)) (node (lf 974931) (lf 8781559994178788212768) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 8855392002071987912728) (lf 1433759) (lf 1433759)) (node (lf 3020242980) (lf 8486529204579442917448) (lf 3020242980) (lf 3020242980)) (node (lf 7583932489) (lf 1130525565817438282) (lf 7583932489) (lf 7583932489)) (lf 3318163)) (node (node (lf 10256524826167014998022) (lf 1035913684658733084) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819308711) (lf 1117012562812010586) (lf 12819308711) (lf 12819308711)) (node (lf 51683154083866) (lf 828743704692031500) (lf 51683154083866) (lf 51683154083866)) (lf 3178833)) (node (node (lf 121506840682637) (lf 9150566944242804670516) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 1130511268005314572) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 891794097059708948) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 98964502642699))) (node (node (node (lf 1368199) (lf 8855139800492854706200) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 9150539929242110165056) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416439491) (lf 1130507971215212582) (lf 120410416439491) (lf 120410416439491)) (node (lf 1126034062429536434) (lf 101166210678822) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1319057) (lf 9150611964845915668504) (lf 1319057) (lf 1319057)) (node (lf 1433767) (lf 9150539935839179931724) (lf 1433767) (lf 1433767)) (node (lf 1794259) (lf 7305577260705321746440) (lf 1794259) (lf 1794259)) (lf 3244303)) (node (node (lf 88520954929301) (lf 900814491930394668) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515673) (lf 8855473108646722584676) (lf 1515673) (lf 1515673)) (node (lf 15101305037) (lf 6125012663782550487052) (lf 15101305037) (lf 15101305037)) (lf 3187075)) (node (node (lf 6375596055) (lf 1080962874132480052) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 1130512368053829652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071983720075411622) (lf 828753600967917590) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1026926274868150283)))) (node (node (node (node (lf 286739) (lf 1008922873824018516) (lf 286739) (lf 286739)) (node (lf 87046200935750735069642768) (lf 1008918473160097850) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412634141899923931268) (lf 1130534358420930582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177901) (lf 7305676349792728727578) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017446539126980612) (lf 810731504266543128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1892519) (lf 1080969471202246720) (lf 1892519) (lf 1892519)) (node (lf 1062970472097464516) (lf 134703463465030) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2105581) (lf 999907981276201030) (lf 2105581) (lf 2105581))) (node (node (lf 46731190542357) (lf 8043645193033766928412) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581201) (lf 1008922873220038740) (lf 1581201) (lf 1581201)) (node (lf 1630359) (lf 8781388844198808289288) (lf 1630359) (lf 1630359)) (lf 3326241)) (node (node (lf 50031738740763) (lf 9150666019036560490540) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251527134608856825886) (lf 1130491476527284232) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510329888) (lf 7305676342096147333132) (lf 6510329888) (lf 6510329888)) (lf 810733703893778460))) (node (node (node (lf 872488965) (lf 1026943867054456843) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624741008) (lf 1035951066443415610) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8486430125394151096454) (lf 1130494776672829472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957436235982) (lf 882806692772347936) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647179) (lf 8265042148516679974936) (lf 647179) (lf 647179)) (node (lf 58827831894059) (lf 8855392028460266979400) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 1130534361105285182) (lf 7449862223) (lf 7449862223)) (lf 17249018049)) (node (node (lf 99516339626117) (lf 8855419025868775440412) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179428) (lf 8486529214475047567450) (lf 3557179428) (lf 3557179428)) (node (lf 16711950549) (lf 882780300735184904) (lf 16711950549) (lf 16711950549)) (lf 3195205)) (node (node (lf 18143888236557) (lf 8486403092794760036404) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 1103512759717183496) (lf 141300197695649) (lf 141300197695649)) (node (lf 1035953273856082082) (lf 828750302298767380) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 98959939239947))) (node (node (node (lf 13221601413) (lf 126452897923174) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 1117024657037197370) (lf 12013887651) (lf 12013887651)) (node (lf 110514207752328) (lf 138001058660388) (lf 110514207752328) (lf 110514207752328)) (node (lf 679987) (lf 891813892295540772) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 8412697165899917639704) (lf 1187857) (lf 1187857)) (node (lf 11611234445) (lf 1026930674659786824) (lf 11611234445) (lf 11611234445)) (node (lf 12396644405983100600336) (lf 138003608305758) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3211529)) (node (node (lf 10268893331) (lf 9150666010240467468316) (lf 10268893331) (lf 10268893331)) (node (lf 12819161239) (lf 9150612004428334268512) (lf 12819161239) (lf 12819161239)) (node (lf 122610245001371) (lf 7453151215494289850380) (lf 122610245001371) (lf 122610245001371)) (lf 3342673)) (node (node (lf 990879889489084556) (lf 1008905279691817012) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235342531) (lf 137998105378828) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 828747003898052630) (lf 57731273252903) (lf 57731273252903)) (lf 119852807700491))) (node (node (node (lf 79791760533807327459983364) (lf 774702702684110872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148056197) (lf 8855419045659984740416) (lf 12148056197) (lf 12148056197)) (node (lf 119860593524939) (lf 1103492970520854566) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007221) (lf 909828291207708714) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 1035911485635477528) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 981896877409255500) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 7305586267904576503816) (lf 14698569875) (lf 14698569875)) (lf 3178773)) (node (node (lf 88520954929289) (lf 8043735273822407524396) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115288703129) (lf 125352782151780) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832738461) (lf 7453178237092054122508) (lf 14832738461) (lf 14832738461)) (lf 810731504870522904)) (node (node (lf 12819112095) (lf 1080962875072053300) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342723) (lf 1130488178931875862) (lf 112713432342723) (lf 112713432342723)) (node (lf 66528037642343) (lf 909828289865531414) (lf 66528037642343) (lf 66528037642343)) (lf 105562176995392)))) (node (node (node (node (lf 1106053) (lf 116555346771979) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 1117004865827602490) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 1130496975293464602) (lf 1630279) (lf 1630279)) (node (lf 1080994217999302828) (lf 909828290133966874) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552835717) (lf 1008889885857628184) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515687) (lf 1080969472141819968) (lf 1515687) (lf 1515687)) (node (lf 8707854107422429315212) (lf 138003608961118) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941725) (lf 1071967774337515594) (lf 1941725) (lf 1941725))) (node (node (lf 83418980732527781374738436) (lf 864776898818342940) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080969475363537040) (lf 9150611997831264501844) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 122059885166742) (lf 828755799051681800) (lf 122059885166742) (lf 122059885166742)) (lf 3211559)) (node (node (lf 85232590957989897477251082) (lf 1008905279020417076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935485086) (lf 1130494775062216712) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101304993) (lf 882806691430170636) (lf 15101304993) (lf 15101304993)) (lf 954848891969896476))) (node (node (node (lf 1409392645) (lf 1080987063388209163) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 123153758814266) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1130507970812559392) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317645164718) (lf 1071957877122252832) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81605370723245044590002182) (lf 8855337958876459368472) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 8486484168583169130568) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 1130534361507938372) (lf 14966972615) (lf 14966972615)) (lf 1157561459784024256)) (node (node (lf 6641530511650192507012) (lf 8855446047466539712540) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 8855473103149164445786) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711950489) (lf 909801898499457032) (lf 16711950489) (lf 16711950489)) (lf 3211591)) (node (node (lf 17594132414476) (lf 8855355988668131672116) (lf 17594132414476) (lf 17594132414476)) (node (lf 4765294659) (lf 1130485979237498892) (lf 4765294659) (lf 4765294659)) (node (lf 57181383442500) (lf 828753600833699860) (lf 57181383442500) (lf 57181383442500)) (lf 981883680853491723))) (node (node (node (lf 7231862348606289805445) (lf 1117024658043895920) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894275619) (lf 8412616123096857378880) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 1130514568150859812) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 8191246171619522560036) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 8412724187497681911832) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 1035937873914544200) (lf 1433647) (lf 1433647)) (node (lf 12396716473472743178256) (lf 5460866824533992112136) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 3326217)) (node (node (lf 1237139) (lf 94565114003500) (lf 1237139) (lf 1237139)) (node (lf 104465954029718) (lf 9150621011627589025888) (lf 104465954029718) (lf 104465954029718)) (node (lf 9224371956933029609626) (lf 5903633720499123699724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277151)) (node (node (lf 2214846491) (lf 8486529193584326639668) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1130491477332590612) (lf 1613893) (lf 1613893)) (node (lf 4353927054535982596134) (lf 828750302432985110) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 136347495383047))) (node (node (node (lf 13490004101) (lf 810731499703140376) (lf 13490004101) (lf 13490004101)) (node (lf 125905692565637) (lf 8486511185782886891584) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167996997) (lf 137999850209318) (lf 5167996997) (lf 5167996997)) (node (lf 2039929) (lf 891806191687614506) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 1116976278928293912) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 9150611993433217990732) (lf 16040583343) (lf 16040583343)) (node (lf 46734747664404) (lf 7305604282303086018568) (lf 46734747664404) (lf 46734747664404)) (lf 3227927)) (node (node (lf 101715631349909) (lf 8855419034664868462636) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638576050203) (lf 1117019159479009382) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 828750301761896460) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 900803497418096664)) (node (node (lf 14966579355) (lf 1026926274868150330) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 1103473178237517846) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227529) (lf 7305793441184017317910) (lf 62129454227529) (lf 62129454227529)) (lf 1026930672914726923)))) (node (node (node (node (lf 1204359) (lf 1008926169741606923) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 1117009263874179130) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106338197510) (lf 1130512368456482842) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826572574823) (lf 6272631663363885400096) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918828891648401540) (lf 83571339903000) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416491657) (lf 8412634141893413404744) (lf 12416491657) (lf 12416491657)) (node (lf 647239) (lf 138004682702958) (lf 647239) (lf 647239)) (node (lf 69826975096895) (lf 8191246189211708604484) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 99516339626131) (lf 9150503880653881835548) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 1035944470984310868) (lf 3557187603) (lf 3557187603)) (node (lf 1745049) (lf 882806691161735176) (lf 1745049) (lf 1745049)) (lf 3326247)) (node (node (lf 120407060603027) (lf 8043645206227906461748) (lf 120407060603027) (lf 120407060603027)) (node (lf 532512) (lf 1130507969201946632) (lf 532512) (lf 532512)) (node (lf 6913040483) (lf 891789699013197836) (lf 6913040483) (lf 6913040483)) (lf 900814488306286603))) (node (node (node (lf 4630683653) (lf 125351439925259) (lf 4630683653) (lf 4630683653)) (node (lf 6644129827) (lf 125352782102586) (lf 6644129827) (lf 6644129827)) (node (lf 7047028805) (lf 1130525562998865952) (lf 7047028805) (lf 7047028805)) (node (lf 7584202856) (lf 8781505950983259668512) (lf 7584202856) (lf 7584202856))) (node (node (lf 1695889) (lf 8855355973274968883224) (lf 1695889) (lf 1695889)) (node (lf 11544125602) (lf 8412724213885960978504) (lf 11544125602) (lf 11544125602)) (node (lf 7583948877) (lf 134703462809670) (lf 7583948877) (lf 7583948877)) (lf 3227907)) (node (node (lf 7822230220957683957892) (lf 9150611967044938924060) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 1117012562409242714) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909905947) (lf 5903624713299868942348) (lf 52232909905947) (lf 52232909905947)) (lf 3342663)) (node (node (lf 88521223397517) (lf 8855392017465150701620) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570650179) (lf 1130494775330652172) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820260036) (lf 891813891221798932) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1080962874132037643))) (node (node (node (lf 319495) (lf 7379400274593406222360) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 900825487046672448) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 1130534359360454692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 882806693175001126) (lf 2056371) (lf 2056371))) (node (node (lf 10805715085) (lf 1008889887871205400) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 9150666034429723279432) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 7305541231908302716936) (lf 1745107) (lf 1745107)) (lf 3260685)) (node (node (lf 13745439023113) (lf 9150449846254446313516) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 9150666047623862812768) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 675616916899020812) (lf 14832853205) (lf 14832853205)) (lf 3285391)) (node (node (lf 2080595991) (lf 1035926877456089140) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 134702523645972) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387704518) (lf 7453205264187376533526) (lf 130857387704518) (lf 130857387704518)) (lf 900825487650652224))) (node (node (node (lf 106507) (lf 7822230218754297856024) (lf 106507) (lf 106507)) (node (lf 1324083581831888902) (lf 1026926275271098432) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 42336164282380) (lf 1130507971483648042) (lf 42336164282380) (lf 42336164282380)) (node (lf 991336) (lf 882809992917844030) (lf 991336) (lf 991336))) (node (node (lf 12013723795) (lf 8264952078723155656732) (lf 12013723795) (lf 12013723795)) (node (lf 1974447) (lf 1080976069211586636) (lf 1974447) (lf 1974447)) (node (lf 14832803989) (lf 828750301493461000) (lf 14832803989) (lf 14832803989)) (lf 3162395)) (node (node (lf 10805780617) (lf 1026915280154820652) (lf 10805780617) (lf 10805780617)) (node (lf 34088820228122) (lf 1117019159881777254) (lf 34088820228122) (lf 34088820228122)) (node (lf 123710025195727) (lf 720652913172807692) (lf 123710025195727) (lf 123710025195727)) (lf 1026904286984699928)) (node (node (lf 8191210140627843104918) (lf 981894675969933370) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 138001058545686) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076604459) (lf 6272613645666841002010) (lf 61030076604459) (lf 61030076604459)) (lf 1117002667811340360))))))
set_option maxRecDepth 524288 in
private def p32764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f54329865f06220bf41d0833d06aa0a3c4f3863113be3f9e30f8f029edf037c7b74fe582c2057c5eb8f4317693f8e60b85ff18413aee75d8b8c9fc303bc3604fdf8bc618e27eec4bb0b113dfe02e8c871efe079c0a64fdb877a00527ecc28f1e013efe25584a71f7d3f5e06e8fa49fab03dc79e4f1381763c4a5eacfd517aa2ed40d68bb897ab06cc0d78bd49fab2f5c60881b117753f4e61e81d9180d3eee7dd8bef03ae2fc27e8c1d51862075c0ec8c171e462fea7e7c685190a3b8c6414fcd847217541434fcb8eca1c627e4cbfb17ba2e647e3c15f02893f163858fc38eca1b427e0c16104193efe6388ee318d91b0602e86c09f7b0c6c1974a9386c60e5a544ca871512187c54946c1816e1b9c36086f702993eee0ec81df18213ee60d5819482eb01140ba4fb78cbe3d241aa4fb598e2175465c46db8ed21b6a7d9c685182a30842ea8ee3183d3ec6026809a850b02dc37386c10e320a127d7c08300be08e47c682b30e2e3eb63b487229f57017c7c64fa98dc61d9c36c4fa7809e027a7d2c04301353e8e523861d14813e86032868b1f4201f40b7816903993e863458f9f808601140e846bb805e1b1c03882810d9a004c35d873508353dd625484ad19711b2e39f80b70d961bb2363c7150e3a1aec36386cd0e7a3dd27cec6c11f371b9c05b4f99816e1b8c37386bb0d821b3439c8f759eea01c27cbc7650e713e5638e87590e793e4e02f806118d93e4611982c09f1f0d2464b4f8d84720a027c5c5d5077a107a7c4c5d508353e1e01282c09f0b0bbc1604f838bfe0ef42a0845e9f033b8c65e4f7f81d203bc79e8c169efb01b400181449ef73de405b4a978eca1bda544ca97151e188c5444f798dee1d943734f7783be078c6044f75800e106a7b9c5ff180d3dc60408083182d3dbe0e18f129edb1d9c3794f69835606b404d804b17b13d1e02e8f469ecb017401980d702c23d3603680b71e2f3c5c3664f1b868e31f2382c75f0e093c1612482c09e073c14184cf031eca317c63d823500be3c6c1848f4d05d20b3c645808305b23da47b68397074209fc38c87651e9e1b9c066849b016d3db67a68f1b059e322c16c808300be07f46688f111ed702dc37386c10e323c727b4cf4d1e3e311406b8bb11ece07e432f82a106a93d9e1748303072d3cbe79780b69ecb3c6c1688f4c9e6f3cdc38a4f6383be05127afc2f306a93d0e0df8f509e671d9c38a4f1b97a23d3478f8c4501a601fc3448f5f19160b5479981fd03f207d46688c0f184e3c6c0b08f629e3701747888f1b1e8602dc16c829118f53cce1748f329ec70a745d84f339e660e5a7b0c7690e013d7e5e88f4d1e3e31140698f1b05d201fc1618685059a0b0462f8025005200e479e8c27035e022c36c86bb0dfe3ccc1cb80c903fa07e42398cd1181e332c077854103290c267a680bb017a0c241cb4ec788ea1a147718485198a32dc030849f076e10cc7ad8cd1096616242c58ec69ebb1d9c39a4f5b893e01840f18f59816e1b9c360873908313d5e3b486e49e3f07bc1748f1e9e9b3d3464f4f558e0e083a7a1c0ef00ba3d0a797cf2f0dd53d4e1cb80cd0732126c10680b71e2e1c1a7a8c68503493d3e32f806500ce0d527a6cf2119160ba47a48c4506920d1c6078c7b00ba08e416c829b054209fc62f8bb10e2a00cc06b81611e971aec366806c9e9307bc1d183969e8f03bc7a2c0b71e871b9c7a0c6c11e7f1bdc0a34f3d83ea3c2279dc14500da3ce63798f378ece1b3279ac7690de13cce1d08c9e9e631bec11c8f2f84fe3cb6363871c9e5716843014f299dc6145a793c0db04193c9638e80b70d8e1baa791c6851e313c8617782bc9e073c6c62281d51e063c7e1d283969e37075434281d703b23c6a78ec23904fd3c0e0ea868501963c7466885891e06309c0d480fd181e07642ca8c449e07077c7818c0e9e3b1a140f381e31e37303c6138f1981fa06a278bc7670dc53c560d581ad035e2fb45e88f138096026a788c6850956129c787ccc51dc6332a786c28f0bc13c2e33a86a49e131a140d44f078ce219ea782c347193d3c0e1a48c9e9e030bdc31c8eff81920e5a77ec5fb0cf1092e125824d0ccd087e2b7821e80f301e42274efb840a163a77cc15506a9024e04984989def06340da4ef58cde0c8c19e4ef38cd21aac3414ef1848a00aa777c20b07390c0618a83010199175e01280270b5d087e10f8093039d137632d86551d690eee2a285b70b72191c1dd80410bae08d426e4eed85da0aea775c56b0c22100c24744dd89b213741f380150e5a1d9c35c4ee98032009c2064ee785de0aea288c5150a220412772c33701f204da75ec3cb1d793b8e25883cb08e53b860b380f5026d05d603180e302ea01f276fc1471dbb1cec76dc75f0df1091e062802a848b091412386669db312cc2394ed781c607b40b782269dab190c1758ed389760332768c56709293b3e07181ed02de08a2766c0e300c605fc226807c9d9705e429d47518ece1d42764c16701ea04e2118c567093108ae11880bb04553b1e20c8ec5899e3b0e39a8ec18ece1d1a75fc2eb0c6d3af6258846a9d772e9c2a08ba89d7319bc13885c684cf09e4133802a9d6f197432b8eb58ade1a62759c4550a893ac622a86069d5f159c34c4ead851e0d52755c4550a95139627184e500553aa633e8649065d3a9e26384cb15e1) (ReplayFast.packedGroup 6 0x31cc0fe83588dbf0324063868503ee07ac81090271e521bc46398c2f17b640c4630832105820b0c0128029034e11cc0d58c71010a4074805875f177e1b7c0454f2983ee3c8c53f90391e52128479f4f298d0a197404180851e52321279fca7f204e07ac0fb81f51e46075402d8f7b18fe30c406b8161207602dc373903d0eca000c79f503b94fe0324063865d05c640ec645503da04e07ac53f8c3102c2035c7a54f7ba04e07ac7bd8161052e30d27bdc0d9204e07d40ea805b207a000c7f6814505b63dea81ec1f703ea3c8c0ea80c9018e016c32e80d91e9602dc16d82dd195e40ee31c85dd0a2d3d2e02d8f4aa07307dc14b8c96a06f032406384a5095232f466890358bba18e2819c5ff198d40c68108bdb1f7e409c0f58c2f02c207d463386f103aa016c04182db1e992f6e0178031177e3fac5ed502f80b600d4221806e9f7f1a147df502d85c6322a815cf65189540a621b841aa04f3c8c8108bf9052e2ffa812c58d09a93e460638f1d04fe3e446184f3b80b61b543ac871d04fe003c0028f3a9efb3e4464346d580b61b5437d8f7ca04712bc78850219e4607d432f827d06b1407e61e8ee31875407637c81d52037016c0b0814a9e973d2c3715019a0162eda80bc685094e12ac6038ee3180940560c98ffd20272a5c3814f57802a02dc7ab86bc8e4f1d64393501185d618d2807c2eb0c71401612190048e631d94398500d8e561cfa805c2cf057940267d480b69d8302dc26a8ec10dc5401e17586428de3035c0688c2f0de22efa802c2cd057d400e7e2820c9fe7196c7f9500186ee064a5ecc02f00622f645438bb49fff3f0c36e4ffd81de05127fdc1f51fef0ba41cb4af5965e115457a4fe781060ac27f2c6870d12190a7ecc1eb03a53ec61c3839a9e2f0b941604f059e46197c0c28fd506a52e0e02d80d703b208340a28a970e152dbe34281a50d163c2407b81d3010e3c8c7f28bd302c62fc2547c74f15131cac3704a8781c20b447d84a7f84920bb41604a3b816e3c5c037416b8d0e05ac0b383b2931b136427a498998363c8c60049839e4630624bfc31b066125762398ca692af12ec25c851691e30b0463f48e386360e0244cc05f1e3a09fc7c88c1690e7197c1ac42a7854e197c44c82e912ae21cc79181f515260e5c1aa830306220a3c4c486311fce260a439c2a712ae226417486530d0e21cc18183a106223c844c48c1711c60a3c3418c25130617bc4c548e3982a0b647d785c90c3e18c41844873854e226478f8c1105d2194c32f865b0d120e5c0fc8bef12ba0d541b3829b05420da45c68c250b820584471887311e60c1c2fa88f092bb0ba41cb81fd184607e45f781d51e3e304414882991fb23c146098b8d1e06305c7b884af05ba3d924abc89905d2194c32f865b0d122634183830317060e5c0fa81f912fe28ec1aa48999132194c32f865b0d123fe460d895d060e255c1c38b8312fe0d4451dc291051e30942e08b790bd22dba4bfc6530cb61a2414d8369184a17045c285f516dd255e7fc895d06060be4183865f12fe0a3c1a88957184925fe3188a89184d25767fc8c1b1132194c32f865b0d1226341c3895d06220d8c4c4835105220a3c61285c1130617a44bf49578cb6194c14d86890b82255c14b895d14fe0c1c17c8a8f0bd23fcc543495786060dd4188898912fe17d44c548998cbe255c183830305f2292444c8ff714753fce2f085e3097218d251dc6530cb61a2460c829b06d230942e08a4b0bea28ea44cc39703ea2262153c65f054e29347fd82e91fe63c8c0fa8a93072e0d54188828f149229043188fe69fe73fec153889998323c7c608836705420d247f988989ff70a9c329865b0d123fe460c829b1826170451d825906ba26627fcc65f1fef3c8c1a98f230cbe3fd614b83589fe72fbc0b08b8c9fe3329c2548cae93cf090c15f4321857e0af401280c71e110a9e19082a68cf70b9415e4321864219ec1c389e718263064329865b0d1217041b1835d1346096453f467b8ca6196c34489e718263fc41ae867a9fe3194c32f865b0d120cec33d49e78536306233dc9eb04b217045b743219e460e0c32f867b070e0c844f38fe985260d624f3cf230cbe0d4a190cf230cbe0d4c79183210cf51bc60f58f428643194c32f865b0d120d641b18369051e2a442e08a870ce20c8453f467b8ca6197c32d868906a60d641b48293051e2e142e08b790ce62dbc190c5eb0cf50a9e329865f06fa0dfc190831b054e1bc44f5835d067a0cec4f38fd51e460d4a4f3c65f18360ba44f3839703f2277e14883548de31bc47f489df1fdf2e341508c189fd30b0c60d8b9f1e4630047f48bc501ba3e947f581bf17c630dc0ae8f23180203747d281bf186e07647f58be300ba051437986f90ece1d7c377871b1fde3c7401e8c67052a31427f4c2c5053a3142378c6851fd2306c7918c011fe230dc0f581a91e8603dc5e28be301a2057c3784ff19e46300406b81610de13c8e0f98f228de33fb402d82c300da1b3436787670ed21c543788f1d18ce3fbc5e282c5052231427f7c6851fd62f8c08a81ab034a069c05d801901353fae3428fea9fdb1a140178031178a2f8c7f5c0f70382069a7f4c05b01060ba44ef89e7072e07540fc81fd03de2fbc6118c1101ae05840a286f90ebe1ba425080b693cf0d8c60c49df85d207d41cb81f51e46)) (q (ReplayFast.packedGroup 6 0x1352478d03d0192031c5ed86390b9205dc0f690430dbe016c4788c23187e020406b8f7d0192031c31c86850cb6178c771849d198d3df60ea80b70dce1d9438c80c71e4a3e347be48f1a07a03240638bdb0c7217240bb81ed0dbe075402d868511e2304406b84a120960b04014823308e63c940428c20a0973dc460b901f84723c92478d03d0192031c5ed86390b9205dc0f681d500b61a14040904b11e2036479284a70956407a478c0c7046608e4478504b810240f406480c717b618e42e481d500b6196c06b85e3082e412c119823905823f3c2538284a0971284792504988761352820c377144140f606480c717b618d40bb81f9207a0b7c16c902918fd40f606480c717b618d40bb81f918ce0b6c6309029860e0af25edc17703f22f6c788cf1105c20b8c6334f1198f60b7c6574bdb81b205dc0f681f920861b7c0ea80c700b62f6c63d8c27188a32bc6688f11010202dc37187670d9a1c448148c8b05820af411982430586317c0198f2500e2096c2f68cd4a0531b7c613808103aa016c78880b70dca1da43918701019202ec342837704720ac41618f150326065c008854119963b8c2398cc5078a32dc21b8f5a97b703640bb81f920861b7c3428bdb18e632a4611903d190e0ddc81484a9095a3e067c08cc6a05340f464382390dbe308c04081d50192016c34280b70dca1b9c3b487650e461ce415b85ff198e3b8c2398cbd076a0f142ea9029196940f636f8c230102075406480c70182016c34282c1005208cc121847318b2331c01984a91e4a02dc2e485d50dc632f43b38f8897b712bc06c86df03aa032402d868517b60a9c60a903d1ee2305c7f180b70bfe3b8c23986e71f66307c1da83c50eca307439c9028a07b1b7c0ea80c9018e030402d82c1201600a41198bb900fe00bc05b8f250dc617242ea8767183e3e26366903c97b712bc06c817703da07e40ea805b010202dc37386e90eca1d7c39c87571f1241045ed8c37208e30f25edc4af01b2075402d8081016e1b9c3b287391f124104374875f0eae1b8c3b386d902ee07e4063904b0d4241242a08c85057a402c1618bdb1795412e04080c718fe0af480582c317b62f12824c1d50af5411e35085410af5410606480c700b61a14228847300520ed41e282c11902318481f8fce9f1303647c4503f8baa40a27c4c0c90d0a05dc0fc81ed095e075402d8081016e1b943b487430dd21d7c394903f08e60ed477186e70eca1ce48208c2f187610ec7c45041a08605dc0f686870d16166c34280c903f212bc0ea805b010202dc37287690e861ba43af8729207e11bc23a8ee30dc61d9c3a390410d420ddc822c58d146d4106652858d0876133a81fc081095e07543429017194e15042ff8a251682117c81dc37920331a6c82250178d420ddc1c846d58d0a1b5461b4bf98bfe289236acc3d06ee17fc2a08a2482ef410c36a86df03aa031c02d8bef17f23024040903b202e05dc5fd903f181e0b848208f2501a2406281fc6d50192031c0bb903f17f53c96792828082ef1b548218c09202e2fe481d86df17de02040ea80c9018e016c16c8177181e18e42e482810e3a1d643758fb781b202da0bbc6d517f20b648218c09202e1b7c5f7808103aa031c02d868502ee301c2a085ff1682289434d86a106f230047db8bf101ae02dc37287690e86117c822c3bf078219420bbd03b0dbe2fbc04081d50192016c3428ee308de11cc6028475004e00741da83c50baa300c01a843708361cd439b87390ece1da43b2872d0d7a1b9c1f38015016e13c407680d701a22f4c5f88bb717fe05dc0e18138a08707ec0fe8872a0831734606503b818e08cc11c82c117f5409e34284a9095a407a478c2c118611b5636a81430dbe031c81d88f118363edc6084f9183e207f461b48f1a076409c7c888f0a07b10bc218807091e323c407781d500b6410481e827ea083032406382d905c231fc657903fa07e0af27c8d0270daa050c06480c71f6e3e4416c82e118623114790903f860e18d281ec71d0eb21bec0a6503b8286197c1c18358a07308e41bb903185860ac27c8c0ef03aa016c0a686f90ebe1c6c7c850278daa050c063865f185e3edc1ac502185863c4a79fc05b1e7d407616f8f3aa02b03bc04090148de71b7c60d80ef02c2035c0ea805b00de1b343b386f3028d23c60638233047223c27bdc20102861b7c0ff843b1e83142c6524c6981ae312602d80728de33d0438146d582c2035c36f81d500b61bc436a8c151ffa1bcc3b386cd18d2312479fc03300d931a606b805b00da00bc5438bbe97b700bc79f46d582c2035c36f81d518d21b54609900517b6305a36ac16101ae1b7c0ea80c9018e016c11a8f3b0daa0b843ac8c270e3a3dea634c05b02c207547fe86f90ebe1c6c37987670d9a035c06480c718d23cec03682e1000a00cc7948f7b8506172431c4f3f835e022a794cc8b200a317a634c16103aa035c5edc2d91e751bc6378868b04021b7c0e7805b02c207545ed8ffd0de61d9c36686f90ebe1c6c0b080d703aa0324063805b1e7601b416c82e1000a0a0c80585c90c72322a5edc16101ae1b7c0ea80c71e760b648058c168de31a2c10086df039e06ac0b080d702860754064805b0d0a305404080ef1ffa1bcc37b87670eca1b3438181950de231c4771846f090a31b4634843b006a01ba378c65f0a82) (ReplayFast.packedGroup 6 0x29fc7b881d500b6050c0fc8fbf18fe32bc16e80b70dca1da43a190651f06329a832c6df02ee29fc7b8849f03aa016c51b8543195e31fc16e80b701921a14831c4731f720f146504189882e19740c4906303da07c428b5063856607f415981f920b540c615981f902ee0d1c24f86df14fe3dc40ea805b016e1b9c3b286f7186a31460a38bfe856706ac51b849f0a861b7c0bb8a7f1ee2075402d8c7f195e30dc16e81ad035e02dc5f18bc50dca2a1c789876918a20b0c35e8723056515ee350857aa0431a841c8501583e2416a51bc177082e150c36f8a7f1ee2127c0ea805b205a02dc5ea8a3703da07c480a4f69816e312e37187670d9a01c25eac5430dbe0324342906108e63ee41e28c1c946f1b7c0bb8a7f1ee2127c0ea805b0a8640b405b86e90ebe1d5c37387650dee28dc6458c3117aa415c6438be58d4216342bc4a37946e1b7c0bb8a7f1ee2127c0ea805b0a8640b405b86e50ed21c8c38083770326003c15882c320c52f5636f817714fe3dc424f81d500b6150c81680b70dce1d9437b86e30ece1d1c0648685186210ec82b8c870a82163464284cf178f11d42374a378dbe05dc53f8f71093e075402d8543205a02dc37287690e461c0405d81ab146e2f1c5ea8bd906ee417c0cc800f01da0ac45f282c31857013c04d4bd9986206b45ee4bc7946e1b7c0bb8a7f1ee2127c0ea805b0a8640b405b86e50ed21c8c3808bc706ee066400782b1058610ec7b44bc783561b7c0bb8a7f1ee2127c0ea805b0a8640b405b86e30ece1d1c36680bb186210ec0d78bc1150e012c04e8c4b08ea00cc267820500dd28de0d586df02ee29fc7b8849f03aa016c2a1902d016e1b943b48723031a41945e38a37000a00cc5ec8c4b177a40841584a378dbe05dc53f8f71093e075402d8543205a02dc37187670d9a1a2c3438a370b3607ec615903117e22f5c21d815f00dd40c60c586df02ee29fc7b8849f03aa016c2a1902d016e1b9c3b286f7206130ae343868b146e166c0fd817714fe1b7c7b88543205a127c0ea805b016e1b943b48723031a1b9c3b29065178e062c0d586f7185528de0bb8a7f0dbe3dc42a1902d093e075402d80b70dca1da4391818d0dce1d948328bc7031606ac37b8a3703f630ac8188bf11f8e2f5a818c1ad028e2f4a615c6df02ee29fc7b881d517ea051c5dd8c31206230aa5facbfb176e2fd4818cf13187308dc818414780b605840a34bc7835e30c46158237058a0ac251bc5430dbe063483281ab070607fc61c81ad035e2f1c5f68beb0b1a1a8451b4bc782ee194c32f80f502da2f1c09b829706752f1e0bb8a7f0a8640b424f86df1ee20754029804b20be2f1a61cc17714fe150c8168383093e1b7c7b881d501921a146228c31187e417c36a8c3920cf0f142395065852205da831cf69087a326e14b8c9a9ed31b7c0bb8a7f1ee2127c0ea805b0a8640b405b86e50ed21c0437187670d9a02ec1488071000600bc019819318563da45de505f80b6417a11ec23d149941860bb8a7f0dbe41661538fe3184d117e2ff845ea0af1b7c0bb8a7f182e075402d9056926705dc53f8c310dbe305c0ea805b0d162f040e781af20b21a143508541126540b616d902ca0bf3ee405b505d8ae2416e20b90158cba145a7dcc6e30ece1b3402d8035086e01c276fc1612029150e24f80c9018e18d431d86390b9205dc36f8a7f1ee2075402d86850a863b7c64482db087602dc60686e709a21d9423a873908de106c1de8cc89dbf150c06480c70c72172436f817714fe016c21e8edf083a3dc40ea87390e761d943af86e70df202dc16d8c31182e07b45fd80ef02993b7e02d80c903aa05dc53f86df1ee2031c31c85c90a8610f476f8fb90e721cec3b2875f0dce1be405b82db182e4166643905783f640f45fd4fb980b6107276fc05b019207540bb8a7f0dbe3dc406386390b92150c21e8c0d0c6a3b0631d9024981b1a143a5874f0eca1cac39c86ed083602dc1da83bd05b625762398c848de71634760454382ee1b7c2a18c1b068e30622a1c0c9018e18e42e481d50de632b40f781f90876310c2a18c0c8de7032406386350c7618e42e486df02ee29fc7b881d500b61a1421e86f312ba3b7c61b81ed180203bc20e87350e6e1cec3b387690ebe1d1c38086f909a213540a384750b16056c2378c8d194e0eac2a08fb904553b7e0bb834703de30d24aecf91195207bc61f46f3887a032406386390b92075402d895d0ae207f47df816101de1bcc76f841a8de7001c379495d82ee25746549055868e325a4aec43d0192031c31a863b0c7217240ea805b12ba07e482a854381de150a4aec0c90d0a163426a874b0eca1ce420d83b5077a257282ac20102ee1b7c0ff9053868e2ffa828cfc30e95150e02d8161028e3b7420e423d856e1a742a1823c88af0b6c1bb80110026066422b82b69f33016c7cc504f8d961072813c4a9204d410e20c8437196d409e3429027095e410a826cfe117f5410e25681f11f0108fe7718cc6847b08fc11e8650856705dc53f8c7f0dbe3dc4064805b0d0a00cc11b801505660ed42ff895c970705845c1503d82c23ff27bacf75198a12946654fbf995207ec6004bdb8dc602da478c00500e105de0bb81ed11e230bc06b86df182a020481e81d500b6410c6398fbf016e1b8c3b387470192031c5ed86350c7631dc7bec58d088a))) (q (q (ReplayFast.packedGroup 6 0x58422f800700dd227e6008c0708ae117a36acca506ee227a1c7c073018e03240bb814302d607f460181fb14fe1c9436a4073818e03240bb814302d607f460181fb14fe40d464186f1194a0ddc039416b82ee29fc0b5838f018e03240a18c031e060b7478d416b871e05dc0a1823f02e61b7c53f8f7103aa016c05b816b068e07e478186df02ee29fc7b881d500b602dc37287690e8605cc3428bc717aa3b8c5ec801101de117c6034bd9986a1b7c0bb8a7f1ee2075402d80b70dce1d9437b8c5097ab050c6484bc782ee07fe53f8c7c82d71ba43af87570dca1da43a187230e023dc40ea868503fe05ac0cb819500222f1c1bb8ca5195e3b8c22f8ca6978f1ba43af875718fe30c46438be5191505ae0ea80bb0d0a06ac0b58543178e329461b8ee3035a06bc6538be3178a17fc025845d08ea02725e3c68506ee227c5158a251dc61a848194543988a32bc78a83770586066400782b082d71a1463f8c3117b2321c64586a10af2081c1028a7302d623521c7c177028608fc36f8a7f1ee2075406480c700b6150c1c7874f03f21cac60186538dda02da0b9c1430dbe05dc53f8f7103aa0324063805b0d0a05cc0f781f10566300c0c4823f016e1b9437487690ebe1c8c3948653178e3b8c5ea8377187240846634c3986ee08f62ff823c97eb30242a08c0697ab33442a08a36978f0a5c64846538dbe05dc53f8f71018e03240a1817303de300c0ea805b03e208fc05b86e30ece1d1c3428635206a18ec6608cbd088a15042688bc7197105ce0a1817703aa0324063868502e607f40fd865318062fd461c86f11dc640d47f8837719362f4c5ea4c9b981e12a46034bd380b63b7a378c1fb03fa050c36f817714fe3dc40ea805b187630145e980ef02c21bc261cca7f190640d43924c0398060b6c16e8ca5206a32ba601ca7f18fe320c81a902c97eb194c0b981fb03fa050c36f817714fe3dc40ea80c9018e016c34280b70dca1da4380872317a63b8c81a8beb17ea064c00780ef056e3dcc6074bf582e62fac37387650dee07f42b881d503220ddc7c18c3697d71b9c3b286f702ee29fc82b8c3097a730146418ca501de4002329c17303f6063432980b500e62f4a5ead02718892f4e0a184a31267127451b47259f9e12a4645407382861b7c0bb8a7f1ee20324063805b206a330461d8c05190611140b0889f0e4a1d94039465382e607ec0fe817714fe194c4998bb7a05a41a2499c17303fa07ec329818d0356050c36f817714fe3dc40ea80bb00b61a1405b86e50dce1da43b287010e461d0c37b86d5113e3b8c4998c451f2230f422b85ff08b60ad423a8089058602845dd4933831606340d581fb0dbe05dc53f8f7103aa06b40d7814717a62edc5438bf4913f06ac61d81ad035e2f9c5e48a871e2630e462a46d58dbe05dc53f8f7103aa016c05b86e70eca1bdc0a18c7f1f9e30c45fd8c8b12662a1c81546538356050c36f817714fe3dc40ea80c9018e40d461d8c05190632940d782db17922a1c7b28c5482e7050c36f817714fe3dc40ea805b031208fc0b981ff071e3c0c16e80b70dce1d9437b8653181240f461f465382ee29fc0a181890dbe05cc0ff838f1e060b7411f8f7103aa1a142a086d51dc630f43298c068dab050c36f817714fe3dc40ea8c3b180a194e0b08f46871f05dc36f81ff068e050c06480c7206a3242039c6d100e505ce0bb8143047e29fc0c486df1ee2075402d868503f20acc1bb82db016e05cc37186e50ece1da43a387010e46150c0c98003001e0ac415b82c3071e32f46688ee320650e3e36f817714fe3dc40ea805b016e1bac3ac87610dd21d7c39486e30ece1b340a180bb018e194c32d86890a8228dc350838f07320c5c1488c9b0c7601c42e086290bda28fa11fc0c9018e1a1436a9023197a40dc11f46d5a06a128465e4173835605dc53f8143031207e415982db06ee1b7c7b881d500b61a1405b86e30dca1ba43b387690ebe1d1c39187290a8605cc65e8cd1187e3b8c0d681af198e2fac5e685ff1e260b0c15a417385660b6c1bb86850a8228dc350838f02e630ec77186d482e706b4101889f02e605b45f04a378d0a3c3a2a1c14302ee03240638635206a18ec65e8c3b1efa3302159c685194a32a47718541194d06267e78541190d050e36f817714fe3dc40ea805b0a86127c0a18c27182e2f5416e80b6828728dc2a1817714fe1a147dc8189056628940a181fd18fe32bc83285ff194d050e0a1905a85673ee40c48143146e075402d82b3180607f47c88edf1801300e7dc8143093e150c36f817714fe3dc40ea805b03fe3c0c60180b705ba3efc0778bfa98073ee460142b39f72050c24f854303160acc0fe8fbf20613ee60a19014831306240a18a37093e150c36f817714fe3dc40ea805b1f72414c05b906b20b5414e0a18a370dbe05dc53f8f7103aa1b943b48701032a03bc8298c009f73050c51b849f0a861b7c0bb8a7f1ee2075402d81911f7202dc7df906b83fa41a663f82dd195d3efe0bb8a7f0dbe0754064805b0d0a07fc78182dd18622fec6438541028e321437c84730ebe0ed41e2873b083210dc6404fb9946e075437387650dee300c2b881fd1f223e0e0a38fbe98071b9c3b286f7028605dc36f81d500b607fc1a38c35207a050c06486851812150460384731f720f146014143946e127c2a186df02ee) (ReplayFast.packedGroup 6 0xb7405b86e70eca1bdc38c8bcb00ce2fac653834f1e3e2fd481e8c3c97d7332c1bb86a1019a039c34586870b36411461e4bcb85ba2f2c638431580b629fc1608c71004200a4119824305c2315c05b80330dc63c943b385c91f123ed211fc54101b2050c665902303c6020402d84bd082e08fc64282dd016e1b9c3b28719062a0acc5e58c7117cb0d1c64a4bcb80b63c7218ac54119961a1c34483770d42190c528863d19910ac60f182dd202d08fe0a185411996408c0f1808100b629fc1608c7104660b8479741438d0a08fc0a18ee3096a11bc2398cbd08ea0ed41e28cb5006a10dc040805b01b2127c15882d705ee32a40f08f688563127c06c86350c7218ec2e484d11d8623c20a1c23f198e020402d80d9093a050c16b82f505ee0bc46398ca9190e07847b54143847e050c18a8c87056207840eb8ca91e3e30fa158c6390b9208fc663849d01b2020402d895d19520ac436a8cbd206a31cc16c901e8dab127402d83bd0da9257631c85c9093a0364040805b05b602dc37286e70ed21d9438087230e721c6422b88f1197a40d47c68c7291e3016c36ac43b08350c5631a8073057a0b04010830d861a03320a1c23f198e050c18a8ca88a873e3c7bb431580e60e5c11f82b58742325a158ccc7093a0364040805b0e721cec3b2875f0dce1be405b82d918e63c7c1a78c3f207a2fd20a1c23f097232f421d83bd017e127406c83150102016c0f08143190e0b6c05b86e30dca1b9c3b387690eca1d1c391873908361724318863b09a211d422a847708f20ad465a8bcd05863e9a0a1c05b14fe0b04639824305be050c62c423f85620bdc16b80cb0a821a1411f82b3194e11cc1da8626847f0ac417a82d7019615040f180810d0a08fc2a18ee308de11cc23a83b5078a1b542e4862f0c76078c040805b01b2128431380b719661b8c2208767113f1d1c26846d583c6020402d80d90942189c80f8c6c8a87016c63880d909423daa11fc2b105e2030c2a081e3047d0ac6039868b0d0a1a2436a85430daa18d4158854100e6329c1cb86f186020e847a746d58562150432e84b9096a227c28b42b180e61a2c3428689056212d42a1c46f08e6008c5f242b18a860b6c4ae854103c60c54040805b17ea03bc06c84a1016e1b8c37286e70ece1da43b286cd0e8e1c0439187390e32064c5e580d9017e12e465c843b11e21bc415845438a82078c04086850a861b5425a802308e52576032831500e61a2c34286890daa0b6c4ae84b508de11cc5f2c0cd17b30f14070849892bb15040f1808100b6036425080b70dce1d9439c871912ba2f2e31c85c9179632e481a8f8d18e12f2e2508bc780b610ec20e495d8102150406c81e300b6128405b86e70eca1ce437287690e461c0437187670e8e1b3405f84b9197210ec47882b10de2064c499c011083123c602d88f08de306ac345868905861bc404d80a1009e123a378c4a10d161a2424a8bcb011228642b984ce8dab15040f180810a861c9411fc23f1f9d150e64284a114fe0b040b982330de10c560c7818d03220c542a186d505ee2f1c65446d5981201cc5e38ca9072e0e645c18c3f1e92325a2a1c6d501021a144ae84b508e60ed449982d705ee150c15949338d12257434284b508de1a2c23983c50932008c499495d8daa150418a8191031a01cc5fa8ca705ee0e5c1cc8b83187a3d2464a46d58a821a141bb86d50042008c06180c50582257218ac191031e0c545e38f8f19512f56040849d17aa321c16c8f6a97ab0c0c15e4bc781020ddc6438a7f05e21c941608c73198e08cc12182df18b200cc02d80d9093a3c9405b85c90dca18e43b484b90d7a3f6c65e431580ca1b545e382b305ee01cc1cb8541113e12d406683150c692f4e1a785e2978f150403286d50d0a227c25a8473076a2f1c16b8626978f1a242a0889f0d0a12d4237868b08e60f1424c8065126701cc0bb489f994e0d2464a46d58a82063c04083770daa062453f82f1058208cc378872585e20b040148685096a11ca378c05b197231c425c80d909420b7c31c86df8b923c9236ac377031e08fe2558541010201cc34586850d1208fc0b9c05b190a29fc17880d902e508fe25a846f08e60ed41e28499047e189e040854381b210ec7ad423f85ae05de07080cc82e70b0421d8c7104860b7c62b8143816e00cc625407381b205dc36f80c9018e1a140a18073183e3b8c81a906080e7050c36f817714fe3dc40ea80c9018e016c0b9807303da07bc0f88c03047e02dc37286e90ed21d7c38087230e861d5c2a190350d0a150c7718627071e227c077819906ee0de46548ca70bfe117c80c8b408d371a6c328438f981e0e3c657462798fe3f3c64390471915150e6028c83194a0e3e077816b86ee0662039c17302861b7c0bb8a7f1ee2075406480c700b61a140b581fd03f6300c039838f0de23b8c2a186d50e021da437280b719363fc41bb8a2b144a2f4c3138c448dab06540cb80ef06ee30022a1c0c7019205dc0a181fd18061b7c53f8f7103aa016c3928beb016d0e3e039816b03fa05cc0a1868503560e3c2a186d51dc63fc41bb8a2b144a189c49946d5894633122a1c1ab071e01cc06380c902ee050c0b581fd180607ec0b986df14fe3dc40ea80bb00b61a1405b86e30dca1d9c3b486cd0e021c8c3a185430daa3b8c44f80ef03320ddc61b8ca71ef6)) (q (ReplayFast.packedGroup 6 0x1ce437287690e461c0422b8c4a8a87050c2a18451177a315c392849f195f128c51b4c5788a2127c7e74bbd8d0a12cc23980291e2e1a1403984b30b12162c23983c5076a11bc23a84511f9e320462584371d89150e0a18543177a142c7ba4bbd995e0b8c0f081430102016c05b86e70eca1ce45de8a7f190a314462ac50b19052ef665782e303c2050c0c58f0e8e533f8460346eb8a1631b211fc0b70dce1d9439c87288317020402d80b702860b948028453057a0b0416182330316142c65c86e50ed21af437187670db2020402d8c55179200cc11f418b8102016c05b86e50ed21af437187670db22ef401986eb18e22efc1de818a8dd7016c3754bbd8dca1da435e86e30ece1b64040805b18ae2ef41de802f0317062c0454f0f85c602040f0805b016e1b9c3b28739190a318476f8c830a2a413276fc05b1f1532be0a185430706197c6458ccb14fe32bc7ba851506b132be6458a7f07063c440f0808100b602dc37387650e72314466285151fc2303a628c3bd189710ec02d84188ec31b9c3b28719191629fc63d83831e22016c794823504fd150e0f0808100e61a1425d85890b16150c53f82f5206a18d46418a510c761d846448735087a1d9c61cc74709a9294624f849d19711d8602d81730e530ef421d84188a8712ec159c65b05d618e4158c50b0bc5062607380cc82871a140a1818905623b8c65e82b301b2174c65485430a7f334429f82dd095a020402d82390dd7175479245d381b202040f083770d0a3b8c2e98cd1197a12b416e805b016e1b8c3b386e70eca1ce437287690e461d1c37588f10b96333a375c2dd0d0a0ed40098471056e11d476f861d09a10ace0a1818919a21a141588ee3197a12b40408c8714fe31cc17085d501b20acc65481e10ba61a147718f991979174e3428ee3087632f2158c0d9056117462ea8a4088a70b9480542b18312331c1588453195114fe82a8c7288a7062415ac07305d20ad41cb42b38102016c53f82ef18e60b04170823304fe1c743ac86eb0a8602da158c14303123344254808100b6078417180b70dca1da439182b114fe30e464342b18286062466884a90102078402d82e3016e1b943b4872318e60ac464385ff06ee08e415b42b18312050c66884a90102078402d82e3016e1b943b486bd0dc61d9c36c81890102016c172900b057a0b045e682c3046600bc11fcec70116114c0c5c18b0029062606c8143204602040f18189047e0acc1588c5f05ba016c05b86e70eca1ce437187670e8e0b9c29f86851dc61a2c3438f2f149a3d6c1c8c05b0d0a10ec5e3861b072114fe04081e305ba14fc0c6837905ce016c05b86e30ece1c1c3428ee300e63c3c62885d30ba219421c8c4d108ea10641da84708563078c040837701b20b6c811805b016e1bac3ac87610d0a3b8c343868907221a8452682b10c36190c52842b18c5218ec1584391a046016c05b86e90ebe1ca437387650e721b8c3b387470d0a3b8c6628c4b0721314621d8f98856703640a1823f031231446578685019611cc1e283b505ae408c0f1808100b602dc37387650e720ba40a18c5f00b60acc633903f194132be34280cb08e60f141da82d71dc6408c0f1808100b60ddc7db865b0bce32bc3508a47149a186c17f8a50995f1b9c3b287392046016c8218cc498a303640a190230102078c0c48caf18be0b7402d80b70dce1d9439c86e30ece1d1c342823f1dc6196c2f3868b0d0e3cbc6288a47149a186c7a38f5b994a3c7c61d859b20893d1e21d85d5204a319c78f8c2e98a302040f182dd00b602dc0c68c511e253cbe3428ee300e6312c78acca5072e0e846484c518dc61d9c383807318a23c3e6528f0f1e3e163461d4f1380e632d665a8c6698a31b9c3b2873918a13c3e65283971e3e0e641088c3a995f050c11f818903c602041bb8caf0d4229343428ee30cb6179c523861b1fca2942657c0d918f60b6c3428ee30cb6179c811805b016e1b8c37387670eca1d1c39c86851dc633148118caf1897016c21d8c4a995f291c2e78cd498971a142b98419099e0ed423a847083131a1411f8ee30cba06246258a7f18fe0d3c28b4c4b98960b9462581430312317c11f807301b232bc78882e1196b0e5c1d08c64995f1a14160802908e211d415e82c31dc6408c0f1808100b602dc37187670db232d24a1c61d0c3e3e8c0c6894298bf3c0c6574c4b8312050c81181e30102016c6458c6118fe0b8406c8f9d0dee3dfc5fd834918f9062662582e50311189e2ea8284831308fc3428c4b019611cc1da82d70c4e0622625c14301b2312c53f8c5f03113b7e3428ee30d0e1a2432182b098bf29fc811808103c6016c81680b70dce1d9439c8c8b178e172c6444c4b82860e0c7888685047e3b8c81181e30102016c05b86e30ece1b646258c5f057a0b04161802908e211d465ad00b196a3b1e017808e996b2efc5e4843b193717547cc4c5f8286408c04081e307063c4402d80b70dce1d9439c818918c231462ea8bc698970204039868519160af416082c30052090c2388c5f08ea3b1c019808f17a12fd62e68cc897d70eac64a4bcb8b963322158ca4d0cb6294430d85df148d08fe0a185412046078c040805b01b208fc16b80b70dd21d7c39482e5190a0ac41748ca6856315041588cca847f150406c81431996408c0f1808100e6016c11f8315190a) (q (ReplayFast.packedGroup 6 0x1d0c38081e1093602fc0a18081146e1d8422c837708ea11dc23c8197196e2f440d58a89809e0272526c6e30ece1b347974a498756089a521c0cb02861a1432d8cbd198a179c3508a2b16822cec1bb861b190640a45a24a1983c2126c0658081096a12e465c8c6d05be02dc37186e50ece1da436c87010e461d0c39f8459000e115c509cc8308a60af45e482c3011d1cfe16f80bf010211d423b847919662f24229804f190640e404f41738102016c20b849f087605cc1dd8f11142632a40f1873e9427105c0b983bb1e2210ec24f808100b6078439fc0b70dce1d9439c823e8e531a1c345859b02861a146688c450ec21634820423f882e106420e83b5077a11a47da8cca82e710ec24f808100b605cc6548c6703c608fc62f8f110baa413a11fc49f0286020402d84b5194e0ef411f86d50b9e32b211fc7370e721da43b287430dce116405b847905b22f142298c7e82e7127c20b808100b607840b98f11097a02dc37387650e721b943b487010dc61d9c3a386cd03c202fc21d849f02860204039805b0d0a106420e83b5000e0044238806f0332065423a815b06ee06ac26787610b1608142ea8229185d05ce25a81e1019610ec24f808100b608f405b82db05be05cc63083bd08a60af420c8bbf05861cfc23c8a891d8d08f602d86e50dce1da43b287010e7210640c5c1e10286020400883bd03320ddc0b9414381b208f40c58143047e284c50c8c5f094629fc04087291e3e0d3c368850b1906301416e8fe0943301cc17a8bbd1e29284e0a180730e52284632f82e9072e0e84503c50d06a91ca611f8143047a3d02390c2f71fbd1c5605b86e30dce1d9c3b286cd0e723ca420c454385ea150a368c18703ae3eec1a78c36847f08fc17380730d0a050c0c585891eee29fc2c5823d0102016c24f843b0a86317c3688ca7190a3c7c16e8c3d069e075c39446d1847a016c0c581430d0a01cc2c4858b047e0b9c21d854318be127c04083bd08321cd439c87670eca1d1c37384cf08f2115436880b7031e148450346d194fe0b745e080e109ad150e24f86350c7218ec2e486d088d31a14239423f847a105c0c583bb18be12b4342814300e616242c5808100b610ec11f84690a8617543908c6705ba3c7c05b81d7185d150e02d818b02861a1403985890b1608f420b83bb18be10ec11f8469095a196c2f380810a861c52390c4170d0a3ed42ea847318c200a478b4715895a3e8c368c41d1d861352234c4ad082e1a1437186e70ece1d943a38739099e106420e8475076a11a47da423f887608f420b818b0776317c256865b0bce1a140a180730b12162c040805b077a106439a87390ece1d943a386e709aa133c22a823f0a87063c05b82d705c23c4a11fc63b149a187c2a1418b80e6032c11e8143096e062c78a41918a86293430f8a48831708f40a184b30da2062c5f28ca68317064411e81430976317c0c584b70d0e1a242ff8a4d047e290430f8643149108fe32d85de83231b440a184b3019608f4039818d032208fc65383971e3e0d3c1cc8c3d1706301a11fc49b010208f40a184bb18be062c16e805b031e08fa368c23d0286062c25980cb00e61b4438a8ca7072e0e8464a4715828612ec25b865b0bce08f462f80cb00e617fc52085d519691b4611e81430976317c0c582dd0936032c040805b031e02dc37387650e323f3478945439f46290a0c5c23d031629fc78d8c7e831708f40a184bb18be12cc25b849b01960204039805b0cb6179c2a187150da2062c2298c7f18c23c7c1708edf1fa21b2a0c5c23d178a062c78f81d717751b463458689010e11e424a86d08e2b32147da8ca7057a3e8c1cb830b14851b465098a190c4628422a1c23d0936032c0408073031e063436885430316114c63f8397074231f20c5c23d028612ec62f84b309362f040c58bbe8da308f40a184bb18be12cc24d8c8518e2062e170818a8a8700bc1de8479011a1b743b28739189508f606c823c89af019c17380cc8777196c62b423d828601cc342854305b60ddc11e84b30b123dcc7be8f770d0a050c2598473078a3b8c65980730b12162c1da846f08ea11442b8808118da32bc30c8239006a016c22080710d9a1b3c36887670ed21d9438a87210e5e1d2c14082b707d2135c2d185e9077532be2288cae9efb127c7b94f7b8882133a7bbc68508e60f14011846f0d120b9c06680e104613dce11e8685028612cc2398ee3076a150c16d808103c2016c05b86e70eca1ce462586eb9e8e1434602423d828608f424f86eb1ed52ef617a90348dd7127411ec54305b607840a1808100b602dc37287690e462ef4375823d1ed7142c65c46eb977a150c16d808103c2016c05b86e30ece1d1c0a18bcb1e3a1bac7adc68500e616242c58cc09e3b142c6624cc185ce40d431a863b09aa111466046eb8286150c16d808103c2016c05b86e70eca1c6478e86ea9e8f07840408fe0979712dc25d8cc4977b150c16d808103c2016c05b86e50ed21c8c5de823d087602040f0805b016e1b9c3b287390dc61d9c3668f2f179623c2797c05b1e53001c038423d86ee0b6c040823c9e1f01340514bbd8a860b6c04081e100b602dc37187670e8e050c03986851e1e0b9c5de8ccb097618d42c4863b0b164122787c4170286196c5de8ccb0976315e1758fde977b150c16d808103c2016c05b86e70eca) (ReplayFast.packedGroup 6 0x289481d8b40847b05cc53f80f1176e020402d80b70dd21d7c3ab819702861a14343868908ae15ec11e8377144a28ac30e8643144d08f664384b71905065e0b9819703c208f20cbc17314fe03c45db81430102016c05b81970dca1da43a186271952317c2598ca7077a2f22313c17314fe03c45db808100b602dc37287690e021b8c3b386cd032e10ec0a1862706ee066400180708c4f29fc64384b30c031b9c3b2873914fe3144642419781e205cc0cb823d852e32320cbc08100b602dc37287690e021b8c3b386cd082e15c425e843b02861a1411e83771456417c4ff819703321a8465b81ab01d2000c07683c500de2fb4238815b00a60fe409c423d8dd21d7c3ab81430af61d82078c17314fe050c040805b0d0a12ec25a84b9071608f46528c83197a32e41bb82db144a28ac05b86010d3e1b943b4870101e206621c5c1e103c632a211ec08100b608f405b838b0c4e0b6c646462782e629fc1c58c7c85671a2c34382010b1a166c159423d871612d421d823d19190e2e14b8172856b30dc16d8c3085671a145108b2d164e0abc1c58c7e83171b9c3b287390dca1da438086d511e2062c653417380e605cc159849f14220c52159c2b302e60ba403983971e3e050c34586850d0e28442cd82b5185e31cc2c68b2d164e1bc431a8b290c3a3c0a15acf1f06f20ba4039839707060ad462f83110c690ace0b98f1f0c4e0acc0eb83790a1630ea159c62702e60acc78182e900e60e5c1d08c6505d201cc1cb83a1056a142c64842b58dd63c7c34586870b361b7c15a46eb80e60ba41cb83a11e3e30d236fc08100b60b840a186850b1a2cb459386230509189e0b9807305d20e5c1d08f1f0c4e075c61a4627856605cc78182e900e60e5c1d08c650102016c1708626856705cc78f84bb06f212e41748073072e0e841598c9086f3078c0eb8c3e856705cc1748073072e0e8463284bb02e60ba403983970742325c0b984b505d201cc1cb83a101020acc16c86df192a0ef41bc86d48dbf17242e7863106160af4644437985d201cc1cb83a10286020439b87690e86116423c8c7d08a62f0a159c43b00b602dc37186e70ece1d943a387390e320acc4788013050d0ace78f82e90b92173c3188ec1188508fe1bb8a2502ef28ac079c1990c021a7c078c0f301e219420b9c17306f205dc6338173028601cc34286df0b120acc2c58c5f1e821a1432d8417087608fc2ea85e70e6a2cec59a87670c3a30e236fc143010212dc25d84b3194a317c65385d5077a1b545e48737077f1da43a1417782e605dc1bcc49b093e128c24e82b3146d05de0b9817705663c442858378871f0b940664379856602040f0805b016e1b9c3b287390dd608fe02d843b047d05de0f081730102016c25b84bb09663c4405b86e70eca1ce40bb8c6d18a231c20bbc08103c2016c05b86e50ed21d0c39186e30ece1b6425984b70196050c0bb843b179632e439f845d08b217fc0038a1282ef02040f0805b016e1b943b487430e461b8c3b386cd097612dc259814302ee32e439f8f2f08b105de04081e100b602dc37387650e721b943b48701028605dc1bb8933033105de04081e100b602dc64d876082e7050c040805b0d0a05cc1bc831502ee32a46338ca503c601a47718ca7071e3c4462f80b70dc61b943b387690d9a1d0c5e483b500263cbc21886de871f01cc17586350c720c342e48cad18fe111416c869a862b1a14250849d1f0105de0f0837902e6050c040807300b61a140bb8f11016e1ba43af8757077e01a418a8c7318f61a84515857906ee16346308c2f05ca062218ac6851dc602040f0805b016e1b943b4874302860c544148a4306ee28ac50c81e10102050c37287690e02143c1c74a438dd21d7c3ab86e50ed21d0c0f0814301022bbc3b04829886201a404081e100b60ed400986df8dbe10ba18ac6851dc61b943b487430e021b8c3b386cd03c2050c040805b149a0c541bb8a2b032e06640d5800300de056c4148a1988be2efa414c0730e5220a464f43158d0a3b8c03486e90ebe1d5c37287690e8607840a1808100e61d8452186a10af22af450c82e5062a0c3422c84c9168928667e78459088e11dc640482981ce29221dfc6850cb632f466285e70d422cec5158b411052186c1bb8b4519060b941864177828601cc34283bb05d618d431c80691dc618ec2e4830d077e05dc63b8c61088a0ddc21489fe82ef07840a1808100e6016c16f80b70dca1da43a1869b088a332422c847902ee2f3a34dc05b016e1b8c3b386cd00e2001479243bf83c2020402d800700220efc6398c77088a318434d82db016d0c3618682bc8d37050c040807300b61b8c37287670ed21b343a3870100de1354812819502b6162c61781ab0783039c11443bf80260784040805b05be3c921bcc1730286020402d86850196126c50c8ca9194a078c77184b9194e3c4462f80b70dc61b943b387690db21c043a18bc9000e00441df83c103322f4463f83790bfe1a6c5a04bd188a60af45e282c308f2023a5e4c45f08b231fc23c845317892efe3508cc695df1a2c342868914861a842bc84c508b22bbc7e784530929290e6638c8708b2114c23c8bcc943305cc02d81431432126c04081e11e2202dc22b8a430dd21d7c3ab81e109363d1c2bd850f1811115e37287690e461c040f08081146e1d8422b86e50ed2))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c039805b0d0a150c79181a908ae03a407b82e50a7e15ec2ff8c71180e2fa411c815f02921be43af871b17ea0a1a2bdcf23190a2fec0f2857a8a7f016c6078c8b18f60794798853e8af71a1403981a901ee03a479180f1054e016c04284a90bfe2f745fd815f028a1be43af86e9016e035c0688c311e862f022a1c0f100e6307c1c8806905ca0af418280cc832f050c788818b01e201cc02d8685032e11442398029004e0ed47848c27182a3ecc256841f0e7a1d6438e8f1701e2016c7c68c16832f050c788865f032e105c7ba80f100b6309c60a8c21072217541de9005083e304c39e82350eb21c7414044578d161a14300439181e2416215acbfb170630c20cbcf2306b1062e0a180f10316115c11e82b514fe40b40cb8390856b03c40c58457047a050c78882b488af032c07882a71796142c25984570bfe32e215ac0d90936032c039805b0d0a0e4479181a9004a03a407b82c1056a11447718fcf180a2f9c041815f1e890ad624d80f1054e016c15a8083016e1b9c3b286f70a7e17fc2bd8c068a7f016c6078fc717d90ad624d80cb00b601ac15a8085016e3de47e4439181b2126c06580f1054e016c3428c1f184e3b8c7f18c21200a114c15e808518262ee416180b7006611e47d4808e8317050c7fc818a862b3c8c439418b81b2126c07882a700b6309c171818b14fe3dc47f184b3047a02dc37186e70ece1d943a387390721062e0788c2705c610ec06c849b054e30542ea83151fc612cc0c5431581e2016c22986bb1771062e0788c27182a175420b865b0bce0b8c06c849b00b608f461186a110a202dc37387650e722f1a0a1c0f100e61a2c34282eb01b2062c60d8f510352007c07b853f01e2262460d868500e606a407b8be302be3fb402d849b096a12e46538ca5077a050a0c5c18b0ba6150c1dd86270a160c522a1c2eb0a8618d2313c2eb031618d431c85c901b203c4039805b0cbe0eec034850b061a08f41ac8f23182a0b7c82545d385d618d420b83bb0a8701cc18984d68317062c07884bb047a12e424d80d905d6016c22b808305b602dc37187670d9a174a0c5c0f1097612e425a865d0316308479185168317150c0c581979e46197c14b83528317150c53f80f1097608f424d80bf01b20bac60b82db032e062c23a847708f2172460e8bb90c62013c183809e8a8703c425d823d096a126c06c82eb00e61a143138c71056a308416f80830a85189e07884bb047a126c17580730d0a189c0d4802505821a7c16d86cb85be318234fc3bd010a10ec06c805b1eb1189e07884bb047a126c06c8c1505be062c2e78c248c033d440d4801f01ee14fe29f80cc8ba703c4039805b0d0a307c79181a9180a03dc5f3803102be01b22bdcfc717d1150e79181a9180e03a4360453f81c2039c0e941438876050c037445f9eba1b32159c0f100e61a1460d82b318fd115e07880730d0a307c1598c82856b03c4039868518423214159cf87035108f60f281e918123c8c6114197810a10ec02d818b016e172437186310ece18ec44f418b80b6021436586d481e30364078418998ce317c342865b0bce32942ea8b3482e71a145a28b3d0c462cda0a1c6cd0ece1cd420c40f180e605cc078849b0d0a127c251849d062a28dc2c48bbd1eee32e2078c17305ce019c03980f1028607840c486d08287050c0b9807305ce0d3c1cb83471e3e0e0c0788a7f047a317c0b5c6f10c69050e078817305ce020402d816b180602dc37187670e8e062c0cb81431e8232a20a1ca7f028601cc34282b30b123c747bb8c5506ee28942ff8f6a85671a1465e8c8719a23b8c1bb8bf9198d065e5de8f5b1979062e040805b01e205cc173816b180602dc37287690e861b8c3b3874714fe050c342818b032e31fc62f8ca51dc6115c653418b81e205cc173806700e62ef4660858d031230ea0b5c0f102e629fc0a1808100e6016c342843b03160acc5db80b70dca1da43a1816b18fe317c654845f0b123ddc653416b8dce1d9439c86e50ed21d0c380817314fe050c040807300b61a1415a85891eee1064300801102d50ad60a1808119a2321c2e9845f198d0ace21d841702e60b9c53f82b5056632a215ac43b00e6016c34285890b16150a159c14300d61a14643895d06ee14fc663418b81e205cc53f81430102016c342818b176e02dc37287690e86065c63f8c5f08be418c653419781e205cc173806700e60624374875f0eae15c40b98a7f02861a1439486a1145615e41bb858d1861062e21d80f102e60b9c53f806702860204039805b0c6a18ec0c58197031230da0cbc57105661bca0c5c17305ce03c431c85c90c6a18ec53f806700e6062421d84170286020402d806b0d0a065c15a8c31016e0ddc0c5853f93fe11bc23981ff87de113a0cbcc0d204903c60b98a7f01e20e0c78f83470da20d3c0cb81ff1e0608f6040805b18fa0b7405b86e70eca1bdc5ff8ffd02c230d20ffc4b91921065e0788173069e0e0c78f86d114fe020402d843b032e3c0c82e823d096607fc16e80b70dce1d9439c86f70a7d117e1de845e8a7f106400883bd029a301a0ffc173068e07fa11ec53f190d065e32e80f102e60d3c20b84bb0a2d03c60cb80f103c20e2c25b8ca481e3065c0b98a7f01e22edc0a1808100b61a1405b86e50ed21d0c11e8c7f194a317c77184b7194e32a422bc5ff1792) (ReplayFast.packedGroup 6 0x22c1aa81f9072e3c7c345865b0286073c05b82a702d6145415485e71e060c443428173032206344a68943129105ae15382e903f20e5c17486850cb60c4414e816b0bc23c0c140854102e72d040b982f38c3e2cd2140cc73190e2f3462c8ccf05b20b142e68fae8287197c1aa8143011e07e47b340b7811e197c04583551e3e1a2c342865b0d12073c05b85150552179c78190590bfe31846188bc1190606bc2ea892d08aa125448e40b78d16023c78f82e90cbe022c1aa81f9072e1a1c34480b71822308c60b8bb9092a166c2c68479141e0ab41818968816f023c78f8379050e039432f808b06aa07e47a782e9010a033424d8281185e30fc6188bbb00be0b642a085ff061212e41798c3b016e11e41de86ed08b21cac3a24281811e0ba432f808b06aa07e41cb86850cb60e2c188816b0bc23c0c0b9861d05010e2e1748f1f06f20e5c2a08c73179a017c0698bd4850f0ad4045c2a10116023c17483a1072e07f41c180730d0a3aec1cd8a6c81170e2c04782e907420e5c0fe8f1f06923eec0428287200a114c79082c3054201cc5c68b8f1d762e4c5c480ef007206bc069808b032a1b641ddc7670dfd0a1e0478f1f06923eec1508073172e2e6416c85ff050e2ec21c5c08f069201cc1508b8a862b03ac0ae8144811f01cc047829705322e72047c315011d0ad60398b9c850f021402f807305d60ad424e80b70dce1d9438c838b050e08cc11c82c117310e2e17580730b9218e425c8bad0b9e2e92047c08f05320e2a1c8c1ed01990e2e039829717390c360a7810485e7036c06a8bba855f17240638630850b12dc2f342818c362cea108c58d042108fe02f8280847b07ec1ac418980c606220c7c6e9016d0626292852100f9050e02180dd0d161a247d2809f1f421134247408f8cbe023c1ac40f180be0a12047c159011e01cc7f7408f811e01cc11e408f8102062407882e5057a0b0c229900503c2050c0398ba700e62ec42548b9700be023a0c4c0730312050c5c6418981e2063c25c8073031208f60a18b9e831f0b941608021061a18d20c4c081047a03c417282bd0586114c8028f9314a2050c0398ba7011f01cc5cb8b9317120b7c01c847901aa402404740f18cb603c411e905903c2077c1c58ca718ce31fc62f8c010a2a17fc2f38ca5031217540c78a40847b0abc60d81e5047a08fc5f742af83c2077c1c58c01047f145415440f181e221ca079c4b9019903c615780f101e64162104c2fd019905de17f80cc81e703cc0a1c65f041103ce03986850cb62e5c5cf8ba717620ddc2ff8a251d7614542f385d1174903c603282eb01e2039c06680f101ce0bac039865b097203cc5c6823f028503ce25d80f101ce01cc0bb80f31752050c1d58c9682ef039c0398ba717d6050e0b7822f1dae14847d040f389723e4c24d80f101ce0bac15781431ee2196c2a080f30ed21b9439b8753016e05dc0b785770b1608bc11fc3110bc618c2104c2a106a105de2a084b91f26126c0398ba5077a0bcc2bb40f38a8212e424d874301e605dc65283bd08b211e423b8bc51942010c76641778e021504342823e81e71c8c380854100e61a145cb8b9f04720ddc0bb82b681e30bac032814300e603cc5c68c1101ca036c07880cc81e703cc28783ba832f039406640f3855e050c7b8849b097612e40788197041203cc06d8c3e8413036c61e40f386ee0ad47c986870d16166c342854101e628843b4873702e222541048c3b077a0bce2668418832f036c61b40f38e461c042a0868506ee28ac0cb80f3056d0ad603980db171d0abe0398b99054231f20a1c14305b60b6463341438d9631fa078c4b91f2612ec24d8f71016e03c424d84b91f2602dc37387650e320bac0a188991829050e32f8351093612e47c980b70dce1d9438c86e50ed21c0425d807302860ddc0cb82a104fe2e5a0cbc00f04720664638854118e505ae7f98630828701cc1508b9e81e31ba43af87570936321460b8c87186215042c6857680e701cc0a1816b032e0bcc1cb8399069e03c478f8fbb055e12cc22b40f18a7e050c0cb807305e60d3c1cb839914fe3c7c22b80f1055e12ec78140f182d603c41538fd10bfe3f4a157c68500e606a40748f5103563c8c0b582af1706079c61f42af97e2077460442a989760eea0b5c14302d603640cb807305e60d3c1cb839914fe1a1478f853f1ea206a42a18457035603a425a82b505ba3c0a0b5c0d90286065c179834f068e29fc2bd868502d601cc0d480e91ea206ac0a18fd5072e0e6407882a700d61a2c3438f1f08ae2dbc78282b503a60b7415782a91e0621bc25d80990616166c449889b0992225a0b5c14300e60e5c1c8816b0cba255a2bdc1970a7e150e3428073035203a47a881ab02863f54179834f072e0e6453f806700b63c7c22b8b6f056a02fc24d80831ea602dc5eb80311e9514fe0a18197068e03c460c42b39e463fec1d08354832f050c07880730cbe0ba41cb83a113060d520c5c4730966145a0a1c0f1054e01cc02d86850286062c60d898918be06a47f6802701ee2f8c0af819701060b742ff8ca71dc611cc652849b09660364654843b03ce28ea0cbc18b05660b9463f418b828601cc34586850d12062c0cb8a7f05ce115c1c8846f08e62f6426b4197831603c40398685032e14fc7718473183e009c0d4453f832e050c788818b01e2)) (q (ReplayFast.packedGroup 6 0x1a5c638c1cf039a012c04f4c6d8b4a16fa5e7c5c10b7e01545e74bcb97960cc2633c61d1e5531862b9854498b3186c2d1860298af0fc4200802a98ab013c0514c519a22397c21b8e609897396c73185ff1cd1255e4ab8070988b198428b4c438d5e189a61fc3e10b6d30f63058698987715bc24a4c399b5606bc6a04c378b4216e261ac4550c0530c626c811109e929462528a50985f16943334c258b460ab43024c238cde1a6260ec4e70ab1306e10d83b298331a440e74c138c463c2a608c2ad06f5303e23684730ac20882606c2df03d23e6a604c0e1059e027a603c0e717c530162b384830d31300e07382cd83e20332121c2cd04853006023807c97ff17e42fa8ad297f717bc2f985eb15952fe630f8ade97eb16842dd4a37946e10625f8c49f0876290c20e4bef805e11e40464bed80a204f25f5c4d91d651cce39986dc97d312dc0664be7820606a25f2c6bb0d9d2f8e0f780cc97bb01747a24ba580aa00aa5cec237058a3f9a428c0e302fe01f2426c4ad0b96106a424c4b117b9211e32286a2907b1464290840c90670b4c411c0e1013d20562b7809903a51e6e25d8ebe8f07167c2dc414181ee068209dc141003204ea29bc61d0d4906e603f88230f3602040db81b9173a213429b8833040a211a29bc8230f362e74426852f0a6e20540878782904720f44118b9d109a2e942918832908f14ac3c1483d8ac61a1442880850106211c41e8bb7109120f65ce884d0cd21aac41e869897bb0f2c2174bdb8d561a625ecc07f01062f5e12c82ca97ab19342dd4415810a01fc23f440b8816007420a4bd1809e12145e7c3c508192f362b9858e979719342db4bc989c2140a1bfc38706fd2f1e03f808305912f1604c84989787100c2814bc182aa145a5dfc6b10d312ef633085c10b7e01541e3840c9777100c2e24bb982aa0d4a5dbc61d0c0d2ec635a822307652eb618c83309753093c1288666974f16a40154ba590a2020404285498ae615225d0c081010a2cd25cfc64f07012e764288b998ce219f25cbc2ef072d2e4e2b0866b05512e3e3598698971b13d4323867c8e3b16a438e422189ce155210bc221042e03325c5c11303712e26138833a97070e0c1ce4b6f82fa0732121c24305752d16042808316752d06040807f040e06da41ec0850106182c41e8847167716843044b3589b2152a593c05f0e7a3e5c7968f9b001608fa254c08509521ba2577c0df01992af62378473078a08c2536c6db0e6d29461de843d149b106c521c45f00e129067b686d8947715a40e94a3788be01ba515c55d0ace068c00c809c944b010c04e4a218b0a139c2a94a1983e603f40d044978c2a125a509c0bf017a18d2508c5090aa5283e0f2814493ff07b41d2822e8bb3176433349898b5e199a4c1c3ab01ce3dbc0e1804b05a60b4404e88730ad619b44a449698ada1a624aec3cf079a199a4abcf37047d2536394840c92930ec434c41678386059a4a1c069019924ce191833a925b112c03e491d805e110423e806f11e33ffc046416782ce089a44fc3031fad0e46032839091330344017806c912b15ac34c419386ee07840c9489383fa1da2439c139028203e419d486f876e1062414c05508191c26107808d0db61c223b4c2f71da51d9e7e2820e8ecb0c6c1bd476388fa02323b0c1451db61afa3afc3c308191d76014840e8eb71ba47aa47598dd2227a3abc11f04c200aa3a7c145202606523a2cfc300e11d0e25c8741878610ba39fc5cf0e730edc20d44dd87f6184426e85be8e6b3f0c62447339f8601b2397c3c308211cae03686cd1eda051a394c3c9078e199a391cf6d02891c762d3802a8e372a5c0a647198e363b6c0a647139f2a106a386c0ef02991c0602f8f248d8f018436346ff83b23d9237cc0d91ef51bde25090248de30b7c7a3431583b20c520a3c1d9028d1bb603f8ec680e3016c038406d80b601b2037c05b00dd064e040819284ff017c13f409180fe02420cac0810329066604081988837018420d445b810a116a20cc0610831107e030841e883b018420e428380be0a0a0a6c05d0299052602e8148829701740a5414580ba051222cc08508b11176042845c811b01fc04642b781060ada35ec7650d791bae3b287128dd31d9c5ed46b98ece1ae2373c7670e811b9639587628dc71cac3ae46df8e561d6a368c72b0e9d1b2e39587328d931d7c38646bb8ed21aea362c7690e5d005636480148d871b1400a46bf8d86005235ec6bf00291aee35e80148d731ae400a42a781ae016c153469f81de01747b1428783ae0a1a341c2e9152519760288ee48b8319ac2e0433f8cde0cfa1a0c66f0681155634285548aaf1a142ab45598d0a15622a9c6850aa510be034842e80fb018c03e45bf8cd616fa2e3c66b0b8d170e33585c28b8b19ac2e245038cda140a19ec66f06790d0e3378342867719bc19d46278cd21a0a2adc6850ab5022e228808a8c03012476645d380e62ea22e8c073174d15ee0398ba48a8701cc5d0453f80e62e6222bc073172d114e0398b92871701cc5c7437980e62e2a184c07317190ace0398bac8553184434c42a7a00601b2143c08101da06b40c942818d6e1a620c8c09f0ade07320b9c615091d05ae2cb81438b321a6205bc1f10b2a08a2045c08f0cbe0acc04782e90cbe022c1aa81f9072e02dc1818f20816f0a1c04782e90cbe) (ReplayFast.packedGroup 6 0x37dc03985711bf10eb61d68698906320c403480631c36339a721c6530dbe15da70dc72b00e615c42188023003e005c2808df702fa104409e83391bf31704622c06900ca3112395c72b08763b02395c06300d21caa6e3c0c50186008c2348f49011d34e611c8700999f096419a482d85b23eaa2e9c5670819164601180170cda19ac208407380e6018c2e984391a72371c41680730ba610e421885910b2610cc0318ccf1a5e37de2808e40999f018c1598cce8e9f007c00b866f0e9d333e0318bab0d311d3e336813c8ba303140338063004611a4045c08b0ba1174e039882d1b8e10c403480630046005c2bd8d211a6605f42c985d3087e395c69645d380e6018c0348d3480e711046e3807302fa01a421d84cc80e720b470d8dc71bf2164c039843100d2008c00b85d31cae1d3a2e9cdc7105a386c6fc85950b26333c2c885d30a32035c039843100d2019400f8017027a04e4337833903561a64720843b1bee39540ec8e9c9c83008c00b84110c221032667c073086201a401180171c82390c2808411081a05f46674e43887638c2720c43b1c8137e603984311bf210ec7214e578a021044667840c9c8701a401180171d3e3a3c7218501082210340be8599199f18446674df98ba601a4032801f002e035c21d8e9f1d1e37e4280817d03b204f409c83390356395c74ec7671e7d174e039843100d20194011801f002e056c2e985010822103409c866b0c223ad42cc85931d3a058421d8df89d3b10ec72145d380d2019421d8e9f1bee16542e9482d9d3a386c6e3843b198220e40318ebf105a3b7e2198d2e9d7f20e4218806319f220b46934e9d9d7e111475f8e9d1daf01a42208ea09d7f386c660883900d2018c4168d349d3b371c660843100d2018c67c872a9d0f19241984dc780d2018c4188ce799ce11146e34cb78ad6137c281482d8be620b2418c43b1d7d20b62fc8831196e20b2735c73b1f2e3b6c7cd80090289386e2c581c49a5716942e04ccf803e005c09e81390cde3ad2549c1d91e75202606080b91dad1de60178f4c8e9f3a1c21e8e8a838b01a4031874f038a1cae69084cd888a3a420e2c779088211143a784c1098a13342658431198201a4032872b02b6333c0e28cf91bee174e0b08e40838b174c66080c1017201a403380650046005c114822f037a07141d783a3101214ec33686991526103c6fb8e6b1d3a1bc470d48098cd61a64308860b1011333e3958779088a1d3c0348065199e057c6fd4ccf8e9e1de422280691b8d2a4e3068cce8e571de43a784cd1a562a4c222806900ca37ec6e38181006203ac3958e44952711146608a929787137c2b58bc29a6319c43514d2b8ef21114660817d152719fc3c347798e9e018c0348d331a621304266877902b605f40c08ce71a06018c034806519de076407580671a26030c0608bdd05be2a4c6954d3180c601a406280c1010a02046988cf70eff153c2c4477980d21d3c03180671a26019467784c1099a030405c87791a0608a411783a31a56079416f86f119ee06fc0de8cdf19ce01fc07586c08ef310c466080690e9e018c29d806519de131469a843f1a5a33e4673815d0f0e1de42fc84030efd2f1630a8bc48e9f132c3a784391982333e33f88568e9f10ec21c84c1098a10c466080c50182018c6678d271dbe14ec0ad874f0b113b7e21c843b00c6330421884331a5e33e46758ccf1d76031406080b90a3e3b7c359822f0b123a940ae874e9dbf018c21c843b086634bc27e84310f0a2eac2e986988f0b008c00b860d0c16103a3a7c4390876018c6608431086634bc67c8ceb1d762eac66785d3018202e43a78ea5030208a429d822f0f0a15b41d7869899f305f4280853a8e9f076429e80eb0e9e051467c86f50a9e0efc7698d369daf06041174ec7818a008c7634ed3877a1162766c4d909e5174e06280c100c61a142c485d29d8f18342364ec180d2018c69084391a4d3afe034806319d610e46734a4d802600145264ebb80d201940318cf1087233ba752c06900c6341421c8d029b4b182c2df47858efa1e14262860d0ef133160328063198933463668f5d083129b6536808c999f01a40318ccf1d4a11146994ccf887610e469c4ccb8c261a62664c11109f11e163be84cb0f09331e33a861f0d4533166628cc719ca0194031815d19d9331e0328cc500c633fa662ccc502c2058c6d24cc59b5e057c6eb47198e3208fa660c3691887030c060806700ca0d5c62183968f1f03ac5ee476d8f1e1db265ec5630d3132e6033806506460d5265bc06900ce32d62d285e299671b4c39d843b0832001c0374caf84920c1c15d46c78d8e08fa129c6610cca094a656c2e1047d1d1626787450e9532a602180dd00f9329e123842e994b12e42174ca1890a326e1e2846a992f03b40d88194992b15040cc470d83be1c32648c4e907a6199a4ddc0530a02104a490c1c1028124060f2814c918715842318a208e9f077c07781ad02ba1d3a431c20107391ece25a83d308d91dee3bd879710c604444904797821a044c461477b910a240408789ba8edb1db43bd81130edd1e3e3d9878f02221e5a3d9c10f021a1eca646c0890375322e33986789913137c3334c878d6a1a62642c5a10b6d320e2b4859a99030d7c77a4c7f89ce154c424851698c3318463ec64b0c0531ee78182f70c6131de1ba8c4298e7))) (q (q (ReplayFast.packedGroup 6 0x6c00e8043009a1bfc23680cb09620aec23f84158f7a1a5c34780810106182c20a87a11c0e39340df859b1c3e163441783e110211e8622787a10fee0f6c40947a184b21e823d3c807059701fc04182ca8f4b020404188e28dff00740258bc908e1190605e80bf057600a423642518ff61eec03f808304a20b2e42987a70c162f5c41f42518f761fec03f80830f52202c128864104aa0b2c3d24641810202140418e1103ee01fc6c8860b0f7a201c23a8e4b01c220cc73d8fa7002e010c73a8d1b088216d43fb844f05fe2fa2128c7fb100e0944142c0bd057909463dd87fb100e202c3d48d33010201fc0428d6f03ee092437f864105ca36846d182bb0b9a008412881b9050a0e3a699c7bd19e711d404f801b17b30b9415d480b8f761fec3de880708ea02940068001015e0204042807f010612cc236846f005200741e283d30796153c4058d691c1a383c04f80dd19e610cc03886cd1eba106c420c5a30c11202e040807f04920aec05e82f1013e35c46b68d670bcf17542f381b88f531ef4403847508ff1ea430b808500fe020c165847f0c1209541eb859d0b851e9640387a90c162d143d248078c26183c402cb4510811e9e429860f0f4d1e861f087a08ff71eec40287bd0ff6132441a47fb8f7620143de84c70a421fea402cbc7010a020c5a28bb70f5a184c42247bd810a020c3de860b0c221efe403880b176e20323dec7bd100a1834420883f010a020c5db88448f7b2f643df86150f791efe5a287a68f7b2d1440347bb9a661efc30587bd168a1eea699c08501061ef45db87c69a5f1a3c68cc3690c4d345652682829a27198c2f14d0d865e193c2794cf782c24072677c66506a9338679c806e8d8f29343634cdf897632c60fe8588995b014409f4a398bea17bc51c4c0587c22fd25fdc5f70be217ec5b44ad181c20b4418b4ac788760ce2512c80915ae186c56e48098c3e18745684785963a0f8457c477f8bd217dc2fa8ad48ee72b345fd8ac68ed3018c06e87688ed70374512472b89c21552384c1f7028118c62d6802a88b30ee423b845884930924776462f97520b020b3c1ed01be059a2e9c041087e16d41f4459189661dfa266c62f019618c2240c2cf185507161148c87044d05ae2ea8cac828715bc0e9405980b2133475d4059828610ec02c40c58ad6140a02cc0591a5d01ce0df809c80b332c40398023002e03140ae81c50efa20f42188073018a057465881c50efa174c06d81d9028610e421d85910e56018c23a816b19c212142468d3700b200f414d8d0c80b3050c1de8063087610e40338d1500e605741598cb10ed603ac3958059075a0a6c3b98d0d046a1afc76d8a0f073505ae01b8708818b050c21c843b086232c439580c502d63a942c880c10172018c01180171b8e08a42408785081a103c27e86990c26027c67047859b8e1644031856f0d321234670416b818a050c21c843b08621644658872b00c620246e38c0519c21e14246822302d530163958431028610e421d85911962018c0118017081e33846e380b9002e1e1404f82230c2605aa062c14319621cac06285191bee202621d8ea489030ebc40440c58862164421d8e41004603140438cdf08d2005c206848119de3a942cc8c0499df10c429d86810d31337e2188e410046005c20680c10172337c768856f04523a9266fc023002e10347208494996314940a1872b099a10e40c0852b1d4a071433f88389493195c28b46ff80fe02146c444cd8876050a260c0eb0289050e2608069099a13040a186fe8f0b030405c8017044e08a404e8597091a321a2c9c1e70289050e3c2859302851e161d5843100d21e1419cc44106711e1606180b90046005c3c283170c2a184c2074767853617020a1c3ab1012165c1d5806900c615ec0a1880882d705ac4044593886201a42c885928dff130437f8069088a391237fc1c50982111437f807301ae00c43b38a48838b162c0e24a4980d201946fd4a2b83b20a9a37fc4c100d201942228dfb0982111403480671cda01cc0d584c1088a28ac0d980691b3e030400f81a3098202e400b809d01362a1c1678445088201a46588cdf090a292472c8e77010a1bfa66fc4451dad32c603484a1093a2924242854f1d3d29260348ea2945706b40348e1c8dff0b6437f476783b21d9a37ec1d901ae1d9a2c9ccb1088632fa260c06900c601cc6908a491a0613042c5806300d2019467781d901d605740a28a970e161bf436f8ba30af6030405c801f002e036c10781ab036606b466f8cf7013a026c0d18a2b0c2a14f434c85931a6612842bb44c180c601a40328cef00e634845248d0303b203ac0ae8145152e1c2c06d81c5041e06ac0d984c119bd07162c681c48983018c03484c11c363462260c0db00c601a40328cef03b203ac0ae8145152e1c2c0338d130182007c04182d917ba130410781a1035a33da70dc0b9002e0b3c04d4df98366034c0464a49949237de1d5880894931664524856908621464697806300d22e8c2bd8df69493060406080b91491174e01180170aca174a6fbce410d311c260d98708906319842814073906201cc697c06900c634bc696843f1a6934be0318433087234ba673c06900ce178a3b3c1610ece01b2418c441087601cc0348339888a3a820bec60b18d901ce218872b106205f4280801f002e04f419c80230822) (ReplayFast.packedGroup 6 0x133a7bac3e107be2a8a54ec3e107be2a725aacb551eea2d827d1c18703993e8623b85b6908f211c3024f7d8d563df26b6c4291ad90f564ae8c9109d21ca42d583d492df25bc7cec1110f793e661c1839a9f2b095419d4f9382220cd27c8c3d70b753e3e30e8f8d8b421812079c06901e53e2e12c832e9f130a742274f8387c23212427c673109d3e0627486669eff082c2c74f7d86e2189a7bdcf4d009e07427bccc570b7d2dbe14985e2830306045b74f7788aa387a7bac61b16b13dce30f863e9ee304441984f6b89ce199a7b3c4b308d927264e38b9913913d961eb8ecc85170a2c2f14f6386ce3be27adc36517713d663058d2a9eab182c2e34f5384160e7a7a8c7050d7d3d3e08888b89e9b07340e880df013d3d2e26c8eaa9e93006c014840c985f19ac6174f4784e6171a579caf307b62b127a2c3f50b89304e5928b2118262c723bbc0590eed26a626484cb13513d0e2d1861b0c093d060318069089d3cee0e681d101be08ba79cc3c508d93cde22a8724957313242628ab89e630a3c2d285e099e718446794f2f8c9a0cba322c61d0c0619143524f298c7a1a8a630c08918c13c962d285c29e470f142384f1d88063c6e30885be9e2f15cc3534f158c1a2f6a763c2591d8d3c4e14c85e49e2316b43334f0980963c16070809a9d8f0ccc76385ba9e0716a413185c09d0f3a1c33e4eed8b5209942e04ee587ae2fd276bcb9915093b1e1eb81070a053b063d985e49d7f015402885029d7729a475acb9914cd3a965cc8b0e9d470f742db40938ade024a5eacbd5065d3a8602a84109d3f04445c64e9d971e180a747c0df013539ee087888e9cf3401c6fc4ba78b8e17042038ba69cef081c1cf4e75818e089a736c11110bd396612c88409caf1aac68c4caf995e0cca72ac3df09f13936100839e82ef0c4c0bb4e4b840e080c4414e418cee39024d3c9a717322692720c9dd1732276a714c6730cf9387e2d186230c0525065cc89409c3b12d40664e1b92522e644934e0f851e178a706c3d30b5d336e66d89e88f771eec27b4e0782262e326fdc3cb096211b26fcc4b50c711fd602c87f49bef17e433f4dc786c60d5a6e2c0590ffd1f7e02c87de9b83101424c4db9804a009c16080cb08e5346e06380c91a350bbe1778da183ea0e5a6cfc10712fd3656013801d027936460c381ce9b1f0fec1654d8d8cd21ab434c4d8989d200aa6c1c2230d6a320a6b6c28f0bc9359e1eb84f29a6f0f5c1654d33822625fa64ac3d31929346e160802908e533ce1fd8c6c93df2e644f74cdb973227aa659c1f301fa068a657c64f09e932561e285be991312d431a4c8187f6202a630c2070375309e2cf85e90b6d308626c84f695a718743118ad296ab18743118b54983f044c088886a982f13ac3334c1589d6055c28b4bdb8cd22f6a606c6b10b35301e01080c305812ffe063822e95b30e1c51e480990122b625f8c11309e92fa66de8dc50d4237025e2c3fb089d2e3e326833093ff253c0898b22923b187c785486183d6033242ec1130661214e088811310c121060898334907f0d941ab482f840e20461c3839c901709b42e3479580b21e52403c11309f12016105885c8ff703dc09f47f7840e2a52116c1eb04591ef627a87bb8c9e0cc2178c2f10c691ea62e88b8e8e8b03643a2475784de1d5a3d3c4b5181d1e8606c8cb28f3f017c606477b81b22fc23b1c0e713fd0bb61768cae8e4b187463046ff83c6325237bc66d19111bb62f58bfe8c8303543b145e785d2301a2c8c0d51239120606d86f688b3127422c447f83ee164220ac0e109010c5601b8df8859715bc5e242858bd21e0a128c05d062906e606886ec824f0204342808518423b8c60f8083182e29fc60a8725184e196c2f340af8d0a069c01381a5019211cc0fa808e8157049c64040798ff61eec3de8475059601e423f8613100901e6055807900fe020c0428d910c1e19ea03cc7bb0ff60b2c3de84750f4e01e423f40a588de11b427083c50a0501e63dd87fb0f4e02ac3de847500fe020c30580a5017e19042368029003a0f141e5827b1b1a363c6c1843300f20942052c7bb0ff61e9c05587bd08ea01fc04181b9014a02ac041807f01021eec3de84750ff61e9c05781b91ad23b1c237819d02ed06e60dc80cb057906e62368029057d02be0dc87bb015601fc04187bd08ea02bc00e80a508d902be055807f01061eec3fd87a70f7a11d414280a58962363c0528cdb0542362a052c0a5000210ec0578070850b01fc04180811ad2182c3dd869708de11b42a88029004e0f141e5827b1b1a363c6c1843304a2113c03d8d95026e16d46a285030ef509463fb82590f3d02be00680af19a106e63dd87fb0f4e092416587bd08ea094406582f108da0f2c0dc425184921ef423a82bb005211b425a84b10373021404185e5108206e206ec5d50d8d02ae3dd87fb04a20b2c3de847501ba201c23f80ab0d2e1a3c06f859b0596201c04280830c160a1473c8e290b1a2d1441740ab8596201c3de8475013e012c02180a10356029400080ab010202140418cf31cf2384468d8db9037e38a40b1806d0da61b242c6820e81bb1eec3fd825105961ef423a86970dfe02fc06e846f08da00a400e83c507a20f2c2aa88070c82028c0e0850308fe1eec3de84750146182c13d84148dff0b2c3de84750d2e1e9c7d380a1013e)) (q (ReplayFast.packedGroup 6 0x37460ed8dd088370ef4252841aa14b00bc03750a3811221d284fc019213d428604180811ad1427e013840ea13b06bc01c808c8dc31b2c37049358c2616fa488c93510ca082c488509b81c607b41174a7d808a04f249dc0e3045d245e00688a980261c02435c86b14fa22a4102891690d721ac49d820311bd21ae105820710d5426684890131df125b64b6896aa12f1694707c4291c1d425602a827aa127198c313868f0b81046e193802b02360cf2848c5ab0856178a847c1331de90f4e33085550ab20f4c7b3508d8d0a158c5ed47538aee06547b0875286b70d6c77a508b86b624ca844c1c70d311afe1dc80410d7d3da602d8f68a10f11dc2e9508583ce1302841c4a5077a1062840c0ed03ae06521d4c3a90d3141fe0f3814c9f8b2904128472b8abe1caa1c2c385073520fe12a82a28e2712b411a87129073019c032883e901f096414247f586360df23dcc0d7041a3f14037477da0fe1df428d87f48efb203c3dc8cc110721fd42948e9f0ef941fe1ae8cb8a0fb057c0ae8d049fab019c0328eed8cc60d525f2cbe500e11e8624f87a0892f026424b480b8c26202a5ddc61117751da60fe87689cd7158c7ea4a378c263bb2249c05d1cd51246249869709211c4e2ea871302d5051e220803500dd000e0b087a108763b6c0a38011000628da83dc0471de141e60298ee9027141de1368d2aa01f011403e50078b7e3c0c62b4df980a610323e5c10d06610bfe1758c02842f403c3214151818e032431a40c385fe15bc30580c30d620c443218619042e05443ef8dc500b2200c3e58671181b0e1c35242178c161ac4803864302fa37e424741518c160bfc2b780c30d620c4c803864320d63c0c1fa802b02a2160425c8c1482a3085c60680cc81870bfc835856f0c163c0c18881510806417c2e385bf0cc2198c28181210056019406080c3072e3fa20a8c1510a7541d6424848ea0e7055c1aa4fe99fd20d4a838c4a70a823b4a186d013182d05460a8818b9b8a01645cc880282a30bfc835860b1e0605442df86610cc6169c838860b02a216fc2d386630cc23c0c17f906b00560464186860b0b7e15bc07e85a70cc2182c0c5848ea0e300ac08c819f061941be0a78354a0db0d4c1468da083173b8c0c5415185fe41ac3058f0307ea00ac08c831109d605441b3901306a63fec082506b8c16101c7a342ff860e0bfa82fc5a707ee16fa510c563144140562e385c10b4e10324c9c38713252f3e3058bbf88123d1a17fc60b06220bfc80a8bcf0a322efa80ac5c70b7e0a4414d905e979f2efc2808bcea0070d5c14885c11fb3198c1a94bcf88120c4c188856d0a3e027c7a681d303d608ba5dfc60b177e16fc33185c706220bfc148829b200528ee1118a3a977f3f64305866b202a16f414e8291179e022c5df50159fb2182c33585c10cb62efa7ecd01506263e9c7ec50698c1634ac2d2828f0bc609cc3af4fd985fe0c443058bbd1fb209cc148829b081a0f0c29d8bc11ff240b60fe83969fb30bfc18983110c1619ac2e0865b0cc6253400b804900a63f641b3815506a63fbc0c24fd99fb23fc40e94fd9819a3f640e84a219fce156451081f7019940563058691177a0bfc83482730b7a0a4420683c30bc640b480a506985fe182c3488bbd1a5617042d3902d20ca32945e050658d22418e3058642a0c32e5c0f781f5039d417e331900297ff02f45ff505d80a604f282dd035005540b632184bb0c710bee16a82fb058109e613c902ca0b30ab4471505793ca17cc4da505588061262829c3f709c6140a827c60b0b81412e342904aa09b0e1c1be504ba0263daa7eac19f1fa9412602a85be8c8300ec3205047855a0b1a822c1f50351410e1e2802aa08311c42d383c50b8927a64f489549e7b00a4012868503523cf4064846988d2023a81fc15906a940f617b8638a07712dc2175023a046264281cc3230ccd40d62b19034a06f13ac082503589de067c81a8f670ab140d62b18fe70aaa11b40cf8246a06706742aa502d84ce0c9c8165031a026199a816c11f067940ae018806ea053299c1c38a1ea04f0d540808666a04b02f405d839693d3266c15689e8a0472e141568a52a04310e42228d208a0b1414122501f8b82198c19d501d823e00aa193c325064e00aa809c32920253f6e03380c31fb540662848666a02f139c7f34c0d8b06303280ac40d07862f02809c32b0055402e35186a90cea29141c38a8a9fdb3fb479d500386a2400c1aa5009870e1a9a801c1f9072d4006275832b0ccd2efe2b48bbe847b337c11e85889ffb1aa47858b390ae62d5a61dc09918753fe60aa835697832f0429d4aff95c2131457f4ff381f203ec3334ff1817e03241174fef83de0e5a7f6c1f10399125e2b784969fcf158c2a94fe586d60d427f1c0f7039d3f861c3891c9fbf19cc5464fdb80ca03041cb83569fab13bc2aa4fd382b2145a4dbc9b7098a26c254dc4cb15722a6a768c569190d11867688abd08c23b624f0c5eb0bea27827e8c5ed16f525b65cc896c9f9f3eac19d4fc787c23f1a7e6c98f04b227b27e4c5f70c7d3f1e1ef8aa49f7f17a47ddc61b0c7d3ee62d186049f6f10ac2ef46318cce16ac318428b8b5a0a2a7dac07b05453ece2fc8ac49f5f0fcc2814f9184b20cd419781070c9a3e442814fab84c209bc0154423851e16ac21185e29f53183424c4fa5951e) (q (ReplayFast.packedGroup 6 0x8e40b5805f05ce350c07e8d3d05d235241728d4506ee03fc2888d511aa61a842e68a46831f03f469e805f05d235241728d4506ee0b9c6a18239031e032c16c80e9004e3eb47b082b7033217fc28a418f81fa34f40f1850d1aa1037688d80dd19ad017e02f8101a22e352202fc0fd1a7a03a401284af00be1c1408084bb096a35446a786ff06ee1b92080c05f0e0a12bc4ab80fd1a7a44646a1810101fe00945da8bb3031e17242ec8d4d0dca078416c80e9004e0ddc63c8199094a145629e84731a9d063e31c84ae80bf255c07e8d3d03c244646a1805f01020b640c784a11aa2127c28a8d4c895f255c25746e585823512257cd5501fa34f40f091191a86017c04082d9095e3e6c7cb850f1a9a1754454841e895f03fc07e84af095a35442888d4c8bb7176c33342d9a22a0b62319c3130c650b666a182d91a8a0b5c7c346298b9a0b8411f871f0da21b94314469b89460b8c7cd4493899e11d41218ebc855f0bac0cb42438a7a15da0c1c493083102b689a80ad01e311146a940ad815a12846a882af0a163532056c69b19ae060c34d8cd7055e353422590871a7e03c46a481fd1aa216344ab86f3015a44546a181d50176300403e8d41009208d46a5870105c235546a9873f048503c64ab86f3222a350c4ab80ad03aa0b7c07840ad92ae44546a18081015a34f40f981f51a76003c6a4469ba10e34fc4ab869b010200040048d3d03e607d469d8d4902c23384507469ba10e34fc4ab86f3222a350c0ea8cf70d36354416f858d1a9244dc62486d30d920e6c109508792ae1bcc88a8d4303aa44740f581ef19ae34f46a4808105be1a6a4abc0d922691bce37991348e7f0abc6a683cb222a350c16f8d4903ea07f43d34243a22a350c02f81d5018e353c88583b9099e1d2c3a387310dd2421c16c8d4104863512379c5c9222a350c0ea80c9018e354c4ab86391aa90abe88a8d43227634ec0fc8d4905be07b469f80db0e7e335c21d849f0d8e17546aa913b1a7607b469f80db03e634f404081d5222a350c02f81f91a920b7c0fd8d510e7e335c21d86f30c760aba39fd1151a86017c89d8d3b03da34fc06d849f03e634f404081d503f2352416f8f9b1f2e02ec39f817100fa01246a5913d886621ba39fc49f227634ec0f98d3d0102075488a8d4300be07b469f80db03f2352416f8f9b1f2e10c42268d530e7e352a89dd13b1a7e127c06d8003226944ee24f91151a8644740f581ef19ae34f46a480d90de144e62e48636a26f07bc0fc8d3f02c234ea4abc2e112ad33de88a8d4303aa07ec0fe81f11a76352467b8d3ea26b447466b51339a723522898c44501b212847b4507f9db641fa897c0831a89445614b8d468c530b8424d84b7096218a46a88d4f088a036488a857509a944b606c8f689a2b10f42e78d14a25710c4221842f0786352a38cc3b9210d003e0f2805d00163e6c3608fcb001d002e004800b0e3144a625684af1a9a449e2858d508de71284379400f801e08fa0cbc063032d449604182db1f352e963948ba4a247173c6a95121801e09fa88fc0d900e144761508d46a23710ec2198cd70c02352a88cc34b1a8d0f4625983d09a730d1c6a34c79810634e20c1c1831a8d255e2e6895718f1445e1a48d4692af00040058956a22b021424e869a82d705ac6a64c738c1a31ca889c58d1c4d444619d8ef500a204e27fec6a50ce23ff256ccad915053f06283866694cf035c7e049a594ce245408989a491972424465510fa0260d4a819c563206544362b7848ea21711f423b8d4ea213177417a84b90c71441e1db884c8f0b1e145b451058a1e057c5fe413f809604fa73dc053027d31e6170869a983f307c2e685cf1985307e63c85cb18d52a3e54784d092472f74249890380221062432c865124604444814909983e39ec484510382060682880c20b10213b7e21d8ede986b168c61a50ff840e3bda87ec255216143ee5c681071bf943e604482ad059143de2b18c1c9bfb0d7477a4dab821a3a1a6d4c30704f52e261ae832317110ce621e8338987330e46d44d739ae637f40d88daaa1eb06bc10750f38a021042878c28f0bc643be3318350a1db08d416f87008ab7139c2ad4ba78c222e9a875c849092943a63078bda906315ac20188311775301e603838ea1cf0b54070809c863f16a41328bba82130c7c0848330997f32fc5d550e591ba13244604fff9ffe06e2871c5eb11d532fe21d8cbea1c327844eb85ef13b1437e0d58a6ca1bb135c2f050db81d6052211dc23504760cba22fc45f2105436612b82849d8b127c762908294db0354841847914d9435e0f284c0828f03640a350d588f21d12869c93902262c3276ac0c90d1a1a4c76a50d18cd619a433690c8a19f17bc47250cd911a096447350cb924e044448350c9962e2c8c2f48b1ca18f195470750c58cd619b486285ef0bea2c42862c66b0cda2c542f58b1a92d323b408889e28a9b19b44b443d187a2153423947098e12154a3aec01b0eb9430e02580a2a18309b485fc6130b8142f60718228861b0c3401542ff89760bfa18ec31d066142ee33686850abe1a6285cc469078a023a83bc61320ed42de25d90aca16b18442e350b38ada140a858c35d126542be14590910055037625680dc8ca7076c06d8652a15b0bdc31a50ab804a04da15ccba9057142a6259854f1935429e29e84b31935) (ReplayFast.packedGroup 6 0x1a624e7c435220d268e26c8ecd08ee15124ccc451221922264448cda918b18647984889933223144e78a51134614ac444820b102227aa528cc7719b528ae3358c3c937f1acc85d4547831a151a4dec4bb0c6925ae26c898d0a8e255e0838fa2925b0d8c5d8491784062042482c21d190524063358cca918b148c66d48a9a0d205f2443c6b10ace166a432c40302f9213608981b48f0709643c1482d905a2dec3118b80905b187430f8b768f532dfc5c3861b17091e7e71b8df302c234a23bcc07f00b603443bc477f8b0e40ca3b9c5ad05811d3e1fd8da48e7f014c879473d81ce08ba39ccf9710dd1c8618d83328e3f38946f381611a210d861b089328e37167c61f46e180760f9c370808c8e2b3cbc2dc47098c463ee2380d0ef0bc11bee2fb85f515c51bb67ba8aaf07ba2b92011c1fd0df6008c44984bb0602284a011c6ed0df6074c660806900c6008c37682f7097618d4380874f0f52182c30689bb089e062a380c06900ce12ec1b28fd50e411bee17b902c8de712ec81e4003893e000a378c1d9041d1bb62b1856919bd1b960b08a2a8dab198c195832918ae3692363c3fb21691b0625990668c73006c01281388c6702f473a4629804a00a47a48ba70821177643285dd021e044c44345dd918a04344de45db81be02822ecc4990ac211cc24845d586ca306a0c9c081046e3d440c940f381e6127c668454f839e012c0e6451580a201340e845119486420a26bc2891df112be1568f4281f703ec6c444ad8532371a202c70918390e8e07b81a2871f037c04ec04b01390d7e1b08ef4868b2a6c55c8aea85eb12d4650400f801e2fec17a85f90be62d9a17acbfb16e216c45fd8fd085c3183c63942d98e3a170a166d0071e061c7462b8f46818b101406242b9a11601441ad412986460d7c094833e856f0c8c1af8bb8855f0c8c1ae8f950b7109fe2d58fb684fb0c8c1af8ef8848309a4858423f804e007409b41a18342043c08889048343249408689be832f263c4be84c912d5064603382f51c39063e25982cc82d707ac85e414b83ee06a2080c1eb045103fe18d825920b20ab45eb81b1066503c60c881ca816b185461d40ad894207a4374405f85ee2f8a02bc045125900b634881d2801f1dcc376877f15bd00260279042800b12147d340019a8e000407f8d3b223a335c0028d3f02c202d4067829b1a823cfc3668f6d0162052a002c0e701690006000849f031e3532000c0051a8634e400040058002447466b80ff1a7600146a381611a7e0e8c05a80bd015a0e5a002c0ff1a7602d4067911d19ae039c5498d3e800335240078d43000a002400080ff1a7600b43668f6d120100b688e8cd7016a033c0788070800b03fc69d81e5016a033c88e8cd700b61ba436680050472352a002c0ff1a76079488e8cd7016a033c05c8005176a2ecc6a38345005a350401980f11ed100b61208ba4801f447466b80b501fe34ec13e8d4903ca033c05e80b9000a02b45da8bb30de2003c1ac8d3d0b9219940d081a90ac6017c2858fe718fe0f2c2188447202600b402b826b1ed20ae4897405fa23a335c05a80ff019e353428b843b032e153c02f40ff82d602d40738d3f0a1e14346a68d51093e077407f82df020103fe05a80cf01fd08e601a8441223d065e02d871481e710ec88f40b59aa605ac05a80ad0b9a173c6aa8d4d05d603ca05ad11d19ae065c033806912ae350c6a6843d1a8e0a6c6a08235006601c43668f5d1e6608fc05a841c832f065c6aa80ad04fe0abc6a185e504720e3c0668d4512ae0ba4041882d1a923f2c28591290f3e3542157c28f04ff05ac0cb8d55223a335c05682e104720e3c6a28957105a3ccc36682af1a9a12b413f42afa23a335c895911d19ae01c401a8d4b0786111c217423985c2447466b849b12ae09fc6a6863d0c5208e46a29005046a350213fc43d0d8d065e88e8cd7015a0bac0668957093612e425a8d4d1a9e1b5439e8f2d14a200cc6a082911a86447468a8cd6831f128489340dd896a0aba054c49f08661ce202fc0851a9d002e21e884c800b009c0028d4d001634f402f849b095612946a88d4f0a9e11ca02fc957032e350c0028d4d00be34ec16c80a91a7e076407f40a9803e02a46aa818f05fe3542054c0051a9a065c6a185d512ae017c69d82d90152076469f911d01b9065e173805f1a760b640748957032e1b040f291328333162c267418f831e350c02f8d3b03ce0b6407489570d82020c53f8d44831f255c0c74197804a020c372418f80be34ec0f380051a9a0b6407fd12301532c9c48b841e8017061c02f832b206d001602f8d3b05b203a4002849b096e12c46a88d4f03ce02144ab86c0800b449c4ab8027000a10bc2e484eb00be34ec16c80e9176a2ecc0f384a10d8202040058d3d1a86040c2ed4005800a350c056818f05ce135c89480fe800b112c66b81971db61b4c37d8f2d000a02a40c7400588620b64038800504fd065e02f8d3b032e079c893419780be34ec074814c831f017c69d805d05b203a40c782e905ca35246a281e501061c6c4ab8f9a831f017c69d82d901d2007c05680cd032e033c0738cd71a7e05840ec814517ba3b6c00086d301e201ba0b5d1151a8503fe6aa85dd0c65017e02f80ff05d6355207fc05f05ca0b9c6a28d43031e1c5c07f85c9105903fe0c7871700be0b9c6a182e51a8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21860998dfc89cb050c7364209861e082200bc01709c9216600b886089db005c276430d802e0c3242bc0171535097e00b825e823b005c08e484f802e2422421c0171a9120e600b8d4a9037005c69e4177802e05da16cc01705b11b5600b86d4831f005c0c74629802e18a207dc01701f518c600b86309007005c84c4009802e00223ffc0171749017e00b805e8fb3005c88747c5802e40c238ec0170e391f0600b8ed48413005c1044795802e42ba08dc01702350bfe00b82fe859b005c1664787802e416a3bec01714411dde00b90428edf005c8254279802e09e2193c017064d1db600b90128eaf005c7d54721802e2e9a2f3c0171805174600b85e68743005c5774375802e1d5a180c0171125099e00b83008317005c13340cd802e0332015c0170055050e089810f10f503060c382a511c502e62da84f280d3280c2fa8a0880cf185404c82d480cb0f84613406395623f1c5664059840e22ba010c0171f9d007e00b812f2039005e02c801706ea310c00bc0170ede01640348021003e1db409e402180b21c8418180c10172007c00b80630042027c49181d28043019403180210316016439085d10ade050c24683ac80cb01a40318cc51845018e02c806700ca0eac4014021802e19bc02c8303004219ac13d806700c61ddc1d082a28eef016403380651b8d062e7a0818a8edf146c0c5472180b21c843b6c36d19711c8600b801f00d204dc02c87210f0e37141b180c10172331429082288e431db403487770a361db403487210edd1db63b68b990f891db63b6851b1b561e523b6c0690e431db4743412d876e0f9a034c06900b20dcc0338063054604b413887c104aa1df408387210fb11df6034805906e6018c03281850efa1ffa096c06900b20c0c1b9806700c60a8c00b8021108609ec09687ff8a521ffa096c05906e60194031877d030a041c0968e5510351df602c831110ae0894265877c90070e941ab47ef84ea184c80f40698a522f2402c806900ce20e47ea87ef0706178c2b8880306220162401c8030ce2213a401c6a710063bf442c4bc986e601623fcc60d11291f7e67f858d1a491e2676d87a08f03157c5e4405980b234d43fc87891c521e0202cc0590a421f7a622c49f08311f7e3ef8f530ef9212e04280811ba51fe602c851b1a6a1e2402c884b1de21e1c3ef80c1017201a40338063188a3304673822f0ff2057c6818cfb0b9e41f2673c52100b1212e293884a988b01642938c4500b234d43ef87871983082c6604c4580b23114660c5210ef931160608d350172162c1178fdb00ce007c00b8cc1188a36b2660cd35018202e42c5822f1fb601a400f8017198231146d94cc1818234d405c858b045e3f6c00f80170b9e36d4622c35d02791fe6034806700ca37546ee85cf1bc101663c480590ff2330402c8e290ffd1e263c48edf0f1234d43ef852719ce14843c38c450efa15c47bf47898fbe34d402c806900ce179430c8ce7188a15c469888030f1214847bf877c9de30da47ed4edf9982371269ac3671fb5336e053806e98471e1c33e86710f112b1e0ee820e8fdf01a4033806519de145a3f6c6b10c1e308a3efc7ef0fbe149c5cc87ec942b2b1c66d8d3493f728544fd84c91411285626284cb14290dbe1b78d73825a3bd25a5cb4b055a28b261ccd7318713b4e349868d0c8539d63b58fd70ace05ca70eca4f0bee282a6b9cd73036606b46b249238ac6248a701c0890001248e0d481ca83071844695400d924600340c14d6f80fe02146b744e589ca140a186cf810619376639b86c507d513b627784ed0055374630a82309b9b039c1d28316995b32b473d85c49b7b122c54441e183c2077c0ec81e51c0507866de81d703c237626decdd11b99362631e88e521c623d25adcb5516b535561248f2106a1354e23b8602912b19b444a4d5184b23ef26a6c1190395219e0d088670226222a62bcb7f170e17a45ba4c2b930a263c2f48980905b3b7434f47a9905a1ea24e1c567092a038438849098c26242451b8c568e231254615848e814b08fc05246b9885e3f4a12dc6b90e22096a494c2f7072d24266a685be919724244658929021a270a6a7c1570209353638e82770b8d352e51b8f789a93404c6a4425f84be09ac0154193876e064a6a4cf5f221d22364468b99111d351e6a390cb021e04344e04d47919221a4089888c9a8b198c2f04d439be237942da8dec9a830c6c7b84d3f9b6a41f46f04d3d8cc60cac7bc4d3b9b7a38b40ae8dea85b70b7c16d8e5a914b236c452820710cd1fde5af87f7129d34e60d688109a2b09b47aa42218a1a28641104cf79bf6145a670c3870fe904ae26584c715d1047608e812b00552a4e0eb8a9299bf076480d4cdb88723b7a533c1d914cd034e069909c976b00945da4cd7894a3b4a640c6151901334624f913c80af05ec02b4ccb8ad63eba650d0c521a131fe06890a498f305bc84d42f1896a0bc2639c1ad21010e3e0e1838e987f01fc8504c3d83e63c6260dc65b099a178c25c86851dc642b40474bfb80c641ea5f1cd31201528862738a2097af0cac81342fb8c1e0bea11ec4bb04792ed600c9034976719bc81c4b278d0a3daa572c3291e210f361e183cd0a052ae606f8a8880e7037c0394a9b80a23bc2549c0d321e92946654851f17a1283e54b8fcb2242283a207c04f078a121420749eb874e) (ReplayFast.packedGroup 6 0x1b5430582cd02ae0d541a980270032210c2758fef10060e5c812902d1fa6442404f8c1920c518b613380690c160b340ab874f06221c4436a862d0b8e0f5c5cc867d0c8e19cc2798b1e8c5b3fa45cc838310d618b2401c353108636823a7c52904cd1c46133909700d118b633e839d1fbd054e1b2839502a60d5a224c449052a32d22ecc3fb0c161b1c835874f0b4e1764543910d059a0c4436a862d10062f1460a829f0e21200e771850b1cd5176630584910bb2126425a90648c5b1d3c2d3865b0cc219ac0ab850f17f62f12133c2670c5a2e644018e2915ad0cfe781835d064609c475c85c1067e169c09a8df891b32444101820711b1200e2f98b59098a2bea3e2cb9920ae1f142f98ab31c0e246a3e2cb1f1c0e251a390c60b1b4a20a42e044fb89f6199a379c5c707ea1c82316c6f304ce19dc03480c30c1614ec2018bc3216a16fc028865d0e3a055c1888fe907062e64435839d0c591c467f4884320591bce28f806904ce19dc061860b0f8a0fd4203876d1e060d9c0158bb909d6200c5e081fd0de6182c8318691062605dc18384b30e21200e4248ca50c860c4c18386910e211f16034860b216a16fc33182911ec518b654685f314bd099e33b806904ce05f47ac80550b4a182c335857f100618b429d905f09be1dbc23587c52172409403e828f0115200e0be84030c5a14ea133c17d1eb201542d2860b0cd615fc401853b20be137c3e290b9072a099a401cf5906ca05f402a82911005175e2eb8ff283f31ac40fc860d1cf2270a474caf516c9235e19191110f2f175c80040699c5201a22fcc157222101a62fc8069198917e62fc851b0f2e17ac0348b9911de2c7c74f90fb13c91e5e29485f980d217ac2fc877f97322b5a3b2c55d0d311c0626f85168c571cac25984e0842b08542b1819d18e1177e273877e89c313842af84048aff18ac21685de89eb19b434284e10ccd04d609a84f48667143c68941f98d621834321406980d20c4446b879703f22e643b241f98666235c5cc81f8866701a4380862d11ae2e6419985191d3e15fa380cb990e01144e33085130bc5239642b85028e03235c38080690c5a3d4c19948d780d20a3c2148d6d11ae344c472823d02ee01a211ec5830b0e08f2472ce0f0cc20a3c46b84291fa605da316c28f02aa0d9c7b188031ff20c446a280750c5a0a8c7f7805103091e5e147879691af18ac21385e48f2f0c8c1ae80b88ecb26d42fc89dc8e033ecc5a8457f956617e458c433391d217e445d41f994be17e454240b986a20d540fc8ff680ef2e645be406980ee01a433b800f0bd617d405c851b163502e62fa85eb0a5223ac74f90fb13c101de33b80690bf201dc2908d3c80ef02e403485f90cee34f41b18076817319dc03485f91a7a02e403485f50a52146c199857f1616249453288c7040a0e7a2bfc5f510ce2e32199c35d00ed02e605c80690bf215fa05cc33300d217d44f780690bea0a3c2148d131ec6146c05c88c716163d4c53240b980d219f432380b91d511bee25d82eb019901a60348b148b5b1db4839813680d301a42fd857f8cee34f2299c521001d01a6290806889eb048c01544e985d20bac3804375865641ba0a7c57f1b0501a60a78069169a34d42f78b49051e0ccc4e58e0f0a36198c5848f631d3e235a199cdfd21620a3c848837480d32c540a78069064619bc2f78dfd2162041c1ba813306662c445b5867109d213d426c8f29165e15c434285631922154a199c28f212101a62f78cc500d20d8c2fd86771a7a01de1479091218e383c2148d6d0cb6198c2d690ef216e42b460a824700ee0a8c3ff844e80d317bc33b8069001e28e44eb853311c225fc08883328a6719dc0a8c529001d01a62fd815106ce01a45cc89dd11d23e7428d8b1882a317ec299806902a21d92034c67700d21bec52b910111611d9621490f08a670a3c7fc85fb029e19dc69e828f084601ec151902505d23c7c7fd831715a2353412f43338a362c420a8c3831dae3bbc3b2414f9282053c6738cc0829f0a3c199814f169a2a041038151127a27646d5851f11c90546191835d17060d420a7c3330cee17ec0a78d3500d21bec4178a56829f0ccc147842302a228b453a853313960c8c1ae824106aa25ec6aa814f169608ac46b82031c4d14ce18d83310a6604341b388d68a670c6c7de833104aa04346984151866614cc1ae81508a670ccc299815106ce1e5c73b89a08f2f25fc28d87968a6739dc4fb4151851e383c6b690ef02a224a2199cb150cee17ec69e8363051e108c2998333173228fa199c3331c8225fc0868765973223a2199c363051e01ec19982a311120c0c12a904712a5053e03d8129029d14ce191835b19f603d41aa433386360a3c03d82a306060bf412a83330226352487783830a661d944b882ad162535262f085e3084e18d20a7cd49029e00aa6a4c28904c20a8a094c26f025134f65cc86fa9a6b2afc2fd8b4c9a633ed446b4cfb8eae422a673c5ef198b2e645b54b1597322dca49ec93d162a381c4ec4cc19c522d9a65cc4e90c61310e42e8ab0984f0ab47c74c238c3a18fa37dcacf0df62b82052c0a51ecd300e5d482be9793137c3184ba785f20c140664ba58a3e08aa577c0bf0192089a54dca9b08f211dc6cb4a9b9d1211f46cc4a219c9a2052491c89305452426024889381ca01f2034c0691415)) (q (ReplayFast.packedGroup 6 0x2602474cb211252287a451c8e916ca2dac5b3872516911ffe2f4863e8ecb1a1465e4637817a02fc31b467985d60c5a339c6730cf22c5a3abcac9140625842578aca8e3728f45b88a8316ea3f845b4467987b60f7c57b467387ba0f7c57346719d4e276210fc21f18ad17be102820314f50e4e2f488f486df237410388a686db1a143b2405980b222821a1c0c701760c5a15cc8d9114509a661b828516ed091e5c08c3716e1047e08f852900c9087e1a185ef0bea2daa08fc11f0a42019208fc35b0622047a0ffcb8516022c946028b74823f0194845826104de0ae408f87570726091c1348395070604cc63b833704e20db40ff868b0ac60a441aa821f00d2315c3d48ffc83ff0194845826104de0ae408f87570726091c1c18c77066e09c433781ff00d2315c67d80fb06de32443d48ffd0aa615c4354436f8f5231ea0ffc0652116098413782b9023e1d5c1c9824704d20e541c1813318ee0cdc138836d0b56087c1aa829506de16bc21081ff0ce10dbe337830c843f0e0c337850d0a1e406470684cd202e4114338821f06dd19c6338871b0f5218fa338c6790c9219c43398987148e30445bc45ab853a0aca123c4291c1e0a3c2f285ab048e18d23abc36d21160cdc14883508573422c1b683370572146c03245df8bbe264238dcafd16e22dec38d8b228bbf254449e8c8d1601119e2ef84670ef90ec634883b1039d185e06b80350a2112f671a81611be10196032829d211511be0bd807c80cb0db4032846f17620e4c1ca830f019a16046c1446f80ca0db484780ab18ee14ea1eaca9d15550196032836d0a321494191908b057317e44ef406586da0ad4032427d8d161a14344808f217211ba032c31107aa422c1b6866f171201943cb875702370a4413e406587aa2e24845826106460ae4032856b0dee38342d783f302350dbe25e80cc8237123c30a861680cb31dc1b68065064619bc4ae82b906b6422c13083d5194e048c08d406586460ae4188866f17120f543ff836f129a0ce40078065191627923ffcb8906220f54007853b06b6048c1918b89062209044fb908b1e1e098412a836d0cde26fc3ff89c287ab0f54845411b8cde14ec7e083cf023527de19c89ef8a0241e24f2cf0715ad278669f816302c2369a4eecc17197200aa208c0270821276656f8aa509922b0a46dd07d19e122fe45b88ab099222ba45ec8bf11b6131c45e446788ce03324d0c9a11a2124de2d28c2f0d1216fa404c937101122fe26284cb117d275e4eb85cd0b9e3a4a4ebce610b9639a24e1ce8b08fa366a4dfcaa315420a1454f49a1887639824bdc0530821126606880d71aed11be24c846e80cb2b7c5588ad5159a019455249719a16343c2ff8d0692a700c40178000926f289449b43398672285230bc6171e0a12422bdc543086615ea4a3d021128d22563088894928f349c21d8e90928318540e2493d91ee2d8c1028950926f2b4c5704929855a25ca492c4c515f920c67498e690b9e3a6a2dbc3df09e6192c2db480990122b72239c6850ac6240218fc71d0eda1bda00bc831080615ac30890530932013400b831f013602fc2398eea9227019c47fc2e50c5d23ee6708d3912fd23be4188403063e09dc00b484f909e030a472c0d900dd231e20187808fdb1a142ae87ec9153363c06148678406208a2ebc13102421c72272c5d70271068643381a1118d050e0a184e511f518ce31983a08e9f392c3a74839880642d209acbbb026a20c2411c913041624da274c2e709d1084606d82108007035c001480585d237323e0c0bf0f81200e0138bb489db169c27647c5810235ba271c4e319951dfe344862a8edf016c5f24757864644423a9c1e30ea503ce21d80f28c53006c314440589ce1012108c1dd04211afe04286be84f309e4193474f900a23fa390ce8b08663a42388c09700a61262315c2d505f20b020a0c4e108da03240a0862a8de71a14273863087ab0c8c1ae828f06aa19bc0ab83d50ead1b060478ee30d82145a365c0690cfd0fae11185691fc628ea10ac0bb04290d0e5b985eb16f90d061688822802b005436583ea867b0ff4405433b864e09bc130833c864f0cec1a1812f064d007e00f8340867b007c193833c820b100c08246d58c1a26fa33ec615112919de2d28f1c8c5b19b45e44339867210e421f8d2c8be704ec0004589855a13cc32586048aff0a5414f835489f719ac2de84fa89db0fd478d42738c221bca034c0690a3615fa133c18720b104162b68611178642d4090826680ef13b42a9406980d20414139858900ee17bc5c48b9913c917663098c868b1301a4082827300ee17bc2c48b9911de3a7c58f4077820a01a41398e2900ed1626294857f80d20414139857f0bde17ec3bf457f97322b842f98b7c84e70a3c7988cb5085a4042131c27304c600aa19fcd2b1e0609cc01541358b4e16a409a41f98c2620e2082c1050a4207e428c810484cf417c33585bf0cc2196c47241f9860e041403486770186099c30581f9067e1f12133c17d11520fd47ac860b150e05f402a85a50afe19ac390876f157a270a082c2670a360c1c082419b803e37f2082c06904ce176430582cd0c5a0c44401874f0e221b541ae84eb02ae009c00c8bb5124a111c60a867d020e04140cd85891fba02fc7f89063013e00b233ec67d17321924339833113c9249614d8f549007) (ReplayFast.packedGroup 6 0x2fe456a499395c629741c38a0a84ef264c4ce426584ee0994015495392a601ba4f0c6631fea3f624efcad515c6188c56d49d980c202142528f9a926717a41f4491192664172433cabf0416295a1eac15b12220f541028a769047208c102886714f1018e02a80629387348c692854119e926fe65286429333187432286a90a8233824c4c65b2181240e335898887df21d4156889c83173fcc5f6818b066e0fba37cc49d08ee1be2255cf6d1eba12ac48185928823006420849898c223aba4c3c00f1c6924ee02d80611a4116b66548a7d02ea3f8a11fc23f0b5900b6348802d03a207ac49d4957a19a21d2494c5650b352496012801904f5236673084ab1cc9232e0d088cb0c3e177246bd0e511e90bde1fe82f70b7d231e3b6802b061a02bc2ef459f84da1b1c30990770b3e18ac04b871d1e8a00aa3fbcb8716861fdc5e648bf89f2181459045158a2a0b2a2efc32b0bbd02860508874844b089435a86a30ae2166a050c8c10276351c0508e0310d1228e26c8ecd0a8a0f5c4cc47858b4a3cc414785e309721e14104459f8032009c0ab84eb0b3e1f6244cc6270d1e31b469586870b4a19a41478cb517ae21861e18262855315bc15443f587ea101c3b6481b9296044c59047f5963a044c4a2478784b23e4a3c2c39502b20d5a3abc8f9021a21d2394cf4f13651c6e14780210dda2fb453e82a288e30cac8394355992211c2094c35506ae33bc0948d448ddb0cac07a8eac884f27b42f489e2884701ec010828f08460fcc0a98209084e0a2c84a844e8d7318dc33c46738d220eca338c67116be249456f46399752439a247c56b091d17e6028827a89af0ca426b45df89d6353a2ebc77314fe178a2cfc8430b3d108e14783750846097c1f9459f872e40b406486b88a673e1453f83508a2b02642b788150a2a073a130cd2704c2366a049c09300f9145607b905c89cb322405a442192fe255c3fa44058eba427c0044241848218aa1f9c28f1f690fbe3348f80814b12cc05243d5873223621e9c32910350dc616f8a0e86db15f42cd435d8c3a354a1a1cf59051e3cc415180e50cf10d061ba871c80ef1ddc03b42418096090219dc0cb1dfd0bde33085d721650ade3118c24855f10241fb831e84e33e14877426f8cd6170432d869884d3013c80a42619ffe2262123c349011d0906873809d017a0b0200fc6630b4e16a400f419b8d620db20a0c729025d04d64698455118104be1228988823f14547a6404d809a0d0205cc107002f231c00b402180420c8c08f835d051e02e208dc5f70b6d018e027862a804300841b88ef30482047c1b0832305220d0a010c0630042046c05590b104c204bc09a819b07de14ea09ac0630c1a42c4191835d023e1ac414886431e020d42097c0212162098412a8b890482018c365811f0282066c0978465202e15c43d4813517c6087a097c7a9117e04d410f89e1025d050636590b104aa09045c48141026b091c134813482832e242994135947a26048238b6c82372184010c0212162046c1ae82910b3d008609a806306ba008209ac11f0d9619bc26687a9026a37f4858825504e209bc45f812f0e3627dc007821f0a520e1c62f84e4826b09041ae83231aaa1b2c3d484cd00c6146c09a800f19aa39f437b84e10b3a0aba09ac271026904be5228a3d050a293a07dc01b0135018e337811f06ba018c12083231bfa42c4097826101f6395c0a086850ac61e1c2738b271922154c1e9850d20da0d0a0a0c11f06ba0c8c03180ab216237f409780fb0cde09045c4886104c2149c0ff85231cae102c12a8d190d0e0c3419d859d079e0ce40a041ff852a108403e4141828216ec1ea86ed050a132455041418eae228c59740fb86ba018c858826104aa37f409781071712218419186cb023e19bc3c2831303fe03ec0a086850f0e32442339017051a281a0a0c9bf138504a617b89de81f740a4609406380c61a141ae83230cde04a477a8b890f2e050477c8289051a03ea0a0c3230cde18e415b84048253018c34283230cde05046fe406380c614a41ae83f30b3e0a4485840638252018c1ae83f30b3e0a441b0459f864617e41aa40638d962e241f9806321fa24a21f9c51b0a3a0d746b9811f04821b2c77a81071712270c28c83f311ae177c4ec89870b3e19cc2f68a14930f29144a28ef7167119ce56d8aa51eee2aea031c67300c524a64c389c28f0b1c6c3c28928944b2b645ba434386863fdc1a84a159d462bc448f8a1721fe2bb24fbc269048d24a62dd864b0b3e13dc58e47858f0a0a145c08afd180a2c8a270c92916d905060a08c9109c1249e4b98ae70112249a4f2c63d0c05261e2dd8bf50b3e2dda46bc8d7114d25360008cd902be355a46bc875118221a463088dc917f2a54541894d151522f63ae87290b5d0fce4af891514c2261c6464123917a22fa010cef5024615ac847802107e63ea454390b0884340941a84021864600821f7c3ef08423e2215bc66f0d16235a094c11b216103ee191811f0cde04a415b8155205a0c3407d802b079e145a202cb271c1a10124f0c3871ff9277e6d0902d0aa927661058203127117be2f78987041624e24e1cb6d15ee2da45ba8f77166526fe4c684f907c22bb24c3c8a70bde24524b0cadb154a115455d494d9f7e2a4249ec8f311ea187447b436f86de21a246dc9e111b633aa494ca3d055a))) (q (q (ReplayFast.packedGroup 6 0x33cc06142f7851e230c28785e5215a43c216cc2eb09c909ce276826304e509864c4826d1072320448182611a3214ea15cc82311490a9e1ea82b884c3184c13690b50cd6262434c848b05aa0a942b089030606101c860830708ea0b0c130852b054d09860ad806906ce0d0414c8260854f0084136883920ee42d41eb90c10b3a083405587a905b20a9c45f42e3870e266216cc7f716bd0a9e7a1881b111109ee2b790e91151083604c861304da28dc31540ab815629120fdc4550c89076e0ed839c83c3367c431881481572dfc0558fb11515076e100842082a70bdc061412587ae202a055c1db060626143488a4502a6049405589e30636086c1988107039a061c82c8b7683b704940a985d507060c0c4c28153024a291405589e3063630445bb4125824a076c4bf8a4483b72dfc083835b12d22c740a9856d0a362b540ed8b5703c22ce447685730b1e08040ae84c50996074c0e68af916f632a461e86b306f21fe20f0c1db03c22be4083835b12d22c745ab851b098a2b520f0c10706b625a458e878107ae1b5420183f916d2003c6428b7683b7041c1ad89690a322c720a9c02113c6291418d894506621fd40868152830b0d8c7ec41538a3e23b20a8cb8f0c09049601089e281e312d43d9846b1b4a00a400e8da880f705ec03ac50120b9008e21389da8017006c855400580160c3c03a8303000a008c03d80f101920c3c17e877d035103c61b9829906e901ee10d817b01e1008e14c81530411002e2858373128e008c005821b06e60bf41888cff00f622dc71a863d137a38da011c00b06e60544011850b1a41008e0a88125010a001410d837306060c3c17e831100f601d414c829d116e06143cd85c9004607847408e611c9e076c24e80db21d9008e3b48022830b01ec14e8075000a0dcc181830f05fa061425b81e103fa250a0f0c4b704360ecc3478691019a147c0fb83b1039a027c08c82730e5e44320c2ce910c7a3a4a0a8c12500160dcc17e8311077a26f40a88417030a0a6414e89d71ca2399c3898e9a830b34a42e58d2682a30c4417e8373024a26f4005815b03560e6420d873b0d923c9c0ec81510a1a33b20a8c07b116e05440b88df282a318f41534125801600141b9815b03560c3c1888399024a37bc69181d900f60a6406d820d116e3a54731870b0c7a0dc474b83011d050496005800506e605c4691400b8a1a036410d837300d606140fd800502b606ac1878c490d9a1b3c7ae86db02a2078409281c104120c0416c84b71c662fbc6bd83bd001635fa092c1e102a2056c62486cf0db61b34002821b03560c0c17e8125004609ec1e8834f05c50f465f78d62869f0b6402d81df09520b7415e8bef1ae909ee10d83731c6504960f0815102b631243668f6d043607ec002830f04120c0424d84b7024a381434f8dde824b0c0c1b9806b04360614092830f013e056c62486d70da21b343738f5d1c6238dc23a83bd0836116c30d84d083c3056c62486d30d920dcc0d58399041a299c0eb8dcf02b6312436986c903560e6453381510d9e1b6c3668f5d04360dcc035818503f6001418781c104120c0425b8def17de35846ae83bd0016357a0a8c15b18921b4c36486cf0db61b347ae837300d6086c0c281fb000a06ac18782fd0732033425b84bb02a207840e0827b14ce076c6ad8bef1be909ee16c827b03ca377c171cbef1aad09ee71d8e39077a002c71e415186e60bf40fd830f0436033425d84b70936056c62486d30d921b3c36d86cd0dce3d74035818500b600140d58399041a05440e082d904f638ec71c8d7909520ef420d84790c4a116a16cce4717de360213dc05b05c61de42548d7c82a3056c62486d30d9206ac1cc820d06e60bf40fd830f04360ecc06684bb09361b5c3688fc300d60614092805b000a0c0c1d8809f08ea09ec0a8884b0d36378a13dce3f1c7a092e31e84d083f7001410d837302b606ac1cc80c903aa07f40fb81fb0a16036462486d30d920834716839918921b4c364820d0d9a3d747e1805b05fa0c440a88ddf1096377434d841b2272378a0a8c39918921b4c364820d0d9a3db434f8e00800b086c1b984b304120b6403581f703fa0ecc1d88303061e00140a8850b0671054618882fd191212cc10481f703fa0c0c1b9821b07661a1c34686910a9e0c3c1d8809f000a0b6403581cd02320d3c13d83d1051e092c1488373062200ac1e58151089e2024729427b80d6008413d82a285b3086c259820903ee0dcc0fe83b307620c0c187800503f60b621a7c71d1e3509ee282827a85b30dcc0a984ad0522054468442a782e237c20a8c25504360c440d5815b06c60e6414789e70082261c16c83b30d1e1abc2e382a702a2349a153c15b0dca0a9c0ed81551bd50b664c3839906c6056c0d5821b13ce01041448255069e061408c812506063b9c63b84e10dca37c46a18de900d20b62270c39906c6056c0d5821b13ce0a241a7818518ee0c0c77381250232095469384e11a2d261e1cc836302b606ac10d89e7130e0d3c0c28119024a261c144821b06c609541818ee718ee38d471384e180d216d416cc2d909c1261e10d8363051e095418883b30d1e1abc2e38529130d279e7178d1f00661b941538ded03b60d3c73f49b193ce413a45bc8b70d962b7a45bc9b10a5622da4d8c9b114120c6c28e8f71155d26c601089b093ef) (ReplayFast.packedGroup 6 0x396a0d7c0b11c4a004c0218039031231e206ec2ff01ba39942a08e6282e73984841841d1cc60bd44eb40e58026056c072844b1951039600980b11c4a056c01c8c6318ca344407281af1b6e0e3c0e18f6f0c2a02dc0b983cb090e12c40e281eb181d059e02581c302ce019477041739ede012c0e1838f02e613fc5438872835f06bc68840e5802602c471280e51b6e06be0af81638a1e379a072c3c302b6070c7b784470a0225ec3f7813a8027058c0098e5f1bce056c6318c651dda00845eb80e300ea039468841638026397c6c380b11c4a056c23881631b6e00dc0d781ab1cce01a40e585d10ec6148c2878e61037210e41458a6d0156398c25a89d68397361c0098e5f02c606bc0d58db7006e11c40588e2506a20ca428781b99cce00e4730843914da398c3bb80491a221dec4eb82eb096a0e420d7cdb7016238940f6815b00720f0411385230a320d6c6a380691ccd0596688802f00a631941e383c9078a0f0c5d98e631cc2268486f8ee082c7004c72f815b02bb00840a1c0f500e904fe06a8a8f0119004e00980cf887e399a009cd870026344402d847d007603540588e2502b6043c11c87450d9e1b5c7e1858b0db61b4432081b909a206ac161863b078220140ea8e5d224a20fc16340139b0e033c02380451c9236dc73385b508fa00ec0588e25021e04fc37587310ba6004c1f6413f88fa03540588e2502b61b743a58641099e06ac0d8858b02d63822067c15b007201f46c3847d01aa399c0678e6904961d2c7cb89cf08963982067c0b11c4a399c0ad803900fa361c14e8e49019e3824035847d05fe04fc39885d30e320ed43d38e62827f1b7432081b102c9043e25184a11cd20bfc73240cf8162389401c81eb019e126c2518ba702ee082433c8e68819f02c471281eb1cce16d423e803b01aa056c06782430c82162c36e83c10dd61cc40de85d307da36dc009c01302220972067c0b11c4a07ac010815b007206ac114858b0a5a133c3fd874b1b6e1cc408783ec8163056c0588d1101c6397c0678d8708fa04fa067c0cf1bce056c0ae8db701623444022803901c6397c02b8e61076e10cc01080db027a3824077808100ba005409fc0cf1bce056c0ae8db70162344401c80e31cbe015c73083b71cce0a7472485d308861cb200ace67007211d404f82c3053a302400a8e491cb60f841f1823704b5005614e8c091c92396c02085b5046e005209ec0f7026e04f40d581c109e2361c23e86e0819f399c0ad80cf0162344406d81f30a1e038c2868e611cbe399446c843519a216347cb874b0902133c31e84771cd2037473140cf816234440ad80cf01c6397c7048db70a1a399409f844b1cc2236403080db035a075c0408cd10e6e1cec7cb8f610d923e6c1438385042104fe6db803901c608046008ca90042072c7338e490a1a397c2da803f0a1e398446c83b7086a21bc0a18dd881c71134024829d1245033e07a815b016234440228039004229f428d807c81630804035871f0a1e02c205dc021027502c6035820106ea236473081631b6e1c7c07a80d702b6008403a8e5f18a200d4521886e80f7008409e4039884e101c73280e71c4a16342508417019e02c426787490db601ec0468039005e392414e8d1080f7038c6db80e71c4a01ec05d81ab035e0e8a058c47d0162397a071c4071cca039c712858d0942105c06780370366090c72f80b11f4a0232058c07b017e11d423c8c9b1cc501ee29e807b01c638240588d87035e0fe2058c4070162199429e80e30aaa158434b872b1c1201ec0d580df1c4a06b46db80f9218604fc19b83250481038e03d81ab016202ec881407b81c601ea072c15f1b6d038e203842080f701ec71280e301c2361c203841b1cc901ee0708d87080e399425080b1082e033c100858d03ba039472e834d1bce090c72f85770eaa1b7c54b870f04a2083c6db807b0e3d090e23e8fa50c8103962038e6503ba163410080e11b0e033c272820f01ca344438f850f04863982272c4071cca07742c684a1082e1c1c38787510da215e424086a10c76284c73444e18a163982203c0bf017a101c2f38e24880f11ac203407b804203e403d446b8a1611ac730449d893a398a1d1c3a31c1112b67cb8cd08953133c7618cd08163281c05844939c1242a4731446b8a1a113e0018de688873d74668424b8946092a058c0b1084339942c683f981ce3892058ce65016239840708d8707f23894071841b8842106c731442181c6344401784a1082e1d1405f847508fa3ce472f43f9880e090e0ee84a1082e033c05f83f90e961d54267847508f211f47318e5f0486326a1fcc06b0402105c6318c651f2e3f0c63f815b0e3e058c6db80f50a1233446228e5f076a140442b89108163109c73283f9080e039c2218e630162128420b80cf08421b3436b87510da2124a210c06b082e1082221c4a1082e110c3a58fc301c2039c0728d871a2210862108c7e8887105c06784cf08f2109a1fcc3f9084f03846c344218a1e1c7a1fcce650942105c067807f0a1e379c02e81e707f1106e688802f0942105c86a43f98dd2390c3a3853d099e11d423c83f8882f399c222840781ca34421fccebd1cc50f5673083d18872399a1d9ce5f0763110c73343758a1a1c7a1b8c50d1bcd007e00f904e869f0d8c3c242a98cd60aa20e8c4cd1d35030606081d08683)) (q (ReplayFast.packedGroup 6 0x130416b86f510b21b6c18a8e2480b30f142588c0e80af42146f3402f828e414437c401f804204da003c007003e149428c80ba803f001c2c58013007206ac0178d870096070c0e08e251c1202040eb80711cbe036c107870b1f86051c6888057013a007c7308de700c20edc24f80ef00b101c603880f31a2101c60178d87038638940e08e0903ae001c2c580130356036c107870b1f8601c4634407588ea121424e84ce80e31114733402f800e06ac2c5807b1cbe02dc688802f1c4a01c470480f7007610c44d083c30e7e09e42928074807703440098c7f00761b4c73286c9158d01c60178087000e15a46c8402f816e3444017807b1cbe014c0d58007002606f470480f51bce0594080807108ea20f2080c50f134103d607781df00261c8c688802f01a21b645f7808d1cc611d41e2883c816f01ec0798e5e80f703540d580070b1600e403d805702323984218849f048501ee0d580130b22344200fc1190a5a007a038cc7f01a223c2022cf5d1eda106400881448077036c009802f18fe1b3c36986db0d9202345f78a9308ea124a00fc0f5008a05a403d4007800e14a400f40359a22004c39a401f800e10c403880130072007c71280db0076397c01a8d1100ae01147308021076e29f409e80f51c12379c4168cd080b3036c00986f104861c3c6c386d1002a133a01ac035002600ec72f81470da61b2471280db035616446c381c11c12075c107858d08d6399201dce25007605746f3403b800e111c730844d0006344201ac0710175007e003843100e2004c01c801f1cbe014c22684471a22398401a80b702723b2473280e91bce1e242c940359a22036473080130356070c0de8d871c1200bc63f86cd0d9e0eec36d808d17de11d473183c5137609e403a814301d2379c0ef84ab032a429c732401f800e10c40388039003e344402b8e611cce00841db849f027606ac0e18d87007611f4320813f01ca1b7405487311265007e00980390069001e0098039000e397c08c8d11003e38940bc8035828e1b347ae8f6d19a239842878de70d3e38240de8100803f00e408c8d11000e397c1d88013006a04b403280590a56007a02cc05910bd04b601a801f00e214ac09d403580720464688801f000e397c00981ab006a16446c3411982f6403a01ac09d0356080401c8c65009607040e48e09023202040eb88b708de036c0098d1100b600d40a387b90d9a1b4c1cc86c9041e130c37482d715a20a8a08cc2e117b5035e8178e66803f001c72f8071002614ec765817b02da38946888de701ae00d400f80710a7605ec68880070765007e03786cd1eda337a003c1191cc203cc688800702f205b42278e24800f01c407980071bf20f2420584710026318c63289ef20ba14ec0c5801f024503ce0bd80e2800f344408c8e61002610ec0038e2508d6000c7328de70b1a05b445740078026046473087a11db6036421d849f08e2014c0388179000e04e480681c30dae31fc6c3400788ea11c408c8e6100a601c400980392106106473183b5000e2f44241877712f601bc6c385a90d9e03cc36d8e09011a1a7c0d58ec91bcd0466029807118c6319439783c3081a11d40968e09023204cc01280f901ea379c0d785a5182d06be1e18013109210bc81d87431cc6032c24d8e650d3e150437a83bf08ba0b046254133804239ea08cc07100a61cbc6318c65026604642de8ff2823300e408c900f054504ce03880530e5e0f0c01588610c5104b603880530e5e03dc38e83c3081a1844096856f03820cfc875412d80a61cbc1e1840d0c22008465640f381ee06f41168065195901c628d807081cb0edc39b86c50ba60a7472440b18162433c47340b18bd60e4a038c0b108ea147428f80708163147c2808e5f013a13c40098039115e403c6888035028e1b343678f6d0d8a04b41f38e610022142c45d850f1cca15d40a28de6813b00e421984411cc2015c68840718a02397c0838013007211f46c38ca9013a3444099844110f63a1c45c4013802601c40588e2502b600e407285970451004e0ad803900e202c471280e50026089a072c0b11c4a07bc0f68356802703cc2c5807101ca398424f8013016238940ad803918c6319410c81931a22268406c81af0bb63a3c23a804f099e397c39c874a835f3194631803902b602c4712801300e203cc10c82d30389064e3b589411fad03ce0388013016238940ad822b113e02c4712803902b601c411481ed1bce08ac0098c651a22057c4c18db680e303947308013016238940ad80390386071c6db81931a22057c6f381ed00e208bc0d78e5f076e00c407941af98c631940d7894880e3004c0588e25038e318c63285990d3201c472f81af809e12344194071802602c471281bf1c12070c6db81931a22165473281e30b16057c6f381ed006203944d080ed010239841db80d9093e01c47b487450ede1b5c16b8477149a1b441d08e6309aa12d43108e688327004c0588e25038636dc0df8e0901da071c0d580e51cc2127c6318c650086064c2c585950b32399434c87530a82398c24488328327056c0728e61002602c471281c31b6e064c0d78de701c6397c0df8e0901da071c7f68e6519a241fc39d41938026010c0588e25038636dc0df8e0901da071c0d580e51cc201846318c6512920e9414e830305fa20cc72e8e49091a00f415e8e5f0326) (q (ReplayFast.packedGroup 6 0x14f402b8e650a82382402c81ab037e361c01b80910d760b0c11982ab17b2396a02cc0091c4a07ac21881a30032214202bc05700120bfc71240579cc2000c73183bd094a379c01f809d083d010e0018e631cc2379c01f83bd094a107c0038db701d6004c01c859321ae399472e8301013900fe0038db700261cec76d90da806b379c73080031cc6001c6db80131a2200c44d08035210500460088de6806b1cec8068edb0dae336c260401188ea000c73180091c4a00e423c84771b0e397c0278ab91f4e01cc0d58e09002203643008d108023077c0038db701d639840048e250006398c00886f5152e3d844ec819505ae150473281f1074212ec73482dd059e396a008c1df000e36dc00984c0801300246c380350022017402d8de700b23442008c0110b1a036c0018e63094e077404280071b6e004c01f875b035606b470480db0006398c00884a703ba02140038db7002628643c78de6807f015c6f3803f0a1e00d40048d871cc2010c4d0805982e232a2021c0031cc60ef4021403f8012361c01f8e5f009e00442c680db03ba15c400180071b6e004c01c870b041e06ac0d6809b1b7a382416782d101fa32cc03b82530aa5015e0048d87007e397c008858d01b607740098057152e1c2c10782130356105416d839a80af001c1288db6807f00d40048d87002216340018e63094e07740038db700260ee423b802f1a22033c010803f07ae036c267874b0e9a1cc436483e7041e044c0d58e75135900d6008858d0006398c00980571cc200d472f802f0896344202bc43100ae00d472f40578006398c1de80110b1a036c2538477099e1d2c021cf97188900d621880091b0e00442c680db03ba004c01c844d006a1c2c3a5820f035601d454440119cca142c73083d11cca142c73080031cc6001c6db850d2106017c6f3400d807218f437d8e688007004471280031b0e00260038db7036600ea001c0111c4a003473281dd00b20044712800d1cca1634250805701b6122424384750006397c009803918c63194109839900121b343a38147099e134c68884310c76010c65481890a560a02006c4e10022389402c8475000e36dc0018e5f00260034704808101da075c0d68087011a01ec038803905ae03340fe8e5d05b60b3c07d82ba811b001c008800d00b2121c0e640878866127c1db806101b600fc3748f9b0eb23d5c377872d1f2e04541f490d90151003603d80710006397c219849f0022389406d8013007207dc06682d70a1a379c0ec800c80f701640018e5f0866127c0088e2501b611d4732858d095101c602c80031cbe10cc24f80111c4a036c23a80071b6e004c25984631cca015c0ee858d041e133c0d581ad0e8e38242558cb31bcd01660088e250006397c0038db700b2142c2868e611bce127c219886f00bf3b7412840598022389406d80031cbe004c73281dd0b1a015c10781ab0ed634440a380090d99015e0048706802b031c68880d900b600e42e88e5d03ca043c60391251cb500460018e5f0026002436681471a2205fc00840098006397c7ae8f6d19a2398428580091cc900460088d870006397c0038db7008632a4218844b1cc2399c03083b719a2039423a80731c12020407680148023000c72f80071b6e00440bf80571cc200ec06a847d19a2127c21981ab03623e5c704874b033205aa02bc0d50a1e379c2858e650962000c72f80071b6e00ec0d88e0908fa015a008c0870006397c0098d1101a200442858e6500123b6c36980d6802334440018e5f000e36dc0098e6118a2254c3668f5d1eda21bc05988d909820dc2001c0030022361a02bc4a100e1011622f806e807703540038db7006e004c01d8d11008a398c3998bee808b0044022403b808a001c6db860101c638940b88de70076035401b8056808b397c00985911a2201640228e6080b3190425686dc80af11e41288a410119011606a80071b6e00dc009844b0a16143c7328de7001203ac37a86db1e6a190404681171cbe11d427880490ebd00ee0088e628013001c6db80130a1e015a001c4851bf600e4242804f15120f14009883d00062f44202851f0a3a030c09140039cc2013c242803915123e9c1e280071b6e004c218844d0a36344473384130062036424f8a3700de002436680e91eba000c0b98de70a1a39aa008c013007201fc0228431088e11347308d111276399c06c8c7f093e1b347ae8419083a00444eb8003096a379c2868e650076389402f8390808b016403d8d11008a147c071407b81aa01ec730849f000e36dc01b80130f4201bc38286cd0d9e3d7436d84190022000c6f3850d1cca00ec71280ad1c12078c0d88c97011a14f423a8f228077001c6db81b30b1a00ea056ce6100f6035400980071b6e00dc037849f0d9a3d7420c80110006379c0f9850d1cca018403f8039016e12d4066805f80be0b5c0568e5c816f398424f8013000e36dc01b80d500de1b347ae841d013b275c733400380261e8476d80071b6e00e400190d70b26389472e8e6505d2063a022cbd11b0e01ec1e28e61093e00e4024807d081a11d40038db7002618040b88e251bce0c540ec80450db101ee1e280071b6e10c44d0804914a21804071851f081a361c712817108ea0c547e28de680b3142c73280591bf612c423a84851b0e0354250816300e301fc0038db7002600e407581e717ba) (ReplayFast.packedGroup 6 0x31c067825506d2034432386751166148c68c828f0a3a0a8c456871b19522fc4016885e81a322ec45080d1116e187435283871121034672b80c6819f00840098fbd1121031e36588b88183262444a406183d6018205ec36707e502e61b384d6816f1b2c4f640b383ea2f9a054c04703fd029e048809d813a22dc05485231a3231dc34780b3014e31b42e382551f7a02e2053c09d0a4614740598d190d1e3c0c63b836907ae02dc8498d2b0a6620242668e73014e18ac027859f2029029e45b80b9014e0ab47d88a5a817301cc4f98a05073e163466340b784aa3ef468689fc816731dc68c868f06d2148c04e88b7158a283452f889915ae02cc2648aa71b3e2f0a059ca0d06363c0c5598add1e8621741988fbd055a246c083825512ce28842e382690c5502a605486cb013a282c05689190a3215a4505831b15c60cb455883310166041c3948613043a07344b2826715b502ce18d88b7065a0cc47de872904aa34ac05589f70cea3f841128a5c815b0c6c28c8c42815302743658a0b063602a448c885d06622ac405c86708153027445b86cb15b62b8c505831b158602a40828aa51e6e0cc455d81070d0a200c1578780815322dc56d831b15c61ff4400832d15623ef419887290216044412a803d06ce0554054834f20ee0d0a054c61d0156133433a85a31e8624746f98651046e0e3426d8760814f256c7f08962813b395c06183110d962b8c505891911f62972048c09d14ae024463b8acc813b02745018acf070e0e641ce8b9910ce2b3429588b0813b02442918acc81232e64567408d8d96274c2938889011a274404889cb13aa18747e489ac81231b2c4e9809101370da444c40918d96274c04689d11112273430d83690a4e13344d685f11d3502363658e5713a5021e305815280ef3e8479540738d9628d4293807300ee28d40108ea9132d01de010899700e601dc004852b1f26225a039c073140209540468a33010e17ec2f88a35145e34bc695408d84aa01cc7ac8a2f1cae38a451a408784aa28cc0438a2f00e61b2c6958d2f1469021e7dd8a3080f715ac47740778a3a1b2c51a4073945a01cc51a8df7140101d61658a2107ae041c5e54073940228b472b8a330bee14742db800880e32ea416a406f80d24322030c1bf0c65017e03480aa8093043449c4013911a14744468c770a46004a022c61d1111010e2ff88888077182c01d866b033500ee29180490a4200ec30586b10d9601844b0804302fa16fc19c85a7137d010e01d86cb0d62010c0228c8300c2017c29280210b3615946a383d700e201bc4dc880715cd01c64448807164101be22a84f9160d018601d80210d62182c32180710a4a010c0228c830d96166c2b28d4702761864290804900de26cc0308ada80e3182c8208f2301e101be6e4844519d101866a38e9c80bf252c4988455123d016e09a88f280b300844d94057a0921702024c521008a00ec021860b0d620a742e08f550b4e0124494840c808b16042c181768077148c01d8521018500ee01d80e1008a41ac04d403b8076010c35888870c163d642b384950966085a01dc043110e182c3588a8700761182021c6b10086165c14d829d056a28aa022c6b104c100564dc89f1002a271a021c60b0d62165c137403f9182428c434403b8aba0db201cc95913220e1c4af40378a1a284201acd470be500be33585d880470e0c49640159eee2222009c87910ee220c009887d098a005443d4013911a008c4418013005e22045e6888e805f1a142b08f148047222c01188828027004c44140238a4e132c43d40138416004c00ac5271119004e105887f0e9e080429d887b098a21f4009843f099613e444581070d56183440a8643111221b430c8588802721ec262887d0b6e221430884cb1116004c451908d1101004e35586270ae2004c4408ecd07ae0a6c85a40139cd609ca008c56f01320304033400da1c2008a004cb0f0012298c1cd83871439002663b8ea51619001e05e82eb21b9000e00681630026000c6888e67088a001c6db803101b201bc3668f6d1f8600340048e250072130434f81e71c12399425b801510b1000e00680091c4a000c009844b02fe18046548e5f1536124406788aa801b39840018e63000e36dc00983d52106403436b800d1a2200c4472400d805e06ac01d8d87001238941ea800d037e071c7cf8039031100360038db7005e002471281ab0076361c0df8e0901da071c00881ed1cc2000c731801318c6319484187371ec2003405380d9032a34440b78f9f195231e406e894906223c4c73488330a4e399c3088d88801b000c7318e612106403436b802f001238940d5803b1b0e071c0df8011000e36dc0098039205634447cf8c79001a11d4181809e801b002471280110006398c7309083005e06ac01d8d871f2e1d2c39b83bf037e38240f684a520e21344732800d1ccd00be0088e61001238940018e63000e36dc009802f1d9e34444d0803101b20112017c0091c4a00440f68e610006398c01c8c6318ca162c017816f006a361c06a847907a23b1201ac76b0326122c73a402f8006398c73084a51a2226840048e250006398c0038db7002600c406c802f00de397c36b86d1099e11d423c8ab91b0d004601a8011000e36dc6f380eb0006398c73083bd094a01840048e25010a00fc84180430dea0efc36d8cd708b6))))) (q (q (q (ReplayFast.packedGroup 6 0x238c3da404f80421f0c3d287da806f1b2c055401f814e26ca00ac51b0606023c038804f0a3e007c12a812d0a3a005426f866d00c21bdc122812f0282167470683cf2166125c01b838f02ea2a6c19c8aa5012201a42dc403780e2007c09684df0ada19b400a851f00c2091402781410dee383409783cf0f2e14740a28ca90afe0a540e78351006e4112038c04f0a3e007c096851d002a137c336830300e21bdc122812f028238341e78519011e0a741158144811f0a6c00f40718a3208ac030829f071616ac03480ba80c302a415a404f803e09ac00f829b002a013c14784710c59013e00f851f09be1a2c75f804f00c2009c03882b50526007c28f804f21220182038c2950f29018626f8071011e1464030408f8d0a196c05f8c01056a178c1a3834b0d8101c6345865b09be14642818061017e403c5b782b480c31a1432d846919622f4c380404f8d0a007c00a842b085a3b8c234850f0afe013c15a401f8a3e146c181851d0a32031400f80610a3a04f2030c4fd025a19b40308ca9081e023c34c80710569023e28c851d01ed018626f8061025a19b416a88ff05aa0b94342877f0bae1d74771849480c3007c28c812d0a3a005433680610ad61854271808f0dee19f42d7824d01ee0eb41d390ee811f007c096851d011d018600f812d0a3a137c07785030d160184059809081df007c096851d002a03bc047c13f011d03be33688bd0ded02ce3c086cb15b625844ef8f2a811f137c34582b31212140a030c01f025a005426f866d0dee22f48598503011e1a5c4ae8060811f005437b801f025a137c33690b30a060ce434b8893003a018200fc51d003e1854307808b8a32045a00fc01f0036012c315401f8cda022c00a801f09fe1bdc28c851d01661a62045c01f11261404229854306f2010402e808b00520ed43158feb024e0c2438680ef0dea1aec11a823708ae29fc29f408b856a1a140458ed9011e07f4341408b856a1a1426f85171dc601c6047804f868e022a00fc501025a1474038801f0d16143c027801b0e220902027c65b11260ad4159834b0bc604fa00fc07102ae137c336804f026a007a027c04f048101c628c8157025a147400a84df0cda04c4287850d112601c408e81390dee18c42a6814705aa2ea40a4814304e1052617683030d6d051e44981670286051609f8e910e423a2c6938e950c2e38d20a1c30706c61ada09fc307001d04e612382b4823b224c2878519025a0054336813901320d542bd84530a86047415941398ada056426f866d05aa0b9461e862f039e0ad41d5873c80e304c42b6815902ae04b400a84df0cda1a1427a86f30aa61cac706892100e104d62b58710825b0cf428e8519025a2f0c09c412d867a1464309826d025a147467c85c6825b184c5df861304da00544c486f70b4e16a418f815706a604b42b5856d1f0a439a096c01513121bdc2d38613063e14640ab851d0cda2404059c12d01ed02c6058808c812f006409b40618b5e04bc027c01b0c710056331804f126a147428d851f027e01841958329012e15b4098802b002a0a6c14882d105f20c140e78467016630f41ab4015827e025c0988329065600ac183830305f20c1423380970cda197c26f85190ada04fc0988329065601840158107002a1adc169854c802b197c48983230632073c09a842b001e005204bc13f064614641958329026e197404b804b0d960bec338413f809e04f628c8cb702731b2c1838670802b19fc05583310029013e28c804f0a0204e4271876c82730c1c28d8138818b18543078116809f0ca428c809700aa0ffc02782fb02710186183832900c2025c28d813c812f137c30a8097018a0144315413d8a3204e628e811680c31464181851f17fe0182099c6cb0f510186030851d060604e4307851f0a36197c33e8ff10c2618d40998329065609fc01541398606197c030854d1749018628c876d0d221a3c32f866d1292147c09c80610e7a05640f7829106ad018634883290a3e08ac347865f09be19b403041398d221a3c19583290cbe137c33683af0056147c14d822b00c318ac489838f00c20f347f68fd31e7504d6195814b1fa606a2099c00f0cfe19c2096c9eb13c104762da809081ef0c1c35b40e99f7a004a069c86b173202ee2f7836e8033006428080ba80db0d8c3764019804a009c08e85291dd2104400c806d02b6055c07483671bca05e40bd81491c42342476d8e510da61114634401986560064012811906ce3d8c14a82b480db0d9c195815706a60094013811d02b603dc07485290e7e05e40bd8ee90cd60ad423a861100da33b467f8cf502921bd436d80d3025a3372036c47501ee055c07480330266126403686cd0d9e3db436d81491bae373c0698d5882670ad4335832b02ae0d4c0128611025b122c78489eb0b3d046633583f50b7a0c3208bc6cb0ce1045620083f10eda19ac21485a505162772087cbdf17c21a62080c75712a903f6009897f01ad03ee2f485ed116d03d601080b6816325fc039406f81620084006811100de146c00740b1816223ac47080f38bea02aa078cddb1a02057c6d840ed9f7a01ca072c3650845038e010899c81bb2d545a9406180c206fc57740d781aa148c03980d71136149c06dc4cb018d035e72b80d58d962272063c0c71169034613a8360819f15cc35440c7818e31dc45d80210026) (ReplayFast.packedGroup 6 0xfc479808301ae0fbc46e88e300f611440c3805b0ade307446985410b1d016e010801311e6020c06b83ef11c6061c03d845121ee016a041c08300f6114405a4083807e235c03c830b114d01ee03c88a7060623cc1f788f300422324059808f12ae182432585a30156359c792403f804201ec04180c5007e146405080e10069031600a8083004202ee6a3801312fe0352041c07b00f2229c35a8083017611cc10a814f00f2082445340bb91a61464464807b00f2229c46088f31b0615c45f540838a32020c08388e700f6230446483e101763084469408391e601e445382230ad201ec46081cd030e020c00a88c901763d2c46940bb80f2229c2be8d82810701e44538569044607340c388f30042004c43a905901a901ee03c88a70042004c1818875010601ec473408380f2229c05980830d6a19ac15486110eca196c4698bbb0b8a3d9446440b384aa023a054c3e117a9027e7d880d68107008407e80210a32351a03cc08300f20c1c47a408391e621d4010801301ae0c6c608838711ed01ee6a880d680f323cc010807b00f2020c43a8957208e035203cc07b11ce18ec479807900b624f479540838042020c0838a21002a351a041c02101f901ee010809f010603f4106810700f6351a041c09f11e601e402d8c590105027e479807910ea035c1f79047013e016c7a18607118a02aa04fc61111e6095469586c70156031c30d85f10c7d023e06b802101d10216083801080f301e447b4083a0ee02aa03cc07901a90206401884e80f30084009807911f621a203cc38700f2157c01081db002501e6010801300f2158c0ed407991920084009831b10ba21a2038c2c908f2181a027c9b9120e02244aa40298d96008401480790a3a013a014cbc700e200a40408b410f450206291804e80ff39640484029805201c45e3878c80f300a4054808100fe1e4c3d88b8b0fc101c60388081010a031403c8071010604745d0881e8107013c0388081010a020c04f8bb7011e00ec413852f166a206204fc081010a209459a8015102d023e0408085168a208459a852f102501e603880290102021405d879d0a921e62038c07101a2037c038804f01521fc403c86ad168220ea03cc07101521fc406f832d010201e441d8207011e213440e4079865a013c01480b300f2027a06fc02900e21e72068c0210f8d027e2ae8d8c80e302a4040808300e21f4c1bf87e880e301c404f804f0152034407780df16823df43d840df8102020c06f837f0fca1fb43d840df8f5e1fb403940d1810a020c3d280d116761f42068c0710f4a1f5405487c9013e00ec5a0807280e301c404f80bb968202a40278081010a020c3e487e91676238c3f380d10f6101c60428083176e01c204fc02901520204041879106fe1e4a038c04f0a4620d2014c04f0152148c1b4807100520204042807f1b32385c0e0835f013d01c6014807106d20204042807f0106366470b8e6f05de3a0c1c380ba80e300a40388085010601cc07b838306d239bc12480df06a103de04080850106047c7088e191c2e2e5c0f7836b01ee381208fc0850106047c17783691cdd047e042807f1b3a3a0c0df836b1c7603de10580d680530084014809f8f921e943d840298272027c0388029049204bc1cd8f5307061dc47f280df849e2f6204fc071178e1eb2014c02908fe04c2014c1390106027c06f802900fe364c0df8e2b01ee1fc4105811f0f1503de041809f01be00a403f8d93037e38ac07b87c904161dc408fc36b1ce103de04180df013e00a403f8d93038236ec097851d0fc20d7c29587b102221dd206fc09f0052020c06f81bf02720da488940df813e04b205dc1c10fba0d7c07b409f805201c4334832101761544601402980e2027c15e82bf019600a4607409f8102020c70981350106020470a809f107620d430e8e57106d027e0408083187e01c409386690b1a37fc0e380df038604f484480790912027c08f801d064e11b40c08ff0827b020404186811c1504d604080831c2612d409a86ab202104d60388669096a30fc0938081010604e42c68dff01be4224244809f003a11b2098c08301020da4705412d80fe020c1b48d8a818b00540964071818a1474010807081ef1e943e340c5804203dc106813101ee0314342856321d2083409e819d1fee021403f82d9028204fc6ce81351b4504fe342856321d203dc10680c5027a1544232813e8283020404187d311c6222209fc6850ac643a4106813d033e19a412f8912827b158c040807f01061f146b482f120c235c46b581310d421a7409e81358c3a04d43f5413d8fa640243f44131810a020c4228b3b10a903de09e80f7026104d609f885a826302040418131107503de342856321d203da038c081010601c45d087cf11c61eda038c081010601c43e6412d90562cd440e40c5818a183c8468135025a20ea09ac0c50c1e42340968134827f0e1c3ea40c5818a04e2077c7eb0102020c077413d8102020c3e488e300421ec209cc83b026b1f94040808302630dfc03940c58132031426487eb0faa0264097885b09922032097c08101060dfa096c081010604b43f1882b06fe1f3a096c081010a020c2a4854b173e1f7208ec015001103de0628081010613243f5885b01df0dfc3ea40c5810a020c3df40bb9a3636e40d440b3815e049a054cc77009d023e03c90ba80e3)) (q (ReplayFast.packedGroup 6 0x14c429c8a1b1f3a035a04ec207010620443658a288123027404888cc813b0084046892b021a02c2048c52b0d962caa047c0690736243a034cc770d9601a203fce57144d01a60348021138e24c4514831b002a023a034c06906222d0a03bc083056e2cfa037c0211aa2271a034c9790042271c0348b33167e0d3c05584af145101a612c805f9f7a28a202dc00910a6023202cc6cb152900ce0348c2a803f17a4079400f94a6293c30e8a4a800f001c0ac80c9001e1a5432c868d0cd219b414790c71ec60d642e881fd0b3614ea003c00f0caa007c0658006803f003c32a801f01ce0a3c066842d0bc5007e00786590cd219b414790c71ec614ec34a868d0b36003c14786550561003e365801f001e19a426687a919a5003e334866b003e003c2948ca10cde19ac334800d00de1ef2014c5290025007e019801f02ee1f040538a48803f00a400f86690542143c64c8c8f0006173c02f40338052007c1508659207d00a600f86590cd2016436580ab00b601dc12a82a300fe31d45d58033005203240ac8c0b06b205842e88c4080532eac32b817709361f0466680a70a2e0d2465582df03d232fc014407f80b2007c33486cb0156016c03b807f172a00cc048809d02ee029e25c8ed2813b1964064815906b22fdc2e881611859024632c865718d6307c21e80d90a2231bc25a8177047a3f4a03fc059003e19a436580ab00b601dc12a82a30b9e173403f8159069205dc3e080910066143c6518cbb05be07a406f4091974612e45d7407f8cd21b2c05585cd0b9e007c189865906b201fc6618301149101fe34686930c861a3434984b9042d01de183865900ee01fc14d8b91188e173c2e68c5318ba12e40bb815917e60d640b081ef185101fe34a866b0d1a19b4349866f05462e6c00189250b9e2fb46479105021d01de62d829b1931016600f86591ec5007e14c8297003e14a40088b9b088a326200fc297053219a41888b9b052231340198c9906260b9c03480ab003e05642878c8f0b9610f464e819119260364288401f8cd23264034805b0cb20d4c5fe81611fde30ca008c059003e1474008401f804201dc03f8091015a02743f9808d156a002400f801106d20a3c001823b1d9a263414183e507b2042c06a8716813b008404e89b5014e2aca04ec077002202d4554857318ee027407040b5814e01dc01089ab016a02ea021c3870ae6151478b80cf0c92010c1bd40bb8042004463b899c816b15cc04ecf7f013a031a056c011016a007c56b8077156e2b040088bcd041631dc52c407f8042007c03f89af155a029e04e8f9d018d0276295801080ff026c008407780220da40088c77002201dc00f809d00fe2ab204ec0111cae3464147869109ce04a411082f70a1a143c7f38ec10bc501de0088021136a023463b8021133a004413b839d041602d200fc01f060602742e48077101222dc05380fb0c7d02762e480771012008404e867504ee1a9204ec021136a029c56e80111cae3efc45b407f9f3a02d200fc01100fe395c00f85c9099a202400885b1073200841b480a7136a3e6401082771d0901fe0488011015a01fc04e896680ff01fc04840ad804226d403fc077116e03ec7b9401f803e00444ad807f012200844ce809d8f06395c07d407f813a038a03bce57002101962d0807680b3148c008401f98ee004200bc0bb01190046365805901d222dc00f8011024e2b8c0488adb12c2319a008c0171232158c00b891900222974505899303b5007e5058ae3002e2464196801114ba0e1c0f089651f7a096400f40178022297400b8e771585005e0568a0a802301944d980111232047c4b28017156201fc2d8812e802f047c4b280651366282c09680651366282c00880e9116e005c55284c90a322b0a00bcd9f002d04be032801e823f01944d980111232282c699811e8023282c07488b700ca26cc0088965025e2b6c098c31b066241647de8107030e095425780ab1a563c9434b86111ef504be0968964802301944d9831b01d204bc1988fbd020e09540088670825f01944d98a0b15b6008c181896480470c6c0118c1081d303a4183896481d300844d98a0b01d204b66a8809081d3008407441278b620cb400f411f802a2ac208ecfbd14950126024808c80c728f412c899a8057169c51b861304ca00ac03185c681031a1413d808081c33aec0708a651a321ab4004852709962952070ca691cae3ad2026c04d01c23e9c2e341158ace262401740ff822a31b207ed02504f9018632f8061189d03de308905481df055c7f440e98b62007a014c0292259037e014913081b700a432940d580521aea068c0290d85031601486bc818327ec03940bb935226da05ac52b018d02ce00a8b068143146c583408f90ba2c1a041c0830d96023a041c08311aa31dc2918a731ea62cb2047c52b168d020e3658b4680f71b2c0094079929e252c30e8950802700fc02d801311ad016e03c8311114d004e02d88f300f2229c47b807b0d66004c47388650156168c31180c107de1812009c0210026016c03c88a700f6035c18d860d0d6615ac47985a1011e3adc7638082811f23cc010801300f2229c03d80d710d203fc041c30b10e901ee47a803f11ba016c28d80da80b7008405d808311e60fbc06b8021002601ec22888c911c6061c02d856f183a234c2a0808f040225aa047c0210026) (q (ReplayFast.packedGroup 6 0x1c94228815d0a8e30ec014419d9f22008a0cdc3dd002106667c68022832f05a412c896c82ab061c2ad412f898a0042041c19f007d004e041801302aa3ec40974195a0ee00da0c9c36700f5064636590d280471b2c011408f8d96023a04dc6cb0135003e365800e80c71b2c03141318d9604c2024c6cb0091013e365804e82031b2c080418f8d96249a03cc6cb00f100d6365803480731b2c01c418b8d9627a20c4c6cb1f99060636589fe82ff1b2c474417d8d9638720bdc6cb1a8d05e6365819682ef1b2c4d241758d9640a20b9c6cb204505c636587aa82df1b2c2fe416d8d9627e20b5c6cb14f505a636589b882cf1b2c53041658d962bf20b1c6cb123d0586365894e82bf1b2c47c415d8d96266a0adc6cb138105563658a9082a71b2c4b9414f8d96263a0a5c6cb12f90526365895e828f1b2c4c841458d962d7a0a1c6cb153105063658b86827f1b2c580413d8d96294a09cc6cb16c504d63658b24825f1b2c525412d8d96285a095c6cb12b104a63658a4e824f1b2c50f41258d961f5a08fc6cb13e104763658914818f1b2c48640ab8d962542043c6cb12a9020e3658b8480531b2c483401386061b2c01088891316004c01182590239004e365802900762e045c28013070624740414013805224b40094083869e02aa014c6cb0026008444480830d66030c043860b1642031c01f8c310051020e3658b8517020d3c055891d0706020a009c6cb00422224009881b12fe292a009c51f0d96252c525802111120c6c3e580128237046c00840b38d96263c4c5861d1321011636589f1008a02da041c6cb06c602cc8778dc7023e425c055831102b2020c2668831084a0822059c11f06c60a241488299056a04942e183f108021db405941258d960c0c124802106c60c4408f9097099a1ea473989e90cc63d6c28d80131f3a23a208fc3630622045c308900302ae09ca087c8491dd503fe735803e81fb02fc07e40fb8c3a115463e8eaa81e7156c01f40e38ad6370206fc553007d01fe03f84fa81b30f6c00840d78d161a243158f3d039d008e06f80d701c6008a06bc93f01ae03cc58b811301b103ce28c80df81f6004c5a780e31506037c28d80f3002103ee2948011169e038c54180f389960c445b840e9870e076a011ca8306062a0c010898113b62db40118a3c81cf131428d801081c70e6c1cc8a2481bf2c5c0108f9d13b503664bf8a3c81af00844ed40cf8d962c8a042cfbd12fe09540424007800e231a063c0070ec902ee0038c16816b001c76840b3800e0c32056c0070751029e00390008143001c572409f800e091204ec0070ccd026e4f8831b14a5023e0398f5313f1020e30c8f0d0f51017e2b0803f80be31dc04e8011007e017c1b48ef314de148c2658a6a80ff0fdc204876c807f008401f805f1cae271468c86ad011a0274037c4cb002100fe03f806f007e017c041878704b23ef428e8a1a80eb17c4008403f8106023c04d803f002a01bc04f80090222332419a85b507c201d4574409f80be395c041809b002a017c29380110996028204dc08f12ea017c29380110996395c4bb4083813e020a037c05f0a46017c04d806f1cae2cc2037c09b00be395c03780110a7214c446880a19f3a2c12037c03f013601bc02f8e5712ee083405084c515d50286594830712e9026e037803f0142026c10680a7015a04ac00840ad80be14e429888cd0012049466440a7807e083431d809d0689026e02f809b002214e4298896f10e1026e265897480ff14ac02f406f80de01fc04d80a180be14ac02f851d119e3e74581409b8136004404ec52700bd026e041805f013a17c41cd83870136288a04ec0830586017c1cc836901361ae474d861d05e501fe0378b310106017c04d8b3700fe0adc59e408f8a46017a037ce5700bf1b2c04e808f014201bc59980a7015a020c0378b3300be2bb42d9835d167d029e05080a700de2ccc01089c70022095404e85b5003e02f40098cc90165029e053806f16662d0c2fb805f15da0f74056cc85167d029e183809c81432cfc0378b33013a017c5768c050165027601089c700be2bb40378b3312f20964197864d0b760f741f080a1002101de12c8bd480df01bc03b808f860e2d0a03bc06f20ee02ac514830314e23f84041406f807e00844e38979145201bc5a18131167d01be3058979007e28a403780ab0b4a05f47ac89b101862cfc15684490a7e03fa037c97900ee28a202fc03f0106017c5a18a2900de2ccc1068341167e25e415b80aa80df017c5a1808f00de0c2c4bc408f9452020c5388387007e01bc4bc81e1011d01be0378a2880bf00fc02f8b33041a184459f89791452029c04e8d2a814f12bc055409d84aa029a02fc08300be25e404e8a2880bf00844e3803f015a019c12a805e815b020c1528f8f167d029e0108fbd138d02766138b3e811f00844e34069898e004201fc03f0a4a023a01fc0690d96023c291803e81230f7c008406981062e64048808300d229c44988203102228a2048c523011f024472b808e812301a405386cb145200844e486cb126223ec041408f8122023c513806914de24bc10388110105023e0478069013a029e3658a70813b01a4010808f13ea243c4cf831b10ba1474070408f8106023c01088fd132a20bc048408f812202744858083070e023a04ec207013a020c40884cb0022) (ReplayFast.packedGroup 6 0x55c08b8f550afe0752019c4df014a33da014c01b02420064005851f00f6146c308848f0cee114400586110ad6004c28c803720ea30542b88e1f01563bec09c401b8a3e002c0108137020a002c28d851f004204dc06181070a32147c03d80210112023c0d7808c8017008428e81450ad603ec2b685650d16005426f8023016a027c01980290172006c051800b009e08ac0c3818d035a30e2019c0b5004a006c00984df028a1a2c0508037002a15ac2b680a3013e008c07d81a7005200cc0cb8c35062204ca05ac1450ad600542b680b504aa3c3c2fc851b0a3e01ec2b680150ad61594000804983ae04bc02440b5828a15ac00a856d004603ec2b280b5030e00a4073851f009f01ec06981b7036a043402740e78d16039c0d38a19030a029a073c395034902d60a2856b002a008c2b681930bb6315428d80150ad6159405a814b025e25b205ac0290ada147c03d856b0aca057c07380b482bf05a40eb8cce816b159405a819b011a081471140298ada00542b5802903ca057a0c9c1450ad615b40118193033a00a40f2c16304b202d20cec1450aca15b42b580150326008c019819701cf0964073808c83270054043819d002a147c0804033828a15ac00a856d01f6159401940b583362f52019c1e502ba01cc0198d850326081408680b483cb06346b28fbd009d023e4bf808e811302240b441ad80c604aa0cec97f025505160ce851d0a320514011808d1aa201ca0a2c51d028a008c0ce84df0a3e01ec1888f91023e057488089a68347020c2ef419d8a3a00540a285190296147c03d81ad1dde068a0cdc51b033505160a28519002a146c0ce81d980de052a0cec021002a071c26f819c828b005401184df029e076428c81450ad6039c0b241d9804207620eec1dd006d078e0638113024d045608a81e503c6268c0f441e383d215b40f28115024e038409a838703c507a62b7812d02ce3ec409f41e38d4e191c0f141e58ad204540f2857300e63ec40b541e5822a15b42b7813f026a008408f8c3100f614a409a80d91d99078e759801283bb004c0998fb883b33e4405b419f8042269a0cac5290121033604b803f032a067c066418b98ee0d8c181807b02661334010867b1ce6146c0bfc18b1f3a05fa0ddc363006e00842668e9b022e01d40f2418f830e06ca05acef7006606ea044c97f025900ce019812a806b095401087bb07ae3c9401183e1032d003600685190a4600d403d8303062200840ef834f03da004c0cc802312fe09640938c05025900d635a8567006a08642c1859a809b02440114045808a02cc12c81d8806b159c00681df0d6a08240ee8d830b360eac01085190a4210b409d8dbf0022370a019c0890259003618180210a4601ec006803303d607bc02680b5006a07b205ac3030622148c01081c6809b00dc35a81e900ea1b1c1fd823109ba2a1a01ac1ef0a4601ec006803303d600dc01a80b51a8204b201ac303009a0c442918021019e01d416683eb031e00d205ac303006607bc006804d0a460c4401081eb03be004c266813303c602d40388335058a00d20f7c523004201ec006803303d600dc181831103be184400981330b4607b40cc897f024e04b46a98cc883db054c0438d41025507ae01b83110042077c2968075039602da0f4c3110042079605b81df039500ce28c8032838b071474941e38cb61d9c64f40338622148c09984cd006e00cc0f180370622077c4bf8129198e04f20f1c5710042077c6c1813b1b9500ce18885230042078a006c52306060c440108023006e077c0f28033199e00320f2c1e3004607940a3880f0281079601187831ee6053a0f1c11f1ee602da0efc52303bd078608f81130155077e0ef8519004214940bd41df8d6a15a4111859b020e088c2b481cd03ee07762c0820883b3004c0599047001d075e0b4810d02c507560ea81c3002234120eacd03037a39120e7c11f021a02aa000c001066a013a06fc57101bd072e4bf812883930e6c08f838702b9071e0438199808a06620b7c43102dd004621c8010838b10dc00841c3887600420e0c441002106f62228010837317dc00841a58a7a06920d3c53d034d00fe2aa803e8367155c01f41b18ab200fa0cfc585007d06562c3803e82ab13bc01f41158ac600fa07dc55f007d025e273803e80a7014c04b40f79cae030a040c56b01ed010e294807a805f057408f802f016e0c2c7d889a6805f047c31d8045005e008c0098f2b08a2010c0ae80810a6e1aa4324857102aa0df2040c3870361010e009811f005e010c0468023184617dc2908010808700fc0cf811e805f010c342815d023e020401d855d005e065405b4081822a05a40ae811f011a020401480fb035f132405b40fb861620bc4d34081808604540b480fb010202da07dc4c90119010e00a803f02ba047c0ad84d901f60c2c01d89a70086023207dc11502d200fc07d815c832b269c7f0819481f702dc08f8013008a07ec07d83771d61045608f81af022a269c1068525005201ec48b815c835f06bc0d8c303134d06be0d780b7023e02340cf803f13120e6435b8b92835f0834014811f061600ec4d3808d105e05720ccc18b002606bc0ae8013023e06c44d3818b069e06620d8cc0d070e192460841af808a3ee401b41ad862200e20d4c14719c2068e1888148833f004c00a815b0ae6136479b81690c2a)))) (q (q (ReplayFast.packedGroup 6 0x7e352864910b9002e00980ab018e01e40b1838719c20b8c32286a9030e017c228800a8033006400dc135024e0084070800f1c3623ec0ad40198026003c00c861d0036031c010815d10ba078c32784f7066219346a9401b801e006400d811d1a66067a00dc0130c3a0e1c29b864503f61aa432484510ae241340c380f28033004c055813d21f2051c699801a801f005401e8019001e04d409f813d003e051c009804300e2008408f80450262008a00fc13d0042047c4bf81071f7a09546a0807b028604541cf820103a6073404a818700263d2c041801f00461c7485f401f8b623e0c10f80bd0371003e01080130066006408a800f02d203a4096400f80520094011803d0c3a003c1f08c0500ca09540dc801f017a01ec664802f03d900a6019811502b6049c0ba81da804b00f4019800f003204540158169025a25b41718ce1030e184c0148025192a06c2015c61d022a308c01583870c8a1a940fd86a908a219242b8818f209900ae095826d005500ce00c803d01c2059c0b68021134e350403d84c9007201a2015c6130c3a42fc695859d00562f8c019806c807314d40b5400f801e00640b3803d022a05b4009861d055a3ac43028607108e19342288571031e0e02007c03d0072005400c839f07360e241c38175025a00ec2d8803f01b20494009800f0c7e12fc23b80db18b21b8c0b7403f999201ec294806880770cb40118063015100e67d8803a8033008401f8019010a00ba00cc013004200fc01e801500720ab40cc804900320b1a024c013095e00da01cc013002a02cc01e803f028e0524010808705c600e408a80970c8a114406f86a88087004c15681731f62052201fc021024e005401e811502ba00fc095800f0086012401180630c7e012c0be852100e5012630885a51a5613b402b82630eda0a3c7988c1b0175010e007813d006e1ffc7858023070618fc308803700ea0f4c16680ef0d8d00fe09e803d041a008c01f8037003e3dca01fc20d004602640ae8127022a00fc025807300263b946e8403f813205740b6811504aa019c83082f900ce1dcc04c8a21073e041c10080d7175a0a3c1ac8513013900f600a8141002a03d400a8059022a03a4094403b8042057200ac02100ee072401d80770042010c01e804912fe0054417804e807b01dc0218307007e01fc664807b0a523ef4061802304ae25fc085803d06363b342798f8b09b6051c0b881a9018a20443818c7280870c1c01f8043024e04ac3dd81071d9a13cc0d1864f1f16008c30582cd0185010e01f8081024d00ee03b8021039200ec011804301163ef412c8307028d022e03b8fb1008700fc183812b0076010a040c807018d01de0b68021134e01dc0118fbd04b20c1c0a440778042269c01f80e1199201ec403811d0a52030a036c57101fd010e03b8022807f008402189a702da00fc021806d0292038469b808102cd01b60218021134e0f5c0b6806d1f7902264d380e1023a34cc0b640438086049c03fcfb10269010e021804d80420722021c043009a34dc03f808187ae0f8468a802280ff04fc7d8812c809b0084021807f01020224026803b01d9013601180ed009a1e1c03d40899f7a04aa040c021008601fc1eb82551eaa008c04882590a42052a03fc3d71f3a01ec03f812b1f7a09547aa8195004501fe08a83d7009601b612a82591eaa008a025cf9d00f60cbc18c864901360d9c5dc8ef9070640941468f171b420332021c04b07ae00840e480430122008c7aa8255195e044c0274043804207247ce8042809f02ac7d880c6809b00ec29a804c8097008409a8e1b02b623ec0934049832202c2023cd3302c100fe0bb897e806711544f240298c2619840aa81f91779004600881c31a4d009e33185e10972344a012c1b11ece00fa00dc021005d006612a82590306008a00ac1e10269002e2b881b2800f07640a740018a3a147c005800708060ff40008311069e04cc0dd4007800e01ec000800b0042137c00c8363062200940138503026e197411f815700da0a547f482b5002a04cc3cf801b0159009e00083110a32002c01390970315009e2b58116804b0004188800b0b8e006e28c800b0c22146c08b401980020d8c28d800b01ee146400380151e6204cc74681170c22024c08781c51a5100561a784cc800f146c003800b002a012c045861101c50056003851900162f0c08b4007979e002a000c00b00021464003804b0a36020400a40078002002c20484df0a061a5c00380470b8d00565e78116800f002c000840909be147c28c90b31786146c01080148003002c28d80190a322f0c00080c3022d0006005851b0a3e006428c8bc30456034c00381170c160e2c000905f063d0056069822b00f6012467181bd1b69001e0008015001600645e180a30a3e146428d807d0e3a03f41578da5022d000600a800b00322f0c051851f0a32034c115851b0042009401381570bbe001c05785a5000201fc27e80331126004c03d894d11b607540de8bd9194a338c4b88cfd058a0402000c51f001600840128019004e001c2d280371786005400985df0206055c051851901a608ac26f85030d2e171c03d82550afe0004078894d03ae073c23d8e1e8033002c26f801b024203e400c893700360484014851f0032146400580f902ae009c28d804f085e032408b8f551fee3fa2027c0d30456) (ReplayFast.packedGroup 5 0x1740f380eb029a1bd406a8235046e000c53f8d168023004c217801d004200ac00a87411092142c2878005000232a403e8851092218dc01981230022005c0608d3b17d204441c380288047004c0de81c11d16004c0de803d0a16143c000802b0e861d0406580bf005e12f400281230046008474c8e9b1c6a37c46e188cb0b1a00c40d586fc8047001401580010042014c28a8022807b01ac01dc0130015007e3ef803b1a51003600f80210bba00346d7401180220022003c021000200ac003403b8012037430f8b5a801b00341534039801a018201bc00d067500b6006802c800b3bcc0024035801a3fda019c00d204900be0068ff0805714ac0024029801a0382012c00d072d008e0068316803f0034115401b8c4e001200cc5230009005621780011b29004e2938004802301bc57f4009800a395c010800116c20024009801107ae2bcc3088c6d16b201d45b0863f0c362d72008c005001202346648010802700245b08b51012206e46428b5c802314ac46f400f86d20012003c00d0342001a006cc770009002e0088d21002206f47484007804208ac15c813b1b5d00160008021000a005431d801b038d00160058005000e0c0c0954005801a001c09380051082031a006c007001a00540118007001a01cc00a832d00c60954363806e801b002c181832d0016077c00380150c760cc419a8319027a04ac031800d069e3d6c1c1800e800f0c6c0038331000a002c0ef8190800f0014196800702f625fa003c52900de0052002c01b0016001c35a800d000a2412003c013004a007c00a863b003204c40034025803e00540378072803f0cb400a863b0032007c12a86c70026009403d81ed02fe04c40ee8127022200d2012c019003e095400986c7002a18ec005837304360c3c0bc8023063641646088187070619cc638402380e61324096401f8a52009200cc019003e008c012c07b1f263ef40934023802a008c142803701ca002a00fc015004606e438a401980460964095801502a6350403d85290235005600a83110015005607a8129019e011c09480150032021407a40198032008c0948021016e06247de4019802a0504094820d004202dc3088fbd04aa34ac01b8019002500560b280cf002600540118c05003600840c4401b8606002a00ac01300160c0c0a08019002a00da00cc14f0e120ab40944015869e002a007c03702663c2a005c015001e002c07a81810395002e007800b00420222005c015001e006400d804d0026002c012861d003d0096699813c803f044c19a801f070e0e24092885d100e042418e81510c9a010430183b90d7e03443828727173a19245c586ff0d45)) (q (ReplayFast.packedGroup 3 0x34940f3814d0dea1b6c1df88491a4606ac00284590c82270c66e84cd037e007a005c0010786015441481191d41002601580130006095401c8001004236545f68051014e055c27587d91086002428b81fd0049000e0098003001a002a003c00700de016a006c02b002632a4000802100361a4400685ad00590036002802b00260004010813b001a001c03a8dc311960742004c013079e10bc015802f194a142c0028023003d000e01180090022000c68440098a16143c01584b9005e00dc1ab82990046004c69287df1a52347435080088007004c285850f004600ac0108741002a10bc1da80111a3e33b46928ce50082) (q (ReplayFast.packedGroup 1 0xd5c19983508003000c14e8005004600ac00980010042002467280070046004c001802b04aa00e4004803b0a0e027c0058d1f19ca143c67680eb0a16) (ReplayFast.packedGroup 0 0x3c00c8001000a0a3c27480031d5a35140138634800700041478159006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32764 : (runProg 6 (evenMask 217) (s32764,get4 s32764 0) p32764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h58 h61 h64 h69 h84 h88 h91 h93 h94 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32764 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4507,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,(R Z5525 u93 93),Z758,Z758⟩,⟨Z1754,Z6200,Z1754,Z1754⟩,⟨Z2738,(R Z7297 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4791,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),Z5640,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1955,Z6464,Z1955,Z1955⟩,⟨(R u108 Z3116 108),(R Z7734 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z428 65),Z4946,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u88 Z1217 88),(R Z5752 u127 127),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 Z2177 108),Z6785,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3443⟩,⟨⟨(R u108 Z591 108),Z5301,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5869 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2432 107),Z6945,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4627,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z799,(R Z5559 u93 93),Z799,Z799⟩,⟨(R u107 Z1793 107),Z6272,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2832,(R Z7401 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R Z297 u69 69),Z4826,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5658,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6572,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z3231,(R Z7801 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z473,Z5015,Z473,Z473⟩,⟨(R u57 Z1254 57),(R Z5784 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6841 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3517⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5346,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u88 Z1637 88),Z6000,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u57 Z2512 57),(R Z7025 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4683,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R (R Z5577 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1831 40),(R Z6342 u116 116),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u88 Z2908 88),Z7461,(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R u71 Z327 71),Z4857,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z5688,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u40 Z2035 40),(R Z6648 u116 116),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3322⟩,⟨⟨Z492,(R Z5046 u127 127),Z492,Z492⟩,⟨(R Z1339 u94 94),(R (R Z5834 u117 117) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2310,Z6887,Z2310,Z2310⟩,Z3661⟩,⟨⟨Z683,Z5380,Z683,Z683⟩,⟨(R u1 Z1678 1),Z6056,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2608 u116 116),(R Z7134 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4744,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),Z5606,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1898,Z6404,Z1898,Z1898⟩,⟨(R u121 Z2961 121),(R Z7590 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4889,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u7 Z1148 7),(R Z5706 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z6729 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3380⟩,⟨⟨Z551,Z5252,Z551,Z551⟩,⟨(R u91 Z1424 91),(R Z5851 u127 127),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u126 Z2382 126),Z6916,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3824⟩,⟨⟨(R u7 Z719 7),Z5409,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z6132 u28 28),Z1729,Z1729⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7200 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4542,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z776,(R Z5529 u93 93),Z776,Z776⟩,⟨Z1758,Z6224,Z1758,Z1758⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7322 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,(R Z4795 u117 117),Z267,Z267⟩,⟨(R u91 (R u84 Z945 84) 91),Z5644,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1960,(R Z6488 u116 116),Z1960,Z1960⟩,⟨(R u126 Z3197 126),(R Z7742 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z446,(R Z4951 u127 127),Z446,Z446⟩,⟨(R u88 Z1222 88),Z5768,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6796 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3470⟩,⟨⟨Z605,(R Z5307 u117 117),Z605,Z605⟩,⟨Z1562,Z5956,Z1562,Z1562⟩,⟨(R Z2451 u127 127),Z6965,(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4646 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z806,(R Z5564 u93 93),Z806,Z806⟩,⟨(R u107 Z1799 107),Z6294,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2850,Z7428,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z306 7),(R Z4837 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1027,Z5664,Z1027,Z1027⟩,⟨(R u7 Z1993 7),Z6592,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z480,(R Z5020 u127 127),Z480,Z480⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5820,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6847 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3610⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5352,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1642,Z6020,Z1642,Z1642⟩,⟨(R u121 Z2542 121),Z7054,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4699,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),(R (R Z5581 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,Z6352,Z1848,Z1848⟩,⟨(R u57 Z2941 57),(R Z7491 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4866,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),(R Z5694 u117 117),(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u40 Z2044 40),(R Z6668 u116 116),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3327⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5051 u117 117),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u91 Z1373 91),Z5838,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6892,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3690⟩,⟨⟨Z696,(R Z5396 u127 127),Z696,Z696⟩,⟨(R u65 Z1695 65),Z6076,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z7161 u116 116),Z2613,Z2613⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4749,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),(R Z5616 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1918 u117 117),Z6420,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R Z4893 u127 127),Z387,Z387⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5725,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6742,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3386⟩,⟨⟨Z574,Z5261,Z574,Z574⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5855,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u126 Z2390 126),Z6920,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3868⟩,⟨⟨(R u7 Z725 7),(R Z5413 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,Z6148,Z1735,Z1735⟩,⟨Z2667,(R Z7228 u28 28),Z2667,Z2667⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z782,(R Z5537 u93 93),Z782,Z782⟩,⟨Z1762,Z6236,Z1762,Z1762⟩,⟨(R u126 Z2815 126),Z7337,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z272,(R Z4814 u93 93),Z272,Z272⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5648 u117 117),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z1972 u104 104),(R Z6544 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z3202 126),(R (R Z7752 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z456,Z4986,Z456,Z456⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5774,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u107 Z2226 107),(R Z6808 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3488⟩,⟨⟨Z618,(R Z5312 u127 127),Z618,Z618⟩,⟨(R Z1579 u27 27),Z5974,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u108 Z2481 108),Z6976,(R u108 Z2481 108),(R u108 Z2481 108)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4654,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,(R (R Z5568 u93 93) u117 117),Z810,Z810⟩,⟨Z1818,Z6304,Z1818,Z1818⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7446 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4843,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,Z5670,Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z6602,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3304 126)⟩,⟨⟨Z484,Z5034,Z484,Z484⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5825,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2282 108),Z6863,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3635⟩,⟨⟨Z657,Z5360,Z657,Z657⟩,⟨(R u88 Z1652 88),Z6028,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2560,Z7074,Z2560,Z2560⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4707 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R (R Z5585 u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z6368,Z1871,Z1871⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7529 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z335 7),Z4880,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u88 Z1114 88),(R Z5698 u117 117),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u40 Z2053 40),Z6708,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3353⟩,⟨⟨(R u107 Z523 107),(R Z5056 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5842 u127 127),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2339,Z6898,Z2339,Z2339⟩,Z3750⟩,⟨⟨(R Z703 u94 94),Z5400,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),Z6100,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,Z7179,Z2625,Z2625⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4776,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z905 84),Z5630,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6428,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3019 57),(R Z7649 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4898 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1171 71),Z5736,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z6762 u116 116),Z2136,Z2136⟩,Z3413⟩,⟨⟨(R u108 Z581 108),Z5271,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1435 84),Z5860,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2401,Z6931,Z2401,Z2401⟩,(R Z3995 u93 93)⟩,⟨⟨(R u71 Z740 71),(R Z5417 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1741,Z6176,Z1741,Z1741⟩,⟨Z2672,(R (R Z7255 u28 28) u116 116),Z2672,Z2672⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,(R (R Z5541 u93 93) u127 127),Z794,Z794⟩,⟨(R Z1787 u43 43),(R Z6256 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2825,Z7364,Z2825,Z2825⟩⟩,⟨⟨Z293,(R (R Z4822 u93 93) u117 117),Z293,Z293⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5652 u127 127),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1976 u104 104),(R (R Z6562 u28 28) u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R (R Z7766 u28 28) u116 116),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z467,Z5000,Z467,Z467⟩,⟨Z1235,(R Z5778 u127 127),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6822,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3501⟩,⟨⟨Z625,(R (R Z5336 u93 93) u117 117),Z625,Z625⟩,⟨Z1606,Z5984,Z1606,Z1606⟩,⟨(R u108 Z2499 108),(R Z6995 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R Z5572 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 Z1824 40),Z6320,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7454,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4847,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5684,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u71 Z2022 71),Z6632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3317⟩,⟨⟨Z488,Z5040,Z488,Z488⟩,⟨Z1328,Z5830,Z1328,Z1328⟩,⟨(R u108 Z2288 108),(R Z6881 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3645⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5371,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),Z6040,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7112,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4286⟩⟩,⟨⟨⟨Z88,(R Z4726 u127 127),Z88,Z88⟩,⟨Z882,Z5593,Z882,Z882⟩,⟨Z1893,Z6392,Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R Z7550 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4884,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1141 7),(R Z5702 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z6716,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5233 u93 93),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5846 u127 127),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2346,(R Z6907 u28 28),Z2346,Z2346⟩,Z3756⟩,⟨⟨(R u7 Z710 7),Z5405,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,Z6116,Z1720,Z1720⟩,⟨Z2651,Z7193,Z2651,Z2651⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4786,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z910,Z5635,Z910,Z910⟩,⟨(R u40 Z1928 40),Z6446,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7675,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z421 65),Z4935,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u88 (R u84 Z1209 84) 88),Z5745,(R u88 (R u84 Z1209 84) 88),(R u88 (R u84 Z1209 84) 88)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6777 u116 116),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨(R u108 Z585 108),Z5290,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1464,(R (R Z5865 u117 117) u127 127),Z1464,Z1464⟩,⟨Z2425,Z6937,Z2425,Z2425⟩,Z4006⟩,⟨⟨(R u71 Z748 71),(R Z5519 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1749,Z6184,Z1749,Z1749⟩,⟨Z2680,Z7275,Z2680,Z2680⟩,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4510 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z770,(R Z5526 u93 93),Z770,Z770⟩,⟨Z1755,Z6204,Z1755,Z1755⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7298,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4792,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z941 u20 20) u27 27),Z5641,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1956,Z6468,Z1956,Z1956⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7735 u28 28),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z430 65),Z4947,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u88 (R u84 Z1219 84) 88),Z5762,(R u88 (R u84 Z1219 84) 88),(R u88 (R u84 Z1219 84) 88)⟩,⟨Z2187,Z6786,Z2187,Z2187⟩,Z3445⟩,⟨⟨(R u108 Z592 108),(R Z5303 u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1553,(R (R Z5870 u117 117) u127 127),Z1553,Z1553⟩,⟨(R u107 Z2434 107),Z6947,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z4031⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4631,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z800,(R Z5561 u93 93),Z800,Z800⟩,⟨Z1794,Z6284,Z1794,Z1794⟩,⟨Z2836,Z7403,Z2836,Z2836⟩⟩,⟨⟨(R Z298 u69 69),Z4833,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5660,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6574,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7821 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z476,Z5016,Z476,Z476⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5786,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6842 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3519⟩,⟨⟨(R Z647 u69 69),(R Z5348 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1638,Z6002,Z1638,Z1638⟩,⟨(R u57 Z2518 57),Z7026,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R Z5578 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,(R Z6344 u116 116),Z1834,Z1834⟩,⟨(R (R Z2925 u104 104) u116 116),Z7471,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4862,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,Z5691,Z1076,Z1076⟩,⟨(R u40 Z2038 40),Z6650,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3323⟩,⟨⟨Z493,(R Z5047 u117 117),Z493,Z493⟩,⟨(R Z1340 u94 94),Z5835,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2313,Z6888,Z2313,Z2313⟩,Z3663⟩,⟨⟨Z689,(R Z5381 u127 127),Z689,Z689⟩,⟨(R u65 Z1689 65),(R Z6064 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),(R (R Z7135 u28 28) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4307⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4745,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z894 84),Z5610,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1899,(R Z6410 u28 28),Z1899,Z1899⟩,⟨(R u121 Z2962 121),(R Z7591 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4890 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R Z5707 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z6733,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382⟩,⟨⟨Z557,Z5253,Z557,Z557⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5852 u127 127),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u126 Z2384 126),Z6917,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3825⟩,⟨⟨(R u7 Z720 7),Z5410,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1730,Z6136,Z1730,Z1730⟩,⟨(R (R Z2663 u116 116) u123 123),Z7201,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4543,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z777,(R Z5530 u93 93),Z777,Z777⟩,⟨Z1759,(R Z6226 u116 116),Z1759,Z1759⟩,⟨(R u126 Z2809 126),(R Z7333 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z268,Z4796,Z268,Z268⟩,⟨(R u84 Z947 84),Z5645,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1968,Z6492,Z1968,Z1968⟩,⟨(R u126 Z3198 126),(R (R Z7746 u28 28) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z450,(R Z4971 u93 93),Z450,Z450⟩,⟨(R u88 Z1223 88),Z5771,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6800,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3471⟩,⟨⟨Z606,(R Z5308 u117 117),Z606,Z606⟩,⟨Z1568,Z5964,Z1568,Z1568⟩,⟨Z2454,(R Z6972 u28 28),Z2454,Z2454⟩,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4647 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z807,(R (R Z5565 u93 93) u127 127),Z807,Z807⟩,⟨(R u107 Z1805 107),Z6296,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2857,Z7431,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z308 7),Z4838,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1030,Z5665,Z1030,Z1030⟩,⟨(R u7 Z1995 7),(R Z6594 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3301 126)⟩,⟨⟨Z481,Z5029,Z481,Z481⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5821,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6849,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3613⟩,⟨⟨Z652,Z5355,Z652,Z652⟩,⟨(R u88 Z1649 88),(R Z6022 u116 116),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u121 Z2547 121),Z7068,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4245⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4702,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R (R Z5582 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1853 108),Z6356,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2945 57),Z7506,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4867 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5695,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u40 Z2047 40),Z6672,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3328⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5052 u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u91 Z1375 91),(R Z5839 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6893,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3691⟩,⟨⟨(R Z699 u94 94),Z5397,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),Z6080,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z7172 u116 116),Z2619,Z2619⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4750 u127 127),Z141,Z141⟩,⟨(R u84 Z902 84),Z5625,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1919 u69 69),Z6422,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7605,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4895,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z5729,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6746 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3388⟩,⟨⟨Z575,Z5266,Z575,Z575⟩,⟨(R u91 Z1430 91),(R Z5856 u127 127),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2391 126),Z6923,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3895⟩,⟨⟨(R u71 Z733 71),(R (R Z5414 u117 117) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1736,Z6160,Z1736,Z1736⟩,⟨Z2668,(R Z7248 u28 28),Z2668,Z2668⟩,Z4459⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4567,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z783,(R (R Z5538 u93 93) u117 117),Z783,Z783⟩,⟨Z1763,Z6240,Z1763,Z1763⟩,⟨(R u126 Z2816 126),Z7340,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,(R Z4815 u93 93),Z288,Z288⟩,⟨(R u84 Z998 84),(R (R Z5649 u117 117) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1973 u104 104),(R Z6546 u28 28),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z3204 126),(R Z7753 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,Z4988,Z459,Z459⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5775 u117 117),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u107 Z2230 107),Z6811,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3491⟩,⟨⟨Z620,(R Z5328 u93 93),Z620,Z620⟩,⟨(R u91 Z1584 91),Z5976,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2486 108),Z6979,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4655,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R Z5569 u93 93),Z811,Z811⟩,⟨(R u40 Z1819 40),(R Z6310 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2874 u117 117),(R Z7447 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4844,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,(R Z5671 u127 127),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z6604,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3305 126)⟩,⟨⟨Z485,(R Z5035 u127 127),Z485,Z485⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5826,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u108 Z2283 108),Z6866,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3641⟩,⟨⟨Z663,Z5361,Z663,Z663⟩,⟨(R Z1655 u94 94),Z6030,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2570,Z7075,Z2570,Z2570⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4711 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,(R (R Z5586 u93 93) u127 127),Z859,Z859⟩,⟨Z1876,Z6374,Z1876,Z1876⟩,⟨(R u121 Z2950 121),(R Z7530 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4881,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u88 Z1118 88),Z5699,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u40 Z2054 40),(R Z6710 u116 116),(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z3355⟩,⟨⟨(R u91 Z525 91),Z5202,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5843 u117 117),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2342,(R Z6899 u116 116),Z2342,Z2342⟩,Z3752⟩,⟨⟨(R Z704 u94 94),Z5401,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),Z6104,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2630,Z7182,Z2630,Z2630⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4780 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z906 84),(R Z5631 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6440,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z3020 57),(R Z7651 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4899 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1172 71),(R Z5737 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6767,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨(R u108 Z582 108),Z5275,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u84 Z1437 84),(R Z5861 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2404,Z6932,Z2404,Z2404⟩,Z3998⟩,⟨⟨(R u71 Z742 71),(R Z5509 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,Z6178,Z1743,Z1743⟩,⟨Z2674,(R Z7256 u28 28),Z2674,Z2674⟩,Z4485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,(R Z5543 u93 93),Z796,Z796⟩,⟨Z1788,Z6260,Z1788,Z1788⟩,⟨Z2826,Z7370,Z2826,Z2826⟩⟩,⟨⟨(R Z294 u69 69),(R Z4823 u93 93),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5655,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1977,(R (R Z6564 u28 28) u116 116),Z1977,Z1977⟩,⟨Z3228,(R (R Z7768 u28 28) u116 116),Z3228,Z3228⟩⟩,⟨⟨Z469,(R Z5001 u127 127),Z469,Z469⟩,⟨(R u57 Z1242 57),Z5780,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6823,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3503⟩,⟨⟨Z626,(R Z5338 u93 93),Z626,Z626⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R Z5990 u28 28),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2504 u104 104),(R (R Z6999 u28 28) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4671 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z825 1),(R (R Z5573 u93 93) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 Z1825 40),Z6324,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2878,Z7455,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),(R Z4848 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5685,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u71 Z2023 71),Z6642,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3318⟩,⟨⟨Z489,(R Z5041 u127 127),Z489,Z489⟩,⟨(R Z1336 u94 94),(R Z5831 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 Z2294 108),Z6884,(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3647⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5376,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1668 1),Z6044,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7115,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4291⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4727 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),(R Z5594 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1894,(R Z6394 u116 116),Z1894,Z1894⟩,⟨(R u121 Z2958 121),(R Z7568 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4886,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1143 7),(R Z5703 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),Z6719,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3373⟩,⟨⟨Z546,Z5235,Z546,Z546⟩,⟨(R u91 Z1421 91),(R Z5847 u117 117),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2347,Z6908,Z2347,Z2347⟩,Z3757⟩,⟨⟨(R u7 Z713 7),Z5406,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z6120,Z1723,Z1723⟩,⟨Z2655,Z7194,Z2655,Z2655⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4787,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z915,Z5636,Z915,Z915⟩,⟨Z1931,Z6448,Z1931,Z1931⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7676 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z422 65),Z4940,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u88 Z1212 88),(R Z5746 u127 127),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u108 Z2164 108),Z6780,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3428⟩,⟨⟨(R u108 Z587 108),Z5292,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5866,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2427 u43 43),Z6939,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z4010⟩,⟨⟨(R u71 Z749 71),(R Z5521 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1750,Z6188,Z1750,Z1750⟩,⟨Z2683,(R Z7276 u116 116),Z2683,Z2683⟩,(R Z4499 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4531,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z771,(R Z5527 u93 93),Z771,Z771⟩,⟨Z1756,Z6208,Z1756,Z1756⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7301,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4793,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5642 u127 127),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1957,Z6472,Z1957,Z1957⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7740 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z436,Z4949,Z436,Z436⟩,⟨(R u88 (R u84 Z1220 84) 88),Z5765,(R u88 (R u84 Z1220 84) 88),(R u88 (R u84 Z1220 84) 88)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6791 u116 116),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3446⟩,⟨⟨Z593,Z5305,Z593,Z593⟩,⟨Z1555,(R (R Z5871 u117 117) u127 127),Z1555,Z1555⟩,⟨(R u107 Z2438 107),(R Z6949 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4635 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z803,(R (R Z5562 u93 93) u117 117),Z803,Z803⟩,⟨(R u107 Z1796 107),(R Z6288 u116 116),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2838,(R Z7413 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z302 7),Z4835,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,Z5661,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6576,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7830 u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z477,Z5018,Z477,Z477⟩,⟨(R u121 Z1270 121),(R Z5788 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6845 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3521⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5350,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u88 Z1640 88),Z6004,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u121 Z2535 121),(R Z7043 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4691 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R Z5579 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1837 40),Z6348,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z2939 57),(R Z7472 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4863,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,(R Z5692 u127 127),Z1082,Z1082⟩,⟨(R u40 Z2041 40),Z6652,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3325⟩,⟨⟨(R Z514 u27 27),Z5049,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1369 91),(R Z5836 u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6889,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3670⟩,⟨⟨Z691,Z5394,Z691,Z691⟩,⟨(R u65 Z1692 65),Z6068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z7136 u28 28),Z2611,Z2611⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4746,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z5614,Z897,Z897⟩,⟨Z1902,(R Z6412 u28 28),Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z7594 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4891,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z5714,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u121 Z2119 121),(R Z6738 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z5256,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1426 91),(R Z5853 u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2386 126),Z6918,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3854⟩,⟨⟨(R u7 Z722 7),(R Z5411 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,Z6140,Z1732,Z1732⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7205 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4551 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z779,(R (R Z5531 u93 93) u127 127),Z779,Z779⟩,⟨Z1760,(R Z6228 u116 116),Z1760,Z1760⟩,⟨(R u126 Z2812 126),Z7335,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z269,Z4797,Z269,Z269⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5646 u127 127),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1969,(R Z6536 u28 28),Z1969,Z1969⟩,⟨(R u126 Z3200 126),(R Z7747 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z452,(R Z4977 u93 93),Z452,Z452⟩,⟨(R u88 Z1224 88),Z5772,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6804 u116 116),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3472⟩,⟨⟨Z609,(R (R Z5309 u117 117) u127 127),Z609,Z609⟩,⟨Z1569,Z5968,Z1569,Z1569⟩,⟨(R u40 Z2463 40),Z6974,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z4055⟩⟩,⟨⟨⟨Z35,Z4650,Z35,Z35⟩,⟨Z808,(R Z5566 u93 93),Z808,Z808⟩,⟨(R u107 Z1808 107),Z6298,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2858,(R Z7444 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z309 7),Z4839,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1032,Z5667,Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z6596 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3302 126)⟩,⟨⟨Z482,Z5031,Z482,Z482⟩,⟨Z1288,(R Z5822 u127 127),Z1288,Z1288⟩,⟨(R u108 Z2279 108),Z6856,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3632⟩,⟨⟨Z653,Z5356,Z653,Z653⟩,⟨(R u88 Z1650 88),(R Z6024 u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u121 Z2548 121),Z7069,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4703,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1859 108),(R Z6362 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2946 57),Z7509,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4876,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u88 Z1103 88),Z5696,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u40 Z2048 40),(R Z6702 u116 116),(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z3351⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5053 u117 117) u127 127),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u91 Z1379 91),Z5840,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2332,Z6894,Z2332,Z2332⟩,Z3692⟩,⟨⟨(R Z701 u94 94),Z5398,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1700 65),Z6092,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z7173,Z2620,Z2620⟩,(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4768,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z903 84),(R Z5628 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6424,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7616 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4896,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),Z5730,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z6754 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨(R u108 Z576 108),(R Z5267 u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1431 84),(R Z5858 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2393 126),Z6925,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3974⟩,⟨⟨(R u71 Z736 71),Z5415,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1738,Z6168,Z1738,Z1738⟩,⟨Z2669,(R Z7249 u28 28),Z2669,Z2669⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4571,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,(R Z5539 u93 93),Z787,Z787⟩,⟨Z1764,Z6244,Z1764,Z1764⟩,⟨(R u126 Z2818 126),Z7342,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z290,(R Z4818 u93 93),Z290,Z290⟩,⟨(R u84 Z999 84),Z5650,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1974 u104 104),(R Z6548 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z3205 126),(R (R Z7757 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z461,Z4989,Z461,Z461⟩,⟨(R u88 Z1228 88),Z5776,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u107 Z2233 107),(R Z6816 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3498⟩,⟨⟨Z621,(R Z5332 u93 93),Z621,Z621⟩,⟨(R u91 Z1585 91),Z5978,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2487 108),(R Z6980 u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4659 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R Z5570 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,(R Z6312 u28 28),Z1821,Z1821⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7451 u28 28) u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4845 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1047,Z5680,Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z6620,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3306 126)⟩,⟨⟨Z486,Z5037,Z486,Z486⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5828 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2286 108),(R Z6867 u116 116),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3642⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5362 u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1659,Z6032,Z1659,Z1659⟩,⟨Z2576,(R Z7080 u116 116),Z2576,Z2576⟩,Z4275⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4719 u117 117) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,Z5588,Z864,Z864⟩,⟨Z1879,Z6376,Z1879,Z1879⟩,⟨(R u121 Z2951 121),Z7539,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4882 u127 127),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1127 u94 94),Z5700,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u40 Z2055 40),(R Z6712 u116 116),(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z3357⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z5206,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5844,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2344,Z6900,Z2344,Z2344⟩,Z3753⟩,⟨⟨Z705,(R Z5402 u127 127),Z705,Z705⟩,⟨Z1706,Z6108,Z1706,Z1706⟩,⟨Z2632,Z7189,Z2632,Z2632⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4782,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z908,Z5632,Z908,Z908⟩,⟨Z1924,(R Z6442 u116 116),Z1924,Z1924⟩,⟨(R u57 Z3029 57),Z7661,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4901,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z5738,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z6769 u28 28),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3424⟩,⟨⟨Z583,Z5285,Z583,Z583⟩,⟨(R u84 Z1438 84),(R Z5862 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2411,Z6934,Z2411,Z2411⟩,Z3999⟩,⟨⟨(R u71 Z745 71),(R Z5513 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,Z6180,Z1744,Z1744⟩,⟨Z2677,Z7259,Z2677,Z2677⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4587 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z797,(R Z5544 u93 93),Z797,Z797⟩,⟨(R Z1790 u43 43),Z6264,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2827,(R Z7381 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R Z295 u69 69),(R Z4824 u93 93),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5656,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6566 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3229,Z7769,Z3229,Z3229⟩⟩,⟨⟨Z470,Z5007,Z470,Z470⟩,⟨(R u57 Z1244 57),Z5781,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6839 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3505⟩,⟨⟨Z629,Z5340,Z629,Z629⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5992 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,Z7003,Z2507,Z2507⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z828 1),(R Z5575 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1828,Z6328,Z1828,Z1828⟩,⟨(R u40 Z2884 40),(R Z7459 u116 116),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u71 Z321 71),Z4852,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z5686 u127 127),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R Z2024 u104 104),Z6644,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3319⟩,⟨⟨Z490,Z5044,Z490,Z490⟩,⟨(R Z1337 u94 94),(R Z5832 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,Z3649⟩,⟨⟨Z679,Z5377,Z679,Z679⟩,⟨(R u1 Z1672 1),Z6048,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z7128 u28 28),Z2596,Z2596⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z888 u20 20),Z5596,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1895,Z6398,Z1895,Z1895⟩,⟨(R u121 Z2959 121),(R Z7588 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4887,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R (R Z5704 u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),(R Z6721 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3375⟩,⟨⟨Z547,(R Z5243 u117 117),Z547,Z547⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z5849 u117 117) u127 127),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u126 Z2377 126),Z6910,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3800⟩,⟨⟨(R u7 Z714 7),(R Z5407 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,Z6124,Z1724,Z1724⟩,⟨Z2658,Z7195,Z2658,Z2658⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨Z189,Z4788,Z189,Z189⟩,⟨Z917,(R Z5637 u127 127),Z917,Z917⟩,⟨(R u40 Z1937 40),(R Z6456 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7687 u116 116),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z424 65),Z4944,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5750,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u108 Z2173 108),Z6781,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3430⟩,⟨⟨(R u108 Z588 108),Z5296,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5867 u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2428 107),Z6940,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4022⟩,⟨⟨(R u71 Z751 71),(R Z5522 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1752,(R Z6194 u28 28),Z1752,Z1752⟩,⟨(R Z2690 u20 20),Z7293,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4539 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,(R (R Z5528 u93 93) u117 117),Z774,Z774⟩,⟨Z1757,Z6212,Z1757,Z1757⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7308,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z247,Z4794,Z247,Z247⟩,⟨(R Z943 u27 27),(R Z5643 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1959,Z6484,Z1959,Z1959⟩,⟨(R u126 Z3195 126),(R Z7741 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z440,Z4950,Z440,Z440⟩,⟨(R u88 (R u84 Z1221 84) 88),Z5766,(R u88 (R u84 Z1221 84) 88),(R u88 (R u84 Z1221 84) 88)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6794,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3469⟩,⟨⟨Z599,(R Z5306 u127 127),Z599,Z599⟩,⟨Z1557,(R Z5872 u127 127),Z1557,Z1557⟩,⟨(R u107 Z2440 107),(R Z6961 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z805,(R Z5563 u93 93),Z805,Z805⟩,⟨Z1797,Z6292,Z1797,Z1797⟩,⟨Z2839,(R Z7424 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z304 7),Z4836,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1025,(R Z5662 u127 127),Z1025,Z1025⟩,⟨(R u7 Z1992 7),Z6580,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z478,Z5019,Z478,Z478⟩,⟨(R u121 Z1271 121),(R Z5819 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R (R Z6846 u28 28) u116 116),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3524⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5351 u127 127),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u88 Z1641 88),Z6008,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u121 Z2541 121),(R Z7051 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4695 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R (R Z5580 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1846 108),Z6350,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2940 57),Z7478,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4865,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),Z5693,(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u40 Z2042 40),Z6664,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3326⟩,⟨⟨(R Z515 u43 43),(R Z5050 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u91 Z1372 91),(R Z5837 u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6891 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3689⟩,⟨⟨Z693,Z5395,Z693,Z693⟩,⟨(R u65 Z1694 65),Z6072,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),(R Z7156 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4748,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z5615,Z899,Z899⟩,⟨Z1908,Z6416,Z1908,Z1908⟩,⟨(R (R u121 Z2964 121) u123 123),(R (R Z7595 u28 28) u116 116),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4892,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5715,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6741,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3385⟩,⟨⟨Z573,(R Z5257 u127 127),Z573,Z573⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5854,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u126 Z2388 126),Z6919,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3866⟩,⟨⟨(R u7 Z723 7),(R Z5412 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,Z6144,Z1734,Z1734⟩,⟨(R Z2665 u123 123),(R Z7217 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4562,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z780,(R Z5535 u93 93),Z780,Z780⟩,⟨Z1761,Z6232,Z1761,Z1761⟩,⟨(R u126 Z2813 126),Z7336,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z270,(R Z4798 u127 127),Z270,Z270⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5647 u117 117),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z1971 u104 104),(R Z6542 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z3201 126),(R Z7751 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z453,Z4983,Z453,Z453⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5773 u127 127),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6805,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3475⟩,⟨⟨Z615,Z5310,Z615,Z615⟩,⟨Z1577,Z5972,Z1577,Z1577⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z6975,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z4058⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,(R Z5567 u93 93),Z809,Z809⟩,⟨Z1814,Z6300,Z1814,Z1814⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7445 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),Z4842,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1038,Z5669,Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z6600,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z483,Z5033,Z483,Z483⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5823,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u108 Z2280 108),(R Z6861 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3633⟩,⟨⟨Z654,Z5358,Z654,Z654⟩,⟨Z1651,Z6026,Z1651,Z1651⟩,⟨(R Z2556 u117 117),(R Z7072 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4706 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R Z5584 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6364 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2947 57),(R Z7524 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4877,Z334,Z334⟩,⟨(R u88 Z1105 88),(R Z5697 u127 127),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u40 Z2052 40),(R Z6704 u116 116),(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3352⟩,⟨⟨(R u91 Z522 91),Z5054,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1384 91),Z5841,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2336,Z6895,Z2336,Z2336⟩,Z3696⟩,⟨⟨(R Z702 u94 94),(R Z5399 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1701 65),(R Z6096 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z7178 u28 28),Z2623,Z2623⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨Z163,(R Z4770 u93 93),Z163,Z163⟩,⟨(R u84 Z904 84),Z5629,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6426,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7646 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4897 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5731 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6757,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3412⟩,⟨⟨Z577,Z5269,Z577,Z577⟩,⟨Z1432,(R (R Z5859 u117 117) u127 127),Z1432,Z1432⟩,⟨(R u126 Z2394 126),Z6926,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3986⟩,⟨⟨(R u71 Z739 71),(R Z5416 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1739,Z6172,Z1739,Z1739⟩,⟨Z2671,(R Z7251 u28 28),Z2671,Z2671⟩,(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4575 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,(R Z5540 u93 93),Z788,Z788⟩,⟨Z1765,Z6248,Z1765,Z1765⟩,⟨(R Z2821 u117 117),(R Z7356 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z292,(R Z4819 u93 93),Z292,Z292⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5651 u127 127),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1975,(R Z6560 u28 28),Z1975,Z1975⟩,⟨(R u126 Z3207 126),(R Z7758 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z462,(R Z4990 u127 127),Z462,Z462⟩,⟨(R u88 Z1232 88),Z5777,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6819 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3500⟩,⟨⟨Z623,(R Z5333 u93 93),Z623,Z623⟩,⟨(R (R Z1603 u93 93) u127 127),Z5980,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u108 Z2493 108),(R Z6993 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R (R Z5571 u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6316,Z1822,Z1822⟩,⟨(R Z2876 u127 127),(R Z7452 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4846,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,Z5682,Z1049,Z1049⟩,⟨(R u71 Z2021 71),Z6628,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3315 u127 127)⟩,⟨⟨Z487,Z5039,Z487,Z487⟩,⟨Z1322,Z5829,Z1322,Z1322⟩,⟨(R u108 Z2287 108),(R Z6872 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3644⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5370,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),Z6036,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7097 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4283⟩⟩,⟨⟨⟨Z87,Z4722,Z87,Z87⟩,⟨Z873,Z5592,Z873,Z873⟩,⟨Z1888,Z6380,Z1888,Z1888⟩,⟨(R u121 Z2952 121),Z7549,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4883,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R Z5701 u127 127),Z1129,Z1129⟩,⟨(R u40 Z2056 40),Z6713,(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z3359⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z5231 u93 93) u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R u91 Z1392 91) u123 123),Z5845,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2345,Z6902,Z2345,Z2345⟩,Z3754⟩,⟨⟨(R u7 Z707 7),Z5403,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z6112,Z1712,Z1712⟩,⟨(R Z2635 u179 179),(R Z7192 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R Z4413 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4785 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z909,Z5633,Z909,Z909⟩,⟨(R u40 Z1925 40),(R Z6444 u116 116),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3071,(R Z7671 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R Z4903 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z5741,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6772,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨Z584,Z5289,Z584,Z584⟩,⟨Z1461,(R Z5864 u117 117),Z1461,Z1461⟩,⟨(R Z2423 u43 43),(R Z6936 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4002⟩,⟨⟨(R u71 Z746 71),(R Z5515 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,Z6182,Z1746,Z1746⟩,⟨Z2678,Z7265,Z2678,Z2678⟩,Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4623,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,(R Z5549 u93 93),Z798,Z798⟩,⟨(R Z1791 u43 43),Z6268,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2830,Z7399,Z2830,Z2830⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4825 u93 93) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1010 84),Z5657,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6568 u28 28),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z3230,Z7800,Z3230,Z3230⟩⟩,⟨⟨Z472,Z5010,Z472,Z472⟩,⟨(R u57 Z1245 57),(R Z5782 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6840 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3506⟩,⟨⟨Z632,Z5344,Z632,Z632⟩,⟨(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),Z5996,(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),(R Z7020 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4207⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4679 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z830 1),(R (R Z5576 u93 93) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u40 Z1830 40),Z6340,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R (R (R (R Z2900 u24 24) u54 54) u64 64) u184 184),Z7460,(R (R (R (R Z2900 u24 24) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u24 24) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z322 71),Z4856,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5687,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u40 Z2033 40),(R Z6646 u116 116),(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z3321⟩,⟨⟨Z491,Z5045,Z491,Z491⟩,⟨Z1338,(R Z5833 u117 117),Z1338,Z1338⟩,⟨Z2308,Z6886,Z2308,Z2308⟩,Z3651⟩,⟨⟨Z680,Z5379,Z680,Z680⟩,⟨(R u1 Z1677 1),Z6052,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2607 u116 116),(R Z7130 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4303⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),(R Z5597 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1897,Z6400,Z1897,Z1897⟩,⟨(R u121 Z2960 121),(R Z7589 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4888 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5705,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6724,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3376⟩,⟨⟨Z548,Z5245,Z548,Z548⟩,⟨(R u91 Z1423 91),Z5850,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u126 Z2380 126),(R Z6915 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3823⟩,⟨⟨(R u7 Z716 7),(R Z5408 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z6130 u28 28),Z1726,Z1726⟩,⟨(R (R Z2660 u116 116) u123 123),Z7196,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z4422⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5639 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6460,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z7733 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z427 65),Z4945,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5751 u127 127),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 Z2175 108),(R Z6783 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3441⟩,⟨⟨(R u108 Z590 108),(R Z5299 u117 117),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5868 u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2429,(R Z6944 u116 116),Z2429,Z2429⟩,Z4026⟩,⟨⟨Z754,(R Z5524 u93 93),Z754,Z754⟩,⟨Z1753,(R Z6196 u28 28),Z1753,Z1753⟩,⟨Z2735,Z7295,Z2735,Z2735⟩,Z4506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32764 ok32764)
