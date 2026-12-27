import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s38161 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483387450) (lf 882786895388983316) (lf 90117)) (node (lf 12013854883) (lf 7822176177757792567324) (lf 12013854883) (lf 12013854883)) (node (lf 7047012421) (lf 8855446060660679245876) (lf 7047012421) (lf 7047012421)) (node (lf 7449960527) (lf 1130525562596212762) (lf 7449960527) (lf 7449960527))) (node (node (lf 1138699) (lf 105565196288011) (lf 972862187813601306) (lf 1138699)) (node (lf 1044931881915957412) (lf 963856089278496796) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893198023) (lf 8265105217603160948794) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 16844980286) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 136348770959460) (lf 107763548684356) (lf 11879587985)) (node (lf 132504104607913) (lf 8855392010868080934952) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348821) (lf 116555346821204) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 8560027915313891016712) (lf 3490077) (lf 3490077))) (node (node (lf 33537319477275) (lf 12214550582) (lf 33537319477275) (lf 33537319477275)) (node (lf 171531867422760) (lf 94565114265644) (lf 171531867422760) (lf 171531867422760)) (node (lf 123709958095008) (lf 972852294155173896) (lf 123709958095008) (lf 123709958095008)) (node (lf 3318163) (lf 8559955859918876213260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 1106020) (lf 7453178242589612261398) (lf 1204359)) (node (lf 99517145063557) (lf 9150359765465805717532) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047094281) (lf 105565330898998) (lf 7047094281) (lf 7047094281)) (node (lf 132507124990184) (lf 1130534359092019232) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 112710479093893) (lf 963870384875814966) (lf 747687703466000420) (lf 112710479093893)) (node (lf 1351112876781576228) (lf 9150666010240467468316) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 6107603027) (lf 1117004870659801164) (lf 6107603027) (lf 6107603027)) (node (lf 137455329968348) (lf 1130531063107223622) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 46732801187861) (lf 10469802012) (lf 972874282441506864) (lf 46732801187861)) (node (lf 12282405043) (lf 864790096044785708) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867454570708) (lf 1080981565830021206) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211569) (lf 972870987127914504) (lf 3211569) (lf 3211569))) (node (node (lf 990879889489084564) (lf 14228652116) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4094074925) (lf 819754094268170292) (lf 4094074925) (lf 4094074925)) (node (lf 15638225063) (lf 1130500272888872972) (lf 15638225063) (lf 15638225063)) (node (lf 3457387) (lf 720652910354235404) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 954848888546885643) (lf 909809593067487254) (lf 2483134469)) (node (lf 12282306727) (lf 819740900128636956) (lf 12282306727) (lf 12282306727)) (node (lf 112163810721930) (lf 963870381855916086) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056439) (lf 91267317497894) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 112159514902604) (lf 909820594357878822) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 7896017203845363302440) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 12885770330) (lf 119311307530389) (lf 119311307530389)) (node (lf 3514795) (lf 6051162634893771505672) (lf 3514795) (lf 3514795))) (node (node (lf 954862087519248516) (lf 131952670539816) (lf 1044953867785797694) (lf 954862087519248516)) (node (lf 3557072917) (lf 9150404810258172526636) (lf 3557072917) (lf 3557072917)) (node (lf 14832803997) (lf 136347495727194) (lf 14832803997) (lf 14832803997)) (node (lf 3309885) (lf 1071931485487349768) (lf 3309885) (lf 3309885))) (node (node (lf 10805829783) (lf 14227816532) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 105565196599348) (lf 13624713411) (lf 13624713411)) (node (lf 1071984269831225510) (lf 137998641905684) (lf 1071984269831225510) (lf 1071984269831225510)) (node (lf 3375481) (lf 999892585160622092) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 105564659351559) (lf 6125039693076896153626) (lf 319495)) (node (lf 7046766629) (lf 105563585986588) (lf 7046766629) (lf 7046766629)) (node (lf 990904631520952460) (lf 1116992771199893558) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 138003608846430) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 1008923973604081750) (lf 8560172046994641551398) (lf 1187857)) (node (lf 11215841098488869093392) (lf 9150422822457658785832) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151126) (lf 963882477154910284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 7231799291609604079624) (lf 3293455) (lf 3293455))) (node (node (lf 50029725442067) (lf 102266661453876) (lf 1044953867785797712) (lf 50029725442067)) (node (lf 34638307581975) (lf 7896125292435443646508) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926440472734) (lf 1130480481410842632) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457357) (lf 8560262102494514708488) (lf 3457357) (lf 3457357))) (node (node (lf 123708011454609) (lf 16643981402) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289283) (lf 954862083760619572) (lf 117111747289283) (lf 117111747289283)) (node (lf 16712016041) (lf 1130522263792844822) (lf 16712016041) (lf 16712016041)) (node (lf 3383707) (lf 5682272796012252938260) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 13691347020) (lf 7969876226739257507860) (lf 155659)) (node (lf 1351717) (lf 756690506419077148) (lf 1351717) (lf 1351717)) (node (lf 5436399625) (lf 1116991671688265780) (lf 5436399625) (lf 5436399625)) (node (lf 131957436039342) (lf 1130494776672829472) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1155211) (lf 98962757812231) (lf 8560036935707285307424) (lf 1155211)) (node (lf 1044931881915941000) (lf 85769021243420) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040714439) (lf 8855446063959214129210) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521933528) (lf 138004279394366) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1812127763) (lf 136348770959466) (lf 972888581595660362) (lf 1812127763)) (node (lf 8855301943827497320616) (lf 92365688356904) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 66526963769431) (lf 1008922871877861460) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 747672309095251976) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 131953610063926) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576115739) (lf 1008900881645305900) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181475939) (lf 1130531058946473992) (lf 7181475939) (lf 7181475939)) (node (lf 3473761) (lf 7453160222693544607756) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1335435) (lf 1138794) (lf 738672806421889046) (lf 1335435)) (node (lf 810740302977712260) (lf 7527082315773431414812) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 7822338321638029361206) (lf 1663051) (lf 1663051)) (node (lf 132506990739632) (lf 1130500274499485732) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 7526974222789667537028) (lf 1116992772475125814) (lf 7231916400593078714404) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 7822194198753371848744) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 116561118265428) (lf 14295916739) (lf 14295916739)) (node (lf 7449862207) (lf 1130525565817438282) (lf 7449862207) (lf 7449862207))) (node (node (lf 99516339626131) (lf 94569274638376) (lf 972885277557686334) (lf 99516339626131)) (node (lf 12550856883) (lf 8264952087519248678956) (lf 12550856883) (lf 12550856883)) (node (lf 52232909905995) (lf 9150593984532266614870) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391797) (lf 7453277314084833198088) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 1572964) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 9150404814656219037748) (lf 4228341815) (lf 4228341815)) (node (lf 16577798343) (lf 137998105182220) (lf 16577798343) (lf 16577798343)) (node (lf 3375473) (lf 7453223273088327909388) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9463472261) (lf 1008892087766876188) (lf 7305793441184017317910) (lf 9463472261)) (node (lf 2751782949) (lf 864793393505976348) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 9150548930943806783542) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 1130525563401519142) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 112157300195339) (lf 7453277330577507614758) (lf 1433745)) (node (lf 4228243495) (lf 810740299017388072) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 123158188081248) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 7231754255613330292744) (lf 3227913) (lf 3227913))) (node (node (lf 10256777031044682629126) (lf 102266124582956) (lf 8560181070686570725444) (lf 10256777031044682629126)) (node (lf 134152566751396) (lf 8855274919476792344620) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332690034775) (lf 123152416669792) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 7969876220142187741192) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 131955623329876) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1080969475765698612) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 1130491477466808342) (lf 1908841) (lf 1908841)) (node (lf 3473785) (lf 1044912086343729164) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 954857684640038923) (lf 7453223280784909303834) (lf 1368199)) (node (lf 7046766601) (lf 1080969474155085852) (lf 7046766601) (lf 7046766601)) (node (lf 1062970472097415308) (lf 954868686601748538) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 991351) (lf 1130512369932877872) (lf 991351) (lf 991351))) (node (node (lf 5435957261) (lf 9329000538) (lf 972868784883367974) (lf 5435957261)) (node (lf 97318524526761) (lf 105564391374888) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881943) (lf 112157300392012) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162391) (lf 8191029983444245594120) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 117659824472116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135252212596902) (lf 9150503889449974857772) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332690018337) (lf 1130491476527284232) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424597) (lf 5903624713299868942348) (lf 3424597) (lf 3424597))) (node (node (lf 8265006124671624773776) (lf 136354475212896) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112163408068740) (lf 963869282344288308) (lf 112163408068740) (lf 112163408068740)) (node (lf 1630363545429098570) (lf 1130491477735243802) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506559) (lf 693635710636474388) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548883) (lf 14362435670) (lf 8191246162823429537812) (lf 548883)) (node (lf 55528894308389) (lf 6862963500321660567580) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352517) (lf 864793395250806838) (lf 5973352517) (lf 5973352517)) (node (lf 62129454063665) (lf 1130512368859136032) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 1080962874132037643) (lf 7969876233336327274528) (lf 1155085)) (node (lf 783720904639398026) (lf 1008892085552283676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510223439) (lf 9150666026733141884986) (lf 6510223439) (lf 6510223439)) (node (lf 136905574121688) (lf 138001863278660) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14161191059) (lf 98966515908636) (lf 1044957170749997150) (lf 14161191059)) (node (lf 8855301943827363070096) (lf 1008898682622050344) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8120901717) (lf 1080980466318475348) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 747672310303211528) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397525) (lf 116560715481146) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 1080958476085919788) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139264581) (lf 1130485979237498892) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391845) (lf 693631312589963276) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 756690508633669660) (lf 6494001593950499291158) (lf 1597603)) (node (lf 30239321546787) (lf 810733701544968220) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979639883) (lf 918834386655871030) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 1130525563267301412) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 102263910383674) (lf 909817289648881700) (lf 139275)) (node (lf 130304007577765) (lf 774711501595705384) (lf 130304007577765) (lf 130304007577765)) (node (lf 963886882651390098) (lf 117660629811286) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3187075) (lf 138004279394384) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 12886278184) (lf 972886377069330494) (lf 117108525670533)) (node (lf 12550824083) (lf 9150395803058917769260) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 1117010363385987158) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408183) (lf 8560081958509419560968) (lf 3408183) (lf 3408183))) (node (node (lf 6375612447) (lf 116561923440716) (lf 6375612447) (lf 6375612447)) (node (lf 12953452704) (lf 8264979113515059462196) (lf 12953452704) (lf 12953452704)) (node (lf 16040878247) (lf 1130485979774369812) (lf 16040878247) (lf 16040878247)) (node (lf 3482023) (lf 7231871351402665394188) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 8560172038198548529174) (lf 10000375941)) (node (lf 26940786663433) (lf 8264979100320919928860) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104460) (lf 1080963973643976758) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859763) (lf 16845717566) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 1008922874092453972) (lf 909818389160509478) (lf 1695883)) (node (lf 11879702695) (lf 819747497198403624) (lf 11879702695) (lf 11879702695)) (node (lf 9002984002601856041108) (lf 136352327729252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 8559919828922833928200) (lf 3195149) (lf 3195149))) (node (node (lf 118209782145171) (lf 117659287601196) (lf 8191327254005001420868) (lf 118209782145171)) (node (lf 1499191) (lf 963875884916981804) (lf 1499191) (lf 1499191)) (node (lf 6376087631) (lf 9150666047623862812768) (lf 6376087631) (lf 6376087631)) (node (lf 3260743) (lf 7969885227341442498568) (lf 3260743) (lf 3260743))) (node (node (lf 10625756950164884652048) (lf 14362116182) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 8265060178308352278580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121032805) (lf 138000119021590) (lf 8121032805) (lf 8121032805)) (node (lf 3375485) (lf 7453376395475658784780) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9740061023700435124228) (lf 1008900883859898412) (lf 8560036932408750424090) (lf 9740061023700435124228)) (node (lf 97318121824393) (lf 8855355975473992138780) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 105565599334458) (lf 6376005711) (lf 6376005711)) (node (lf 974903) (lf 1130525564072607792) (lf 974903) (lf 974903))) (node (node (lf 3288604689) (lf 123152013983755) (lf 8560262118987189125158) (lf 3288604689)) (node (lf 132504104607919) (lf 8265060171711282511912) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976533143) (lf 9150666036628746534988) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 7969687068957837836296) (lf 3293463) (lf 3293463))) (node (node (lf 6862900449933387776138) (lf 12080463924) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1107986125593821334) (lf 8855392013067104190508) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585320401457315872) (lf 138000118906888) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3408215) (lf 6493920523659648335884) (lf 3408215) (lf 3408215))) (node (node (lf 2617548835) (lf 16107044970) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 9150548929844295155764) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177933) (lf 138000119054362) (lf 16175177933) (lf 16175177933)) (node (lf 11275427880) (lf 8191075026037589147668) (lf 11275427880) (lf 11275427880))))) (node (node (node (node (lf 1138821) (lf 15033491552) (lf 8191327227616722354196) (lf 1138821)) (node (lf 99517145063587) (lf 8264916049926136627228) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973254153) (lf 918839889314283574) (lf 5973254153) (lf 5973254153)) (node (lf 132507192107241) (lf 1103500666699710496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81000834017446539126980612) (lf 1116991671687872523) (lf 6494001601647080685604) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1080949679992897564) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1008918479602712652) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056429) (lf 1130514570432561222) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 116558702215196) (lf 1044931877553029168) (lf 12013756563)) (node (lf 3557187603) (lf 1116985074618548264) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930391) (lf 9150666041026793046100) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457325) (lf 8781397851398063046664) (lf 3457325) (lf 3457325))) (node (node (lf 121506840682645) (lf 12483117114) (lf 121506840682645) (lf 121506840682645)) (node (lf 1126002723126591642) (lf 6863008549512073887796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13134604255219359170596) (lf 1130493675819008012) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3539301) (lf 693631313797922828) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 105563585478663) (lf 8560036930209727168534) (lf 1409359877)) (node (lf 10846928735012546469894) (lf 6863008536317934354460) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 113813212455107) (lf 954863183272247350) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056437) (lf 1130500274633703462) (lf 2056437) (lf 2056437))) (node (node (lf 385035) (lf 12885770247) (lf 8191264186018032074788) (lf 385035)) (node (lf 1062946280693907620) (lf 6862999535715749363752) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486623812) (lf 1080981571198910550) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293443) (lf 1130531064717836382) (lf 3293443) (lf 3293443))) (node (node (lf 954848892909928580) (lf 11275026472) (lf 122052099571774) (lf 954848892909928580)) (node (lf 3557187605) (lf 819749696221659180) (lf 3557187605) (lf 3557187605)) (node (lf 15101305045) (lf 1080987063388209242) (lf 15101305045) (lf 15101305045)) (node (lf 3391803) (lf 74772159905800) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 13691076684) (lf 4228112407) (lf 4228112407)) (node (lf 12953452704) (lf 9150422829054728552500) (lf 12953452704) (lf 12953452704)) (node (lf 16040648871) (lf 1103472078591655956) (lf 16040648871) (lf 16040648871)) (node (lf 3424627) (lf 891806194103533580) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221666949) (lf 92365687947275) (lf 972859988790345750) (lf 13221666949)) (node (lf 57727112241161) (lf 9150422815860589019164) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849485) (lf 8855446061760190873654) (lf 121509793849485) (lf 121509793849485)) (node (lf 991349) (lf 134703731785802) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 1117009264881107028) (lf 7305793449980110340134) (lf 1433759)) (node (lf 16040452263) (lf 837761895707918376) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 954875277900152908) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 6051207670890045292552) (lf 3162383) (lf 3162383))) (node (node (lf 963870385950048390) (lf 11543593004) (lf 8191327255104513048646) (lf 963870385950048390)) (node (lf 3691307031) (lf 105564659859500) (lf 3691307031) (lf 3691307031)) (node (lf 123160269340878) (lf 1117024657037197418) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457353) (lf 972852292208951304) (lf 3457353) (lf 3457353))) (node (node (lf 123705863954589) (lf 15033172058) (lf 123705863954589) (lf 123705863954589)) (node (lf 6778626117) (lf 9150503893848021368884) (lf 6778626117) (lf 6778626117)) (node (lf 7584161833) (lf 1130514567211335702) (lf 7584161833) (lf 7584161833)) (node (lf 3473789) (lf 8560199054298754662412) (lf 3473789) (lf 3473789)))) (node (node (node (lf 756683911430455428) (lf 1080958476085461003) (lf 999883785980330010) (lf 756683911430455428)) (node (lf 128104984289445) (lf 954848889621086236) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449731147) (lf 918836584605384762) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 138001997414462) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 1117015862219309152) (lf 118758665027646) (lf 10805715085)) (node (lf 106114751766673) (lf 7896161319033439420456) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076770979996205891734) (lf 8855401042256591503444) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244315) (lf 7305649318299359805448) (lf 3244315) (lf 3244315))) (node (node (lf 837756402512576650) (lf 12886392886) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8120606761) (lf 963864885371519020) (lf 8120606761) (lf 8120606761)) (node (lf 123710025179297) (lf 1130512367248523272) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391835) (lf 7453151215494289850380) (lf 3391835) (lf 3391835))) (node (node (lf 11476967587) (lf 6641584557038233780252) (lf 11476967587) (lf 11476967587)) (node (lf 14430101703) (lf 1080962874132348980) (lf 14430101703) (lf 14430101703)) (node (lf 1957999) (lf 1130512368456482842) (lf 1957999) (lf 1957999)) (node (lf 12080734260) (lf 8191093040436098662420) (lf 12080734260) (lf 12080734260)))))) (node (node (node (node (node (lf 155653) (lf 1572999) (lf 7305793440084505690132) (lf 155653)) (node (lf 15235080355) (lf 756690505345335324) (lf 15235080355) (lf 15235080355)) (node (lf 4765294601) (lf 9150593965840568942644) (lf 4765294601) (lf 4765294601)) (node (lf 7449960495) (lf 1130531060154433562) (lf 7449960495) (lf 7449960495))) (node (node (lf 106507) (lf 918833285130780679) (lf 8191327230915257237530) (lf 106507)) (node (lf 8560081976655523119240) (lf 9150548916650155622428) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14966972619) (lf 1008908577555562554) (lf 14966972619) (lf 14966972619)) (node (lf 8121147481) (lf 118755108257854) (lf 8121147481) (lf 8121147481))) (node (node (lf 1204243) (lf 131948912394251) (lf 909835987789103174) (lf 1204243)) (node (lf 132503030800529) (lf 963862685274521640) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973401685) (lf 1080980466318393428) (lf 5973401685) (lf 5973401685)) (node (lf 3522845) (lf 8781388844198808289288) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 123157516910646) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 1080958476085837868) (lf 1531963) (lf 1531963)) (node (lf 123709958062240) (lf 1130522262853320712) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375457) (lf 8781316788803793485836) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335431) (lf 819211) (lf 693636811356061718) (lf 1335431)) (node (lf 99517413499013) (lf 6715425576528734748700) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047159817) (lf 105565330948150) (lf 7047159817) (lf 7047159817)) (node (lf 1085498367919587504) (lf 1130494776941264932) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 112711552835717) (lf 100064886997046) (lf 8560036937906308562980) (lf 112711552835717)) (node (lf 1351112876580175884) (lf 6641602578033813061672) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 6107619411) (lf 963886881375436884) (lf 6107619411) (lf 6107619411)) (node (lf 7986864223) (lf 1130534361642156102) (lf 7986864223) (lf 7986864223))) (node (node (lf 46732801122309) (lf 10469851164) (lf 8560262124484747264048) (lf 46732801122309)) (node (lf 12550840499) (lf 7527082324569524437036) (lf 12550840499) (lf 12550840499)) (node (lf 136354006221012) (lf 1117010363385856086) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244337) (lf 1044928581165973512) (lf 3244337) (lf 3244337))) (node (node (lf 990879889489084556) (lf 14362869846) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4094074909) (lf 8264961099116549947444) (lf 4094074909) (lf 4094074909)) (node (lf 16577847529) (lf 137998105034764) (lf 16577847529) (lf 16577847529)) (node (lf 3506539) (lf 765702106001997836) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630618117) (lf 954848892238331932) (lf 972859988790198294) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 8264961085922410414108) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 113263322349706) (lf 8265105215404137693238) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023651) (lf 134701315129382) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 1008918476045942860) (lf 93469629087782) (lf 1187979)) (node (lf 3288719399) (lf 810740297943646248) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785941) (lf 131954281152602) (lf 121510330785941) (lf 121510330785941)) (node (lf 3383707) (lf 6124949611188743929864) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 136350717116456) (lf 1071975465952673854) (lf 1237015)) (node (lf 33538661720085) (lf 864793394579718188) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832738461) (lf 131948912394330) (lf 14832738461) (lf 14832738461)) (node (lf 3162431) (lf 7305793433487435923464) (lf 3162431) (lf 3162431))) (node (node (lf 14966595743) (lf 123159530176596) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1008911881727639604) (lf 14161584323) (lf 14161584323)) (node (lf 1108013066850189478) (lf 1130512368053829652) (lf 1108013066850189478) (lf 1108013066850189478)) (node (lf 3408249) (lf 7453277316283856453644) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 105564659351563) (lf 765699907918233626) (lf 581639)) (node (lf 57727112224777) (lf 1008911880117026844) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062962225558880396) (lf 1080963973644107830) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 138004279935080) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 123154631229530) (lf 891803991053746214) (lf 1140957193)) (node (lf 91882494582086001678942224) (lf 954868685393788968) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748167) (lf 1117004865827717196) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195157) (lf 7305586267904576503816) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 12886376500) (lf 1071978764487606352) (lf 50031738724379)) (node (lf 93696104730988573316399126) (lf 918828888023990316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609909481630) (lf 1130484879457419272) (lf 122609909481630) (lf 122609909481630)) (node (lf 3490125) (lf 8560289124092278980616) (lf 3490125) (lf 3490125))) (node (node (lf 864779649745649808) (lf 15033204832) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747289221) (lf 954862084163272756) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803241) (lf 1130525562327777302) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408255) (lf 8191029990041315360788) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286731) (lf 14228185172) (lf 8191237155624174780436) (lf 286731)) (node (lf 55528088969251) (lf 8855193845887406506012) (lf 55528088969251) (lf 55528088969251)) (node (lf 7047159879) (lf 1080962874132480052) (lf 7047159879) (lf 7047159879)) (node (lf 1974385) (lf 138000119103520) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 98962757812235) (lf 909820593955225632) (lf 1269899)) (node (lf 102816082665643) (lf 1080949679992815644) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 102261695742010) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437736) (lf 138004682096702) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10134659219) (lf 1117024658312331376) (lf 999910179359932490) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 92366091010088) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120901719) (lf 8855446078252865290324) (lf 8120901719) (lf 8120901719)) (node (lf 3277089) (lf 7231871349203642138632) (lf 3277089) (lf 3277089))) (node (node (lf 10478020867438799962132) (lf 136351656640566) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1414164371881812018) (lf 8855446056262632734764) (lf 1414164371881812018) (lf 1414164371881812018)) (node (lf 7181459491) (lf 1130534357481406472) (lf 7181459491) (lf 7181459491)) (node (lf 3490145) (lf 675616915288408076) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 16107233392) (lf 7231862349700968775702) (lf 1597579)) (node (lf 810742502000967812) (lf 7822230220953321111580) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50032947060803) (lf 7896125297933001785398) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 137999715647524) (lf 974947) (lf 974947))) (node (node (lf 7527046280383705464964) (lf 105565598990347) (lf 7453277329477995986980) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 7895981175048344272936) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916691) (lf 116561118314580) (lf 14295916691) (lf 14295916691)) (node (lf 210014640652382) (lf 1130531063375659082) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 117108525670547) (lf 98967321215016) (lf 999906875724562494) (lf 117108525670547)) (node (lf 12282388643) (lf 810742497637990444) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 117654858530902) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 792708306576998408) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 1572970) (lf 2214846491) (lf 2214846491)) (node (lf 4228341807) (lf 864793395116589108) (lf 4228341807) (lf 4228341807)) (node (lf 16577798311) (lf 1130525561656688652) (lf 16577798311) (lf 16577798311)) (node (lf 3408241) (lf 738667310071709708) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000343173) (lf 85771235917852) (lf 7453367393773962166294) (lf 10000343173)) (node (lf 22542605918217) (lf 7822257242551085383708) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1008906378532306998) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 1130531060959739942) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 112159515033676) (lf 792724799251415078) (lf 1695889)) (node (lf 7449468967) (lf 8855247895680004816936) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 1117015865776078944) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260681) (lf 7453115184498247565320) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044239291965446) (lf 12886310956) (lf 972885277557784644) (lf 10256777044239291965446)) (node (lf 134152566751380) (lf 9150422824656682041388) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510338139) (lf 1080987063388242016) (lf 6510338139) (lf 6510338139)) (node (lf 3547567) (lf 8191237149027105013768) (lf 3547567) (lf 3547567))) (node (node (lf 999887088878043286) (lf 136353669906516) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15235342531) (lf 1116998272784728116) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642341) (lf 1130493676490096662) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506553) (lf 7453367388276404027404) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1630343) (lf 954857688331354156) (lf 7453232287984164061210) (lf 1630343)) (node (lf 97318121824421) (lf 1116998271174115356) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 963875885856505914) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1130514568956166192) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 131950724382810) (lf 999890383050244134) (lf 2214731785)) (node (lf 106114751783085) (lf 105564391424040) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804250415303) (lf 1080976068271964236) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211543) (lf 8559964864919107715080) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 12080332852) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135252212596886) (lf 7896161321232462676012) (lf 135252212596886) (lf 135252212596886)) (node (lf 53332689952801) (lf 1130493675550572552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 6051198665889813790732) (lf 3473749) (lf 3473749))) (node (node (lf 1008911880453079184) (lf 868452) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 116561454579844) (lf 8265105214304626065460) (lf 116561454579844) (lf 116561454579844)) (node (lf 199018987479138) (lf 1130493676758532122) (lf 199018987479138) (lf 199018987479138)) (node (lf 10470088732) (lf 765699907515580436) (lf 10470088732) (lf 10470088732))))) (node (node (node (node (lf 548899) (lf 1106010) (lf 909808493958610964) (lf 548899)) (node (lf 55528088969221) (lf 864785696924467228) (lf 55528088969221) (lf 55528088969221)) (node (lf 7047094341) (lf 7527109351664846848054) (lf 7047094341) (lf 7047094341)) (node (lf 1657386792662138960) (lf 1130514567882424352) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 42334217805837) (lf 1080962875944468532) (lf 8191237162221244547104) (lf 42334217805837)) (node (lf 837765199746654346) (lf 8855446047466539712540) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192783) (lf 954875284074168396) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056379) (lf 1130522266879852612) (lf 2056379) (lf 2056379))) (node (node (lf 10403111059) (lf 100066027552796) (lf 909823886718648368) (lf 10403111059)) (node (lf 1466419) (lf 8855446054063609479208) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 1117009263874310228) (lf 8120967257) (lf 8120967257)) (node (lf 3260711) (lf 7969741112153366380552) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397517) (lf 117660227125306) (lf 88521223397517) (lf 88521223397517)) (node (lf 137451504287914) (lf 1116987273641754668) (lf 137451504287914) (lf 137451504287914)) (node (lf 55531981545509) (lf 1130488178260787212) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424613) (lf 7231817308207136849932) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 774704907143184412) (lf 7453232285785140805654) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 810733701947621404) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979607107) (lf 7896161326730020814902) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 1130531060825522212) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 12886040666) (lf 882795692287361060) (lf 253969)) (node (lf 130304007577741) (lf 774711501998358568) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1008923977160851542) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 138004682096720) (lf 3195139) (lf 3195139))) (node (node (lf 117110136348821) (lf 112161460944936) (lf 999907975236206654) (lf 117110136348821)) (node (lf 1482805) (lf 864791195556429868) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 9150666042126304673878) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178809) (lf 882780298319216648) (lf 3178809) (lf 3178809))) (node (node (lf 2080595991) (lf 117661435084876) (lf 2080595991) (lf 2080595991)) (node (lf 1581232) (lf 837768493448773684) (lf 1581232) (lf 1581232)) (node (lf 15235342503) (lf 1103466581033435156) (lf 15235342503) (lf 15235342503)) (node (lf 3506545) (lf 7453232280287582666764) (lf 3506545) (lf 3506545)))) (node (node (node (lf 11074117765) (lf 774711497837576203) (lf 891795194960723990) (lf 11074117765)) (node (lf 57727649128487) (lf 837755299309240348) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495237412451287052) (lf 1116992771199811638) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1728691) (lf 138001864015940) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 116557293060180) (lf 972868784883220518) (lf 1302663)) (node (lf 16040468655) (lf 8264961092519480180776) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 131954281152618) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7231790284410349322248) (lf 3244301) (lf 3244301))) (node (node (lf 118209782210711) (lf 11543461932) (lf 8560262135479863541828) (lf 118209782210711)) (node (lf 3691405335) (lf 105564659728428) (lf 3691405335) (lf 3691405335)) (node (lf 6376087583) (lf 131948912394340) (lf 6376087583) (lf 6376087583)) (node (lf 3293511) (lf 8191246156226359771144) (lf 3293511) (lf 3293511))) (node (node (lf 10625756950164884652048) (lf 14362165334) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 918833286741590068) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 1130500273559961622) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391869) (lf 891789697402585100) (lf 3391869) (lf 3391869)))) (node (node (node (lf 92918464454789) (lf 94564711235595) (lf 909820593552572442) (lf 92918464454789)) (node (lf 128104984289447) (lf 9150503880653881835548) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449747535) (lf 105565599383610) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 1130531061630828592) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 123154631262304) (lf 909823893161197616) (lf 5436088337)) (node (lf 106114751766697) (lf 918826689671823400) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076798002144061571270) (lf 963886874530332756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326231) (lf 6125057697579801018376) (lf 3326231) (lf 3326231))) (node (node (lf 711654513434574986) (lf 131953475846196) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 3691421737) (lf 9150539918246993887276) (lf 3691421737) (lf 3691421737)) (node (lf 1585320401457250336) (lf 1130500272620437512) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424599) (lf 666609714825691148) (lf 3424599) (lf 3424599))) (node (node (lf 3422871587) (lf 16643981418) (lf 3422871587) (lf 3422871587)) (node (lf 118211393151171) (lf 1008905279020679220) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175177901) (lf 1130500273828397082) (lf 16175177901) (lf 16175177901)) (node (lf 11543830572) (lf 7231862348601457147924) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 1204357) (lf 15033171979) (lf 5903651740395191353366) (lf 1204357)) (node (lf 99517413499043) (lf 774704904525938716) (lf 99517413499043) (lf 99517413499043)) (node (lf 7046995977) (lf 954868686333313078) (lf 7046995977) (lf 7046995977)) (node (lf 132507192107185) (lf 1103503965234642976) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86321394720901) (lf 105565330522123) (lf 747687702258040868) (lf 86321394720901)) (node (lf 33538393350181) (lf 1116978477548732444) (lf 33538393350181) (lf 33538393350181)) (node (lf 7584096337) (lf 112163071754316) (lf 7584096337) (lf 7584096337)) (node (lf 2056413) (lf 138001997496390) (lf 2056413) (lf 2056413))) (node (node (lf 14161240211) (lf 117658213859356) (lf 882802289357127728) (lf 14161240211)) (node (lf 3959873587) (lf 9150666016837537234984) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930389) (lf 1008923970718351446) (lf 136904298930389) (lf 136904298930389)) (node (lf 3506477) (lf 882798994580340744) (lf 3506477) (lf 3506477))) (node (node (lf 121506840682637) (lf 131953878499386) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094124085) (lf 7527091336166825705524) (lf 4094124085) (lf 4094124085)) (node (lf 13134604253569890156580) (lf 1130494775330652172) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359083) (lf 8191048000041778364428) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 918820090991050759) (lf 909820593284136982) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 864791194482688028) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927853687049044106) (lf 954863183674900534) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 137999849865254) (lf 2007267) (lf 2007267))) (node (node (lf 385055) (lf 12885770251) (lf 999889283538616356) (lf 385055)) (node (lf 1062946280693907596) (lf 864790095776350248) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623764) (lf 1117010368217940054) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3318163) (lf 1103512765488545886) (lf 3318163) (lf 3318163))) (node (node (lf 954862087519248530) (lf 123156577386536) (lf 127550328799294) (lf 954862087519248530)) (node (lf 33538661834773) (lf 8264961094718503436332) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101305037) (lf 1117015860944044122) (lf 15101305037) (lf 15101305037)) (node (lf 3473723) (lf 972852292208803848) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 131955086458956) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 918839889180065844) (lf 1597507) (lf 1597507)) (node (lf 16577519783) (lf 1130494775867523092) (lf 16577519783) (lf 16577519783)) (node (lf 3473779) (lf 909820592613048332) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221798021) (lf 92368305684520) (lf 999881586957221910) (lf 13221798021)) (node (lf 3288670245) (lf 918839887569453084) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871693) (lf 9150593966940080570422) (lf 130305886871693) (lf 130305886871693)) (node (lf 958565) (lf 138002266669130) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 1117009265149542484) (lf 882796791798988838) (lf 1695903)) (node (lf 1071953480082866342) (lf 8264979106917989695528) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 47834326425623) (lf 9150539935839179931724) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211535) (lf 6124994647185017716744) (lf 3211535) (lf 3211535))) (node (node (lf 963870386419851398) (lf 131952938975276) (lf 8560262136579375169606) (lf 963870386419851398)) (node (lf 7986405415) (lf 1080969475228827692) (lf 7986405415) (lf 7986405415)) (node (lf 1008928926440472734) (lf 137999447662624) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490121) (lf 999873890375827464) (lf 3490121) (lf 3490121))) (node (node (lf 123708011454623) (lf 819290) (lf 123708011454623) (lf 123708011454623)) (node (lf 6778691653) (lf 7896161325630509187124) (lf 6778691653) (lf 6778691653)) (node (lf 8121032745) (lf 82471224475670) (lf 8121032745) (lf 8121032745)) (node (lf 3506557) (lf 8781559983183671934988) (lf 3506557) (lf 3506557)))) (node (node (node (lf 92368171745412) (lf 1080958477897957420) (lf 1044919782925123610) (lf 92368171745412)) (node (lf 128104447385737) (lf 954848890023739420) (lf 128104447385737) (lf 128104447385737)) (node (lf 6375989319) (lf 9150503897146556252218) (lf 6375989319) (lf 6375989319)) (node (lf 2023639) (lf 138002265882686) (lf 2023639) (lf 2023639))) (node (node (lf 11879456909) (lf 7114358795) (lf 127554758180926) (lf 11879456909)) (node (lf 132504104607917) (lf 954855486019764264) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061472918) (lf 9150548947436481200212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277083) (lf 7453223270889304653832) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 112162400469046) (lf 1286173) (lf 1286173)) (node (lf 171527438237736) (lf 9150548925446248644652) (lf 171527438237736) (lf 171527438237736)) (node (lf 123709890961569) (lf 1130514566271811592) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440987) (lf 666609716033650700) (lf 3440987) (lf 3440987))) (node (node (lf 12013838499) (lf 6862945485923151052828) (lf 12013838499) (lf 12013838499)) (node (lf 963883583311200390) (lf 1116991671688183860) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211051) (lf 1130514567479771162) (lf 7584211051) (lf 7584211051)) (node (lf 12214919222) (lf 7453232284685629177876) (lf 12214919222) (lf 12214919222)))))) (node (node (node (node (node (lf 286725) (lf 1573003) (lf 7453367392674450538516) (lf 286725)) (node (lf 12013887651) (lf 8264898035527627112476) (lf 12013887651) (lf 12013887651)) (node (lf 5973352519) (lf 98963160858676) (lf 5973352519) (lf 5973352519)) (node (lf 16175194319) (lf 1130534358689366042) (lf 16175194319) (lf 16175194319))) (node (node (lf 221195) (lf 918833285130780683) (lf 7453223284083444187168) (lf 221195)) (node (lf 1044928033423917192) (lf 1008892084881145884) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040714443) (lf 102261695660090) (lf 16040714443) (lf 16040714443)) (node (lf 8121032793) (lf 138003205521470) (lf 8121032793) (lf 8121032793))) (node (node (lf 1543675923) (lf 131950724382826) (lf 108863060312134) (lf 1543675923)) (node (lf 132504104607889) (lf 8855401018067335692328) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882133) (lf 1117009263874228308) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178785) (lf 765703205245206536) (lf 3178785) (lf 3178785))) (node (node (lf 33537051025429) (lf 12214632502) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638710399003) (lf 1116987273641672748) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709823844512) (lf 1130525561388253192) (lf 123709823844512) (lf 123709823844512)) (node (lf 3408225) (lf 5682272791614206427148) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597575) (lf 1138788) (lf 8191048005539336503318) (lf 1597575)) (node (lf 810742502202319010) (lf 6862999529118679597084) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12101532535098593296452) (lf 1080969475899916342) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 132507124990128) (lf 138000119136292) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112711552966797) (lf 100064887078966) (lf 909820594223661092) (lf 112711552966797)) (node (lf 11068316686594672459788) (lf 6862963506918730334248) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107586579) (lf 116561118183508) (lf 6107586579) (lf 6107586579)) (node (lf 7986864191) (lf 138002265931850) (lf 7986864191) (lf 7986864191))) (node (node (lf 10182836931262867980292) (lf 131951865233436) (lf 891820483057057854) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 7822230229749414133804) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007638) (lf 1008923971389489238) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260721) (lf 7231916385199915925512) (lf 3260721) (lf 3260721))) (node (node (lf 990878240020267148) (lf 1572954) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 819754094939258932) (lf 4094009373) (lf 4094009373)) (node (lf 16040927431) (lf 1130512367516958732) (lf 16040927431) (lf 16040927431)) (node (lf 3539307) (lf 7231862344203410636812) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483200005) (lf 963856091493089308) (lf 999881586957074454) (lf 2483200005)) (node (lf 1384489) (lf 819740901202378780) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 963870382527004726) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 137999850012710) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 112159246549068) (lf 1044928583179239462) (lf 1187975)) (node (lf 4228259887) (lf 8264952085320225423400) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 136352327729242) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178761) (lf 765688911593832456) (lf 3178761) (lf 3178761))) (node (node (lf 47832446984211) (lf 98967589650476) (lf 891820483728162884) (lf 47832446984211)) (node (lf 93091568025196665124454420) (lf 837764095402262572) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008927826794610844) (lf 136347495776346) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244351) (lf 7453367386077380771848) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 14227898452) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 105565196681268) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365787725990) (lf 1130514567077117972) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3424633) (lf 792710505600253964) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122439) (lf 918828887084204043) (lf 720660606935629850) (lf 1122439)) (node (lf 3288670217) (lf 105563586068508) (lf 3288670217) (lf 3288670217)) (node (lf 1062970472097464460) (lf 1116992771199942710) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007221) (lf 138004682588270) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 6711623691) (lf 7969885243834116915238) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 105564391292968) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748119) (lf 1008918473428697164) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227925) (lf 675614716265152520) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 112162266251316) (lf 50031738740763) (lf 50031738740763)) (node (lf 100617327796375) (lf 8265060173910305767468) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 1130485978969063432) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 5534689831825006821388) (lf 3375445) (lf 3375445))) (node (node (lf 1008894837821505680) (lf 15033253984) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 116561924366530) (lf 8855392017465150701620) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355549880488) (lf 1130531059885998102) (lf 136355549880488) (lf 136355549880488)) (node (lf 3441023) (lf 6125012668180596998164) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548875) (lf 14228217940) (lf 8781532965983954173972) (lf 548875)) (node (lf 29140078370853) (lf 9150341751067296202780) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270537) (lf 1116991671688314932) (lf 5973270537) (lf 5973270537)) (node (lf 62129856913457) (lf 1130500274231050272) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1400971) (lf 98965375451188) (lf 1044923081460006944) (lf 1400971)) (node (lf 102815948431523) (lf 1116978477548650524) (lf 102815948431523) (lf 102815948431523)) (node (lf 1071978770998051014) (lf 1080966172667314234) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905708437720) (lf 1130512371275055172) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10403094675) (lf 92369446043676) (lf 118758665027664) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 1116985074618417192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510288981) (lf 9150593983432754987092) (lf 6510288981) (lf 6510288981)) (node (lf 3293473) (lf 7305658325498614562824) (lf 3293473) (lf 3293473))) (node (node (lf 10478020865789331144716) (lf 12886425658) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11584834534455804051482) (lf 9150593961442522431532) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1859779) (lf 1103463281961631756) (lf 1859779) (lf 1859779)) (node (lf 3514795) (lf 6125012663782550487052) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 16644104312) (lf 8560027923010472411158) (lf 1335443)) (node (lf 810742502202318980) (lf 810733700873879580) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 58829040083011) (lf 918834385582129206) (lf 58829040083011) (lf 58829040083011)) (node (lf 974931) (lf 1130512369127571492) (lf 974931) (lf 974931))) (node (node (lf 7527046286980976582794) (lf 102263641948218) (lf 8191147092427720228900) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 774711500924616744) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134467) (lf 1080980471687282772) (lf 14430134467) (lf 14430134467)) (node (lf 210014640652350) (lf 1130534361910591562) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117110136283283) (lf 100066832859176) (lf 1044942872669356094) (lf 117110136283283)) (node (lf 12282388627) (lf 810742498040643628) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 1080981565830103126) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473717) (lf 7969786148149640167432) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 16107700336) (lf 2214846487) (lf 2214846487)) (node (lf 4228341791) (lf 7822257255745224917044) (lf 4228341791) (lf 4228341791)) (node (lf 15637995687) (lf 1044912087216488460) (lf 15637995687) (lf 15637995687)) (node (lf 3441009) (lf 8191093036038052151308) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074084997) (lf 85769020735499) (lf 882787995705966614) (lf 11074084997)) (node (lf 57727112241189) (lf 7896044218846057807900) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 100062269751350) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 1130534359494672422) (lf 2056371) (lf 2056371))) (node (node (lf 1302667) (lf 1080976068271767563) (lf 8560081975002093977638) (lf 1302667)) (node (lf 7449600047) (lf 864791195287994408) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 12885770340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293449) (lf 630578719991365640) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 112161729380396) (lf 999906875724660804) (lf 84023517546408279781031942)) (node (lf 1098977826827436180) (lf 918839888643194924) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338135) (lf 1117015860944076896) (lf 6510338135) (lf 6510338135)) (node (lf 3211591) (lf 8560172030501967134728) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 14362034262) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 7822338320538517733428) (lf 14161633475) (lf 14161633475)) (node (lf 7584161893) (lf 1103473178237517846) (lf 7584161893) (lf 7584161893)) (node (lf 3187075) (lf 882782498147827724) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 94564040146955) (lf 747682205907861530) (lf 1122313)) (node (lf 92919941079177) (lf 918820092602056732) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465227) (lf 105565599252538) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 134701986218032) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473609) (lf 136348502523994) (lf 1044926379995037734) (lf 3288473609)) (node (lf 106114751783081) (lf 7822338313941447966760) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311441649815) (lf 1117004865827799116) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 6051225685288554807304) (lf 3227927) (lf 3227927))) (node (node (lf 102815008792731) (lf 123157382692916) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107986125593821334) (lf 954857685043019820) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287299617) (lf 747672312786239496) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 6124985642184786214924) (lf 3490133) (lf 3490133))) (node (node (lf 1008911880453062800) (lf 16107044964) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 116561924366468) (lf 963869283418030132) (lf 116561924366468) (lf 116561924366468)) (node (lf 199018987479114) (lf 1130494776270176282) (lf 199018987479114) (lf 199018987479114)) (node (lf 10470121500) (lf 720657308400746516) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138778) (lf 999880487445594132) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 7822194192156302082076) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436383241) (lf 837769592289312822) (lf 5436383241) (lf 5436383241)) (node (lf 1657386792662138928) (lf 134700912476192) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 80999653353768227677749252) (lf 1116991671687872519) (lf 8191327234213792120864) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 9150593952646429409308) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6510223437) (lf 963882483328925772) (lf 6510223437) (lf 6510223437)) (node (lf 958525) (lf 1130525565414785092) (lf 958525) (lf 958525))) (node (node (lf 12013723795) (lf 102265050841116) (lf 96762392461360) (lf 12013723795)) (node (lf 3691421747) (lf 1080956277062664232) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509781) (lf 1080980466318524500) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309863) (lf 8191102041038283653128) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 123157785346106) (lf 86322065875085) (lf 86322065875085)) (node (lf 137451504287898) (lf 1116987273641803820) (lf 137451504287898) (lf 137451504287898)) (node (lf 57731139018789) (lf 1130491476795719692) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457381) (lf 7305604284502109274124) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 810733698323546119) (lf 7969741119849947774998) (lf 1089541)) (node (lf 10846892702916925472774) (lf 8855247889082935050268) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99739700883462732043010058) (lf 954863182601158710) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13651122103079349665842) (lf 1130534359360454692) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 385041) (lf 12885721095) (lf 8191237164420267802660) (lf 385041)) (node (lf 130303739076749) (lf 9150359772062875484200) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 117660629893206) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227907) (lf 1103503968992739416) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 116559507521576) (lf 1071965570347876414) (lf 117110136283269)) (node (lf 4094074931) (lf 7822239236948668891180) (lf 4094074931) (lf 4094074931)) (node (lf 1558295504352788506) (lf 123152013983834) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277113) (lf 891787497708175368) (lf 3277113) (lf 3277113))) (node (node (lf 4228112411) (lf 123158993305676) (lf 4228112411) (lf 4228112411)) (node (lf 1581216) (lf 837768493851426868) (lf 1581216) (lf 1581216)) (node (lf 16577847495) (lf 1130488178797658132) (lf 16577847495) (lf 16577847495)) (node (lf 3359091) (lf 8560036924712169029644) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 810740295393411083) (lf 7969885235038023893014) (lf 13221601413)) (node (lf 2751782921) (lf 837755299711893532) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920055308) (lf 1008906378800791606) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9224480056518695862450) (lf 138001998233670) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433735) (lf 116554944118795) (lf 999890383050096678) (lf 1433735)) (node (lf 11745452199) (lf 819747498272145448) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 136352327729258) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 7305577260705321746440) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 123156845821996) (lf 972886377069412422) (lf 819742003734659206)) (node (lf 4228309031) (lf 1008911881190768684) (lf 4228309031) (lf 4228309031)) (node (lf 123710025162959) (lf 136347495776356) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342663) (lf 8560181037701221892104) (lf 3342663) (lf 3342663))) (node (node (lf 1297089471455674384) (lf 131955757547606) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 55531042021443) (lf 918833287144243252) (lf 55531042021443) (lf 55531042021443)) (node (lf 7047258153) (lf 137998776123414) (lf 7047258153) (lf 7047258153)) (node (lf 3416479) (lf 909804095912099852) (lf 3416479) (lf 3416479)))) (node (node (node (lf 756683911430455428) (lf 94565113888779) (lf 7453277323980437848090) (lf 756683911430455428)) (node (lf 128104447402121) (lf 954848888949997596) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214727) (lf 1080969476168351802) (lf 5302214727) (lf 5302214727)) (node (lf 2040055) (lf 1130534360165761072) (lf 2040055) (lf 2040055))) (node (node (lf 5436219409) (lf 123152416636939) (lf 972874287944499248) (lf 5436219409)) (node (lf 97318390276241) (lf 8855355982071061905448) (lf 97318390276241) (lf 97318390276241)) (node (lf 8191327264458147414166) (lf 8265105231896812109908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162395) (lf 765702105733562376) (lf 3162395) (lf 3162395))) (node (node (lf 837756402579759242) (lf 136351522422836) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8120623157) (lf 963864884297777196) (lf 8120623157) (lf 8120623157)) (node (lf 12986944728738332016672) (lf 137997836599304) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490135) (lf 7231790286609372577804) (lf 3490135) (lf 3490135))) (node (node (lf 6644097059) (lf 136355548954736) (lf 6644097059) (lf 6644097059)) (node (lf 13893165251) (lf 98962758123572) (lf 13893165251) (lf 13893165251)) (node (lf 15906480301) (lf 137999044558874) (lf 15906480301) (lf 15906480301)) (node (lf 11543863340) (lf 7305649324896429572116) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 1335429) (lf 15033524320) (lf 765696609114865686) (lf 1335429)) (node (lf 99517413531813) (lf 774704904928591900) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159889) (lf 963875885588070454) (lf 7047159889) (lf 7047159889)) (node (lf 132507192074417) (lf 1130525562998865952) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 95118293082253) (lf 105565331218486) (lf 7231871364596804927524) (lf 95118293082253)) (node (lf 26941055082509) (lf 1080949679992946716) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 112163071803468) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 1130522267014070342) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 10469720092) (lf 891809488611885104) (lf 1220629)) (node (lf 3691405347) (lf 6715425585324827770924) (lf 3691405347) (lf 3691405347)) (node (lf 1117015867454570708) (lf 117654455795798) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522861) (lf 909820592344612872) (lf 3522861) (lf 3522861))) (node (node (lf 121506572181645) (lf 136351925076026) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094124077) (lf 7822239241346715402292) (lf 4094124077) (lf 4094124077)) (node (lf 13134604255219358924836) (lf 138000118939660) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3391851) (lf 8781343810401557757964) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 918820090991050763) (lf 93468555345942) (lf 4630585349)) (node (lf 11342766243) (lf 7527091322972686172188) (lf 11342766243) (lf 11342766243)) (node (lf 927853687049044106) (lf 8855392018564662329398) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 1130512369261789222) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 954875280248963148) (lf 8560262117887677497380) (lf 647199)) (node (lf 1062944631225090188) (lf 7527082322370501181480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308434414017740820) (lf 123158187999322) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3416479) (lf 1130534363252768862) (lf 3416479) (lf 3416479))) (node (node (lf 954862087049461892) (lf 11275108392) (lf 130849266335806) (lf 954862087049461892)) (node (lf 4094074917) (lf 819749696892747820) (lf 4094074917) (lf 4094074917)) (node (lf 15101304989) (lf 7114358874) (lf 15101304989) (lf 15101304989)) (node (lf 3506491) (lf 999873890375680008) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 136353133035596) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 954868686199095348) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365787955398) (lf 138000119005204) (lf 1108016365787955398) (lf 1108016365787955398)) (node (lf 3506547) (lf 93467884257292) (lf 3506547) (lf 3506547)))) (node (node (node (lf 73735) (lf 810742494416699399) (lf 1044917583902015510) (lf 73735)) (node (lf 26940786647049) (lf 954868684588482588) (lf 26940786647049) (lf 26940786647049)) (node (lf 130305886822541) (lf 100062672486454) (lf 130305886822541) (lf 130305886822541)) (node (lf 958549) (lf 16845717584) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 117657073041494) (lf 7969876236634862157862) (lf 1695919)) (node (lf 1450033) (lf 837761896781660200) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 963882476483821644) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 6493929528659879837704) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 136350985551916) (lf 8560289158177139441734) (lf 1269787)) (node (lf 34638307680295) (lf 1116998272247857196) (lf 34638307680295) (lf 34638307680295)) (node (lf 123160269340830) (lf 16845717621) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195211) (lf 1044909887320621064) (lf 3195211) (lf 3195211))) (node (node (lf 106113677893777) (lf 868442) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 954862083089530932) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081641) (lf 134700241387542) (lf 16712081641) (lf 16712081641)) (node (lf 3539325) (lf 1044912086343876620) (lf 3539325) (lf 3539325)))) (node (node (node (lf 92368641532038) (lf 1116987274916986924) (lf 8560172040397571784730) (lf 92368641532038)) (node (lf 128104984289417) (lf 8855392004271011168284) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449731143) (lf 954865382698156090) (lf 7449731143) (lf 7449731143)) (node (lf 2023607) (lf 7852392510) (lf 2023607) (lf 2023607))) (node (node (lf 10805715081) (lf 131948912345099) (lf 130853293113406) (lf 10805715081)) (node (lf 132503030833297) (lf 954855486690852904) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 1008922871206723668) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293467) (lf 738665111048454152) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 116560447045686) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405189058061565992) (lf 1008900880974168108) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 123709958095064) (lf 134699301863432) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473755) (lf 7969660049559096819724) (lf 3473755) (lf 3473755))) (node (node (lf 15235063971) (lf 864783497901178908) (lf 15235063971) (lf 15235063971)) (node (lf 5436399685) (lf 1008905279289163828) (lf 5436399685) (lf 5436399685)) (node (lf 62129856929871) (lf 137999044706330) (lf 62129856929871) (lf 62129856929871)) (node (lf 12214951990) (lf 8560036929110215540756) (lf 12214951990) (lf 12214951990)))))) (node (node (node (node (node (lf 548869) (lf 13691314252) (lf 882786896194338836) (lf 548869)) (node (lf 15235113123) (lf 756690506016423964) (lf 15235113123) (lf 15235113123)) (node (lf 7047094343) (lf 1080962874132430900) (lf 7047094343) (lf 7047094343)) (node (lf 16175194287) (lf 1130493677161185312) (lf 16175194287) (lf 16175194287))) (node (node (lf 614411) (lf 954862082686615559) (lf 7453232291282698944544) (lf 614411)) (node (lf 1044931881915957384) (lf 85768618590236) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966972615) (lf 1008908578226700346) (lf 14966972615) (lf 14966972615)) (node (lf 13872496543863466164312) (lf 138003608223806) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812111379) (lf 136347495776267) (lf 111062083567690) (lf 1812111379)) (node (lf 7084346957107568115856) (lf 9150548923247225389096) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6510288983) (lf 1008922871475208276) (lf 6510288983) (lf 6510288983)) (node (lf 3211553) (lf 6494001586253917896712) (lf 3211553) (lf 3211553))) (node (node (lf 33537051025421) (lf 12214681654) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064487963) (lf 1008900881242652716) (lf 33539064487963) (lf 33539064487963)) (node (lf 1859683) (lf 1044909888193232904) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 7231799293808627335180) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1204363) (lf 868363) (lf 6125057705276382412822) (lf 1204363)) (node (lf 774711505958748292) (lf 864790094971043868) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12101532535098593280008) (lf 1116998272918945846) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 132507124957360) (lf 792723702222815268) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 6346382602072256233604) (lf 100064887128118) (lf 972870989006962724) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 864785697729773608) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 1008922877649223764) (lf 14430150867) (lf 14430150867)) (node (lf 7986733119) (lf 1130522267282505802) (lf 7986733119) (lf 7986733119))) (node (node (lf 10182981059645083369476) (lf 136349911810076) (lf 107757508788286) (lf 10182981059645083369476)) (node (lf 12148170899) (lf 810742496966901804) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 8855446079352376918102) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309873) (lf 7305703361494888349704) (lf 3309873) (lf 3309873))) (node (node (lf 990879889489035404) (lf 15033958496) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11658617006051033448476) (lf 8855256909476329340980) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16040927399) (lf 1130514566540247052) (lf 16040927399) (lf 16040927399)) (node (lf 3285391) (lf 7305649320498383061004) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 85771235835932) (lf 1044917583901868054) (lf 4630683653)) (node (lf 26940786663461) (lf 8855256896282189807644) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 8855401025763917086774) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 1103503965637296166) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 112156897542155) (lf 792724798043455526) (lf 1302673)) (node (lf 7449485359) (lf 810740298614734888) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237781) (lf 123158188032096) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211529) (lf 630578718783406088) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856606773254) (lf 100067101294636) (lf 7969885260326791331908) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 837764095804915756) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 1117024657037197402) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 882780299124572168) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 14227947604) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 105565196730420) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365385072806) (lf 1130488178931875862) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3449251) (lf 909804095509348364) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 918828891312324652) (lf 765702106941521946) (lf 1237127)) (node (lf 7046832169) (lf 105563586117660) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 9150666024534118629430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 138000520953904) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 7114276875) (lf 909818389563260966) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 1008911880922333224) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881991) (lf 9150593979034708475980) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277077) (lf 7969669054559328321544) (lf 3277077) (lf 3277077))) (node (node (lf 85231410240267290920763402) (lf 116560312827956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617260679318) (lf 918828889097732140) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332690018385) (lf 1130488177992351752) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 5682263784414951669772) (lf 3391829) (lf 3391829))) (node (node (lf 1008911880453079196) (lf 131956428636256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 954875284410613892) (lf 9150539922645040398388) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076801099) (lf 1130534358420930582) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473791) (lf 765696608980647956) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286739) (lf 14362402902) (lf 891794095449096212) (lf 286739)) (node (lf 55528357437477) (lf 6641602571436743295004) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047012361) (lf 9150666023434607001652) (lf 7047012361) (lf 7047012361)) (node (lf 62129856716849) (lf 137999447212064) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1663115) (lf 98963160465419) (lf 882793493264105504) (lf 1663115)) (node (lf 6862972516324592599178) (lf 1008892085149630492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434573) (lf 1116994970223149114) (lf 62127843434573) (lf 62127843434573)) (node (lf 1121531563521933528) (lf 1130514570298343492) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013707411) (lf 94568469331996) (lf 1044953872215113816) (lf 12013707411)) (node (lf 8855301943827497287824) (lf 1008898682219397160) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 66526963769429) (lf 116555346903124) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 7453232278088559411208) (lf 3162407) (lf 3162407))) (node (node (lf 10478020867438799912972) (lf 112162668904506) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1414163272303001626) (lf 94565114347564) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1859747) (lf 1130484879725854732) (lf 1859747) (lf 1859747)) (node (lf 3375461) (lf 765696608443777036) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 16644137080) (lf 765703206184730646) (lf 1597587)) (node (lf 1368103) (lf 8264952078723155656732) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 8265060179407863906358) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 1130514568150859812) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 102261695397899) (lf 8560081973902582349860) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 8264916056523206393896) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 1117009268706312276) (lf 14430134419) (lf 14430134419)) (node (lf 210014640521278) (lf 138003608223824) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 99516339626117) (lf 102265856147496) (lf 108857020432446) (lf 99516339626117)) (node (lf 12550824099) (lf 8855247897879028072492) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 1080981565830152278) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522869) (lf 8191147077034557440008) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 16644571256) (lf 4228128799) (lf 4228128799)) (node (lf 11732412989545260630046) (lf 837768492777685044) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16040878279) (lf 1130534357749841932) (lf 16040878279) (lf 16040878279)) (node (lf 3457393) (lf 8560027917512914272268) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221568645) (lf 1080949681804935196) (lf 7969876227838769135638) (lf 13221568645)) (node (lf 3288670247) (lf 837755298638151708) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104516) (lf 100062672404534) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859795) (lf 138000521838640) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 1117004867103031372) (lf 891803990382592038) (lf 1433739)) (node (lf 11879702699) (lf 7527091329569755938856) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406036) (lf 131954281152612) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 7969624018563054534664) (lf 3178765) (lf 3178765))) (node (node (lf 100615985488019) (lf 116559775957036) (lf 1044942872669454404) (lf 100615985488019)) (node (lf 134152566636692) (lf 954868685662224428) (lf 134152566636692) (lf 134152566636692)) (node (lf 6376087639) (lf 1117015860944126048) (lf 6376087639) (lf 6376087639)) (node (lf 3227975) (lf 891787498379329544) (lf 3227975) (lf 3227975))) (node (node (lf 1297054836638056464) (lf 123159664394326) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235375299) (lf 918833286070501428) (lf 15235375299) (lf 15235375299)) (node (lf 62129454227497) (lf 1130494776001740822) (lf 62129454227497) (lf 62129454227497)) (node (lf 3219847) (lf 8560172032700990390284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2751602697) (lf 1008900880973791243) (lf 8191102050933888303130) (lf 2751602697)) (node (lf 128104447402149) (lf 918820093004709916) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465223) (lf 1008911882130292794) (lf 5436465223) (lf 5436465223)) (node (lf 974935) (lf 138000521101360) (lf 974935) (lf 974935))) (node (node (lf 5435957257) (lf 136348770959450) (lf 8191327237512327004198) (lf 5435957257)) (node (lf 132503030849705) (lf 918826689000734760) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804250415255) (lf 1117004865827848268) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277079) (lf 7453178234893030866952) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 12080414772) (lf 102814874558611) (lf 102814874558611)) (node (lf 135252212498582) (lf 954857686116761644) (lf 135252212498582) (lf 135252212498582)) (node (lf 1585320401457315920) (lf 1130494775062216712) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539285) (lf 765693309908844556) (lf 3539285) (lf 3539285))) (node (node (lf 1335331) (lf 16643981412) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8855401024664405458996) (lf 1630279) (lf 1630279)) (node (lf 199018786078794) (lf 93468824084506) (lf 199018786078794) (lf 199018786078794)) (node (lf 11275395112) (lf 720657309608706068) (lf 11275395112) (lf 11275395112))))) (node (node (node (node (lf 1106053) (lf 15033171975) (lf 1044916484390387732) (lf 1106053)) (node (lf 95119098552483) (lf 774704903854850076) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159877) (lf 837769593363054646) (lf 7047159877) (lf 7047159877)) (node (lf 1657386792259289136) (lf 137999447359520) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 81000833945388945089052676) (lf 1116991672695062580) (lf 765703207124254756) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 85769021325340) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583965261) (lf 112163071672396) (lf 7583965261) (lf 7583965261)) (node (lf 25502318652) (lf 1130534361507938372) (lf 25502318652) (lf 25502318652))) (node (node (lf 14161207443) (lf 12886179868) (lf 972874282441359408) (lf 14161207443)) (node (lf 3959857203) (lf 1116985074618499112) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043093) (lf 1117009263874359380) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375405) (lf 8560036922513145774088) (lf 3375405) (lf 3375405))) (node (node (lf 88521223348365) (lf 12483067962) (lf 88521223348365) (lf 88521223348365)) (node (lf 137451504222362) (lf 9150666019036560490540) (lf 137451504222362) (lf 137451504222362)) (node (lf 13134604255219359170628) (lf 738667312554737676) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3506533) (lf 7453178237092054122508) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 837755296490422283) (lf 8191102048734865047574) (lf 872488965)) (node (lf 10846928731713944436742) (lf 9150395794262824747036) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99740291233317385788735498) (lf 8265096208204882935862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 138000119152678) (lf 2023669) (lf 2023669))) (node (node (lf 253963) (lf 12885721099) (lf 8560172045895129923620) (lf 253963)) (node (lf 792728653582860428) (lf 6715425583125804515368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 117660629942358) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260675) (lf 1130534362850115672) (lf 3260675) (lf 3260675))) (node (node (lf 810733704834072708) (lf 117659019165736) (lf 118753162035262) (lf 810733704834072708)) (node (lf 3557187621) (lf 7896026213243641315372) (lf 3557187621) (lf 3557187621)) (node (lf 12765570287405265141786) (lf 123152416637018) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3359035) (lf 909801896486092808) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 13691027532) (lf 6375596059) (lf 6375596059)) (node (lf 12953452704) (lf 8855274923874838855732) (lf 12953452704) (lf 12953452704)) (node (lf 16577847463) (lf 1130491477332590612) (lf 16577847463) (lf 16577847463)) (node (lf 3391859) (lf 882798994848776204) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074183301) (lf 810740301231980584) (lf 909809593470238742) (lf 11074183301)) (node (lf 7046766631) (lf 8855274910680699322396) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849541) (lf 1008906379203444790) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 111062083870794) (lf 2007157) (lf 2007157))) (node (node (lf 1695879) (lf 116555346771979) (lf 1044926379994890278) (lf 1695879)) (node (lf 16040452267) (lf 7822257249148155150376) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 1117024661869101168) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 666607517010395144) (lf 3293453) (lf 3293453))) (node (node (lf 963857191810515078) (lf 11543543852) (lf 1044943972181082182) (lf 963857191810515078)) (node (lf 4228309015) (lf 105564659810348) (lf 4228309015) (lf 4228309015)) (node (lf 123710025162911) (lf 1117024657037197412) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408201) (lf 909801896888844296) (lf 3408201) (lf 3408201))) (node (node (lf 106113677910173) (lf 136353804124246) (lf 106113677910173) (lf 106113677910173)) (node (lf 5704884293) (lf 8855355988668131672116) (lf 5704884293) (lf 5704884293)) (node (lf 8121098345) (lf 1130512368188047382) (lf 8121098345) (lf 8121098345)) (node (lf 3441021) (lf 8191264172823892541452) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79174032212100) (lf 94567328989228) (lf 909811792090742810) (lf 79174032212100)) (node (lf 97318121808009) (lf 8265096193911231774748) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989323) (lf 1116998273187381306) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 138001863180350) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 123154631311456) (lf 111062083518526) (lf 9731940489)) (node (lf 132503030833321) (lf 9150503887250951602216) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571222) (lf 963886875604074580) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195163) (lf 7231862342004387381256) (lf 3195163) (lf 3195163))) (node (node (lf 837755303000948874) (lf 102266795671606) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8120623145) (lf 8265105209906579554348) (lf 8120623145) (lf 8120623145)) (node (lf 1585320401054597152) (lf 1130511267736879112) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359067) (lf 7305577262904345001996) (lf 3359067) (lf 3359067))) (node (node (lf 11208532131) (lf 6346436651858344083484) (lf 11208532131) (lf 11208532131)) (node (lf 14430036163) (lf 98963160776756) (lf 14430036163) (lf 14430036163)) (node (lf 131957301805228) (lf 1130511268944838682) (lf 131957301805228) (lf 131957301805228)) (node (lf 12080701492) (lf 7453223277486374420500) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 1597573) (lf 819207) (lf 693636810148102166) (lf 1597573)) (node (lf 95119098552453) (lf 8855211860285916020764) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973352457) (lf 105565330817078) (lf 5973352457) (lf 5973352457)) (node (lf 132507057856689) (lf 1130531060557086752) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 112711552868493) (lf 918834388870463542) (lf 7453232293481722200100) (lf 112711552868493)) (node (lf 33538124849165) (lf 1116978477548781596) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839167571) (lf 1080976073640771660) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 1130525565549002822) (lf 1941725) (lf 1941725))) (node (node (lf 46732801122323) (lf 123155772080156) (lf 7969885249331675054128) (lf 46732801122323)) (node (lf 3691405331) (lf 6862999537914772619308) (lf 3691405331) (lf 3691405331)) (node (lf 123159866687700) (lf 117654858448982) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178801) (lf 93467615821832) (lf 3178801) (lf 3178801))) (node (node (lf 720662262378037388) (lf 13691781196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4094124061) (lf 7896026217641687826484) (lf 4094124061) (lf 4094124061)) (node (lf 15638225095) (lf 792710508083281932) (lf 15638225095) (lf 15638225095)) (node (lf 3441003) (lf 765699906978709516) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 918820095219302428) (lf 882787994900611094) (lf 1409392645)) (node (lf 11745435815) (lf 7822239228152575868956) (lf 11745435815) (lf 11745435815)) (node (lf 113263389532298) (lf 9150539923744552026166) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007219) (lf 1130514568285077542) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 954875280517398604) (lf 93469628940326) (lf 647215)) (node (lf 1062946280693858444) (lf 7822230227550390878248) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486509076) (lf 12885721178) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3482023) (lf 5460866824533992112136) (lf 3482023) (lf 3482023))) (node (node (lf 7822230220957683957892) (lf 11275157544) (lf 999917870841004094) (lf 7822230220957683957892)) (node (lf 4094074901) (lf 819749697295401004) (lf 4094074901) (lf 4094074901)) (node (lf 14832804045) (lf 131948912345178) (lf 14832804045) (lf 14832804045)) (node (lf 3522875) (lf 1044909887320473608) (lf 3522875) (lf 3522875))) (node (node (lf 10805829787) (lf 117661971955796) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 963875885453852724) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365787955366) (lf 1130500273425743892) (lf 1108016365787955366) (lf 1108016365787955366)) (node (lf 3252619) (lf 972870987396349964) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 810742494416699403) (lf 8191327228716233981974) (lf 188423)) (node (lf 2751766537) (lf 963875883843239964) (lf 2751766537) (lf 2751766537)) (node (lf 1062970472097464516) (lf 1080963973644058678) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958517) (lf 138003206193240) (lf 958517) (lf 958517))) (node (node (lf 7600842271574581133446) (lf 1008923970718318603) (lf 8191237165519779430438) (lf 7600842271574581133446)) (node (lf 62125695672361) (lf 8855274917277769089064) (lf 62125695672361) (lf 62125695672361)) (node (lf 65426780905495) (lf 8265105227498765598796) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260687) (lf 675614715057192968) (lf 3260687) (lf 3260687))) (node (node (lf 50029859676187) (lf 100067638165556) (lf 999917870841004112) (lf 50029859676187)) (node (lf 34638307680279) (lf 7822338316140471222316) (lf 34638307680279) (lf 34638307680279)) (node (lf 123160269275294) (lf 138003608412254) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391821) (lf 8191327221019652587528) (lf 3391821) (lf 3391821))) (node (node (lf 123708011454621) (lf 16107044954) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042021381) (lf 8265096207105371308084) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175145129) (lf 137998776270870) (lf 16175145129) (lf 16175145129)) (node (lf 3359103) (lf 8191327223218675843084) (lf 3359103) (lf 3359103)))) (node (node (node (lf 92368641532036) (lf 105565196288007) (lf 7969885237237047148570) (lf 92368641532036)) (node (lf 792726454291169416) (lf 9150539909450900865052) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449862223) (lf 9150539925943575281722) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 16442327102) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456905) (lf 131950724382820) (lf 909834888277475396) (lf 11879456905)) (node (lf 106114751733905) (lf 954855487093506088) (lf 106114751733905) (lf 106114751733905)) (node (lf 1777753) (lf 116554944168020) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 8191093033839028895752) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236557) (lf 117659958689846) (lf 18143888236557) (lf 18143888236557)) (node (lf 171531867439144) (lf 94564711612460) (lf 171531867439144) (lf 171531867439144)) (node (lf 1013431976714764448) (lf 137997836746760) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490139) (lf 8191020978444014092300) (lf 3490139) (lf 3490139))) (node (node (lf 11476983971) (lf 7527028272577902870556) (lf 11476983971) (lf 11476983971)) (node (lf 5973270597) (lf 1008905279691817012) (lf 5973270597) (lf 5973270597)) (node (lf 62129856929839) (lf 1130522264061280282) (lf 62129856929839) (lf 62129856929839)) (node (lf 12483354682) (lf 909820593149919252) (lf 12483354682) (lf 12483354682)))))))
set_option maxRecDepth 524288 in
private def p38161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37ec0308233010e11e438a87810dc237f407a83ad01814c2e1208368a6130dac4c35307837e4932982c73707714c0e02480f7232108b60e2822ca5ff022c34992fea603022c34980370072368c6e092ff821a06540bb525b86360ea41c6473781f2496a361c6c30e6d1f7e3f087df23f14bf6026807aa5f7093c71f52f9849e37b28c3d1871acd4bde1278e48a5eb4a5412282391c6d4bce2048e5ca5e3398c2078e54a5df012c03d52d388f611dc96952ed84ba388a975c0f72541483e06380cd241d4b7696e8d9ca37701348dd52e99cb64b9e8db8e54a5cb1efc38852e3828e3742970c0ed01ce358296fc24704a235aa96ec29d1c494b6e38492d98f7e1b2296bcd7b236e35e2925c06104a2492a96ac47908fa4b4e71f91b71c794b4602f80c124ce0532967c71f05cd4b3607a80c0a59717ec17352c98c9219042df52c78fc21cda962c3c108d14b0e8db8e9aa58303c40768d68a57f1f3c3685215a42a0b8a95ec4091c8945fe31a869722fe1ed295dc6af25731a5c8bf87dea56f45a43c752b59d364aac75752b39b4a4aac6d552238c6a488c3c752b1a33a16623ebc7d70d2d4abe02980a6a54701249515265a4ca1c42956c1df07714aae2439282a5530f648cf52a7835605fc0608097254b1b643e686cea54703dc03b52a181120124053529f80ce4a7603b929b8d36012402581a4a53311e423e8e98a52f1b74060529580c2018c71e52938906158a948c1ef052d4a3e734928d877a0fc2945c2330212497692e8712a5130ef426e83f0a50f00b414b5285a49a3832941c4f10ac54a0623c847d24ff39ac8db8e68845b022c116527d8096464a93dd1b71d3d49e622489baa4c7017c93152779bf246dc6fd527381fa49ca93ac0710006051a27dc04d09f50b9617280c0a4e7013403c47278e4e11cc6bf4075809601d2938c04b01fa01fa931d263018149be3df86eca4db03c490b526b8bf62502934c06900f1499e37692658f7e1b72931c6df24bb46940a34727858e49746bf80c10c1e0b9637082e50d771aec393526184ca359a92fc0851be1497607a80ed1afd496e0448197241d1cce02f834106f6051c39992598f9a1ba292bc05f007603ac908c0710182484436246fb8f4e1bea92ac69303fe0a5a929d1af05c149461798078a44b489438746b18d623aca927c1b3028d49360c99232a49700e403852498f9a1c3a923c06500e949163e786f6a4870afc920c1f9052d48fe07c83b8a43b4874370523d839e1c3c3e68704a477073c91cc0c1246f48443825235809201e2919c6932463022c0ba522f82160552916c23324571bbc3d38712a453051c03892278dd248963e686c48dc71f3c37152238fc21ed2910c04900ed46560479194a43f017c0a3521d8466486e35d8714a4331f8c3cec7d50f3908b63499218844b089400e822ca433044c0bc521785c2485606092138e3e48463e686d88d6303d4170871f0d621b64060846d08de482a907c051014d483623d847724173a8c8db8eac8f5f07dc121407b80ca01ea35fc6bf0f5d48260278078a40f19a4356916ba2d61a1a902c0f700f1480e3499201811605e28ffc4870af94716289849b0bae4712346c6630a2e1a32101c20104061952360c6c10f9547f633186a0a3f7058c0c551f98cd21aba8fbc6870cb21af43e147298faa1ca28f8c66523e11b0e36187d18fa21a5a8fac5e3060d47ce3e9856ea3e30c841a551ef8cf247928f6c5710fa71e1435ec6bd0fa61a5a344c6610d1147ae0fd8032a3cf1984253851723cd47a633886aea3cf04cc267519b8ade1d9c3ea87848e571a5c8cd872aa3cb198434647b98f7218d23b4c7c70ed11dde3bb87e10dfd478e33085dd0cea1a2a8f0c77f0f1a1cf28efc76523bb1f843bb51db8eee1f843e046898bba1a228ecc1df0b09475e29891d58c6a1dec3e387b8a3a71a4c1ca8397065e0a428e8c7c70e55473e1db91cd860a0bc406f51cb8c9218ec8c251c985aa0a428e3c6ab0c261f7c3f087a8a38b1a1c8e1c56f23831f143e38786a37f1974281849f097146f600d802f07cd46ee032827b00f546e61a3810f026d10ee1e3843aa36f023c24083c7088546d63328348a36746cc7ac84071ea146ce8d58f5d08163d3a8d8c137005a08a28d7c70f0f9a1c7a1ccc69307311d0e3e68742a35b032c06d81e4a35710742028f54a35301ac33d83faa34f03f403b51a58f4e1bba8d1c3230691468606880d70065467e32d859d233b1a5c3c9919b8f8e1f5a0fdc1fb03fa19528ccc06b09020fea8cbc08f1b0a46562418442a03303f40e081e2a02314ec2324fe3a0323f8c26c90108ae7152c2b9519381fa46460328076a31f042c09c41ed8a7611a20f3c1ed018e079a8c6c5f50d411a463308690a317179433a868ca313019407f827700f113ee032827b00f110ee0478481087513d627d864509e9461e6bd852b1b09157633d84f68ab3157406d85588c7b192c31e91858a861a828c1c42f0a5e460634b877722ff1f843e8517d85ae0a4a8bdc1ff051d45e63e187918faa1e428bbc2a122eb1a5c38c87b10fb145ce325863d22e317d48b7c53b0d4114de2a8853708f21aaa8b6c42f0a6945ae3e091698fc21f7a534ca69073e31d28b3c4a9095600ca2ffc5fd0bfe03028b2c549094614ba659c50b0a2632ca343c6590d0d339e24b849b19cd) (ReplayFast.packedGroup 6 0x52c081854926d305dc0bd81d091570364063824526da0c3c1258259038e22ac9b48e311c661aa430e8e34a6db092c12c81c701b6036445593691c4a38c498682fb0c121aa471a5369838e4d447308e6326da18749b4536da6a2036c06c860926d31aa473253659c164d44703532f81d648de0778e169c5706a4066805d0d26051c0e7810326d908c6118836126d209441258e67115738ac9a88e50885b030491b81d4846306fc116805d0d2637246ea80eb059208c41db936704a20eb41d488aa875b08b46ea81c71bc64dbc0d480d901821b643e6871f05ce182c9974231845a4d946c88037038e378c9b78dd5059206fc6e480eb0352017406c937101821b6c3e786b30db21f3438286c50d9e05741d680cd0d2601c4118842d02ee36c60bd81ce885b08b40df8dc901b603340178103021a110c00a8db11bb210b40c48096a6cb08b40e38de326de375416481bf1b9203ac0d4805d01b24dc406086d90f9a1c1436292ff1b6200e4038824b1b964d949575371810637449ad8d90a6df11dc23d8dd9236e375a9b4c1bf01b2033402e869306c24c0470780eb00e21b1436387cd0f9e1b6437486d126d202e41618e671ca24c349ad82970532368c016809526db05ec0bb5369837e383c07581c71d0e06a402e93691b8204140a484dd1cf246dc73d808726d711dc0605369837e383c07581c71d0e06a402e92ff1b46020c060847708e211ec9618e7aa6cf399c1b08dd2a6cb05ec0df822d0352073c6e453638e2608ea9b0c6931c52393c0469240a6a307e49a8535f89da171a9aec067039213a40ab46fd836a021437e475583f20aea3a4c7490ea94d6e044869305520a4a9acc61d0c111bf61d781670e8e1e0437e5357a54a0302983c0eb01c638249838d9aa6ab041c0828ded045a373a9a9c08d26554d46349808d054e0a5296dd2db039d4c76324864126394d3e0638306a69b04240a3534b89461524298534980d21eba643cc87018105d6045869b0d260b4418380c701f605d49a1d203021a069a99ec6990d260afc15e9339859e0a5a995c69326791ce63ea8738a4c3017407581ad039e051c43bd26f0e110eb61d6822d265622b21d6c877075a37cc93093391b6a21dc12292ee875b4ce46da8877048a0eb4032804b01fe01e21d6cd67115a1934320836b115a1934320934313564ce46da810b00ce37d402e88770d262664413882907560eb49a483b504be04040e08deb02ae037c02b81f709ae11ac8d083f3077637e41f8874f0f7e1b7406080ef1bf94d2645693478c9a19041b45345881237e29a1c2d106d14d066f5933f81f60abc18352af811203ec15792aea67b07fc16a82969247271c0908922a673047499c8877048a18e4320897106f20d044f98deb0d1646ec6b382551bda07dc2d682291bf2016c99dc4031bed4ce631c864d06954cde0e683b4a66b1e0435c532f845a036c0e386091bc61aa46f3532985a2090a993c01b0092069c0bb5239a472074a643c7a70dbd22b645693270752261a458c0c701a601d2456c693190a22b499488b11b8e4cbc085815503820724700854b190e1a6c2c048b1a6521a4c4589327264a08b499a8a5502ea05dc06c80c701b6071c0df801b021a378c1db8dc91b621aa40c48de71b22182417d80a6a66b08b49948693190a1a6c997810d0322480c0e38de30a961604643532f8d2618e4326932f06962ed2997c693182e0dcc43b53298d26305c1ab93268d831b043b647af85a21eba993c987135618e432686931bea0ed404581bf264e05e4086834aa64f21dc1b98970a6431f8c3bcc7d50ef11f163e387c4a6131b8406052559bea08b46ea47758eea1e343f447678faa1d9a43bc93f0e431a4c984932110ee4c9c11693291cce375402f87211c1e06b499780d901b6071c7438e51052e49540188e3b08860b0c73d808708ee49b2997d3290e42383c73388770d361a4c0bc8175005a04340d3932f1ca14cc62ef8628a65f08b46ea81ad00be1a4c9868297014a037416082d7087e3a2c73d808708f249b2390c87726524cbc7338693037e05e40ba924d005a04340bd8da31b82020c073803f012a1b443e7872126620a5c16082d705c63a2c999c60f1d014cc634c82bb16b14cbe7338693076e06fc0bc8175249a00b4086817b1b46370404180e7007e025436887cf0e420b84160932d852e3942994c22d26524cae326864106d54c963499324a64f4c8499593271bd94cae1208df526531a4c1d99325a64a31ca993d321045e0ecc99348778d32023404482bb10ed4c9e3498c731bea1934320836926494c8e030869304664a446f85321a6124c849918df5264e0bcc992864d0c824c2a993d3231bea4c84326864107524c2c59f53258752308a991c22d26460bcc4ac5323a6460bdc5ac53238c9a19041b593210c72308c66983a91baa0d6471d82730d163a2466a85cb19994c863498b4705e631ca98ec5bf0b8612243045309a6124c7298fc6990c494c763498998a63719bc2a686aea6134c246fa931985324c3472853179cf611e4745530d81161a4c9865315868225c2989c2931ca14c261d49308a6230b3c1d9530d852a0a4c01680d924054c263268641261a08b4984530d85321a4c6f8930d011a4c3e0f78294a61b0a643498df1011a0a54149803103fe037416082cf05ae110c6f68df31c0a)) (q (ReplayFast.packedGroup 6 0x110c6ec846d1bbd08de3268641028608dc3a2928b06c20dc412a8c8126ca4e1c0718dbb028608c406c81cb272239c46d5935b1cc14e4608483610592017411c938f83521c543c086f1029a15342a78c6d03b6312a9c3c36104aa0b240d48e1ea6ff11e423e9372a6cb08dc3a2928b06c2095464082c900ba03b49b2937f1b764e1c75e4dbb86c209546dd8c80a70f02141648e610352036c06c80cd0d260a5c14980310532110c90b84791d514dfe02e82c906c209540769365190202140d480d9019a1aa434986b11cca4da614c8292a6cb036c06c86090c1646bc11c4c81859208c406d80d9019a3204991870f0f9a1c7c3548e050c12182c9b28df301da0b9a9b2c0db01b21824118861d1bfa1084701528b8e8a09541188df50e8a050c945536381821b743df871104694cfe16180db01b218243058235235f46bc173528b8c9a19041b8835925151ede3ea87b70c694a2e99681a900ba4a2c06d80d9019a1a6c34c869305860b2c7338e511d160a5c149935b0c1200c46d182f708863a042328e7b08922b3a93ac0ed1c3d36ee1b082c9035201740e1934d0dde1e9c389937504a2092c9b28e0c990338040e18de88e8b08dc70481c31c924b4c06c81431c7619343208371046237b404281a901b6033402e86930e8a3934304860b1c6e0a5c14980310532110c71f852b18da0bec71c80ed058a0b92636c693183e0ea46364745846e38240e18e490dab1aa471d45fd80ba092c01d8070846f4cfc0d492750daa03ac0e680d9019a1a4c1648e1f049617f41498745021249840bd817f046e0edc6ce92af1c491d1611880d9019a1a4c1498df08bfb1b540d4927501d60b2470f824b2682050c326864106e208c42fe8c811be517f60d480eb0592387c12581cd01b6036402e808502124d3493086ef0dda1e9c3df82370dbe1d141db82fb01820ebc30481631c56313c2fe8c508dab49d411880eb01b237b471d81090daa49846cd817b02fa36ec90793631c6d49d61ac9274a6c70a6402e935b055a38e471182c504ba00ec170807126ab4b6439146d5846237b404280eb03520364066869302fe073c38587a71c6e1b541498299006e0252996c0d9019a1a4c0f7932ca67f07340a1823103963a04204841f267e39e42738e84a67f036c0698409082a39e473b83bf07f54c1e2048e80a4eb0d5c71d4707806e4cfa11bc23103524d043838df3046e32066f593511be108de07581a900ba092c0f892750f021c5411b470783524d0438380eb00ba4d3437487cd0d8a32046d09307006e092c038534181d609441618e1e990301740d4934d0dde1e9c38986e90f9a1b14367870701d6320407580c701b20174122824b04b20c1c187829926824d8c1658e2b0c3a38ce73193511c654d0604280d9019a1a4c0f78005052e367499fc17f012938ae73293511c691c1e0d480d900ba1c1c9a686e90dde1f343d386c50e2638ac122825104964c1c9ad933f1c494c1e06c93609c5703ac02e8c8180e2001411b470781d608c40d480d90e0e387c1618df326b637c2383c23101b20914128824b268237ca118c1a901b603640668693037e08c49b487071902382471b930d052e0a64016803102ee110c0bd8e3f010e4e2498381cf24c21c2c9aa87a71b761b5497f80951b3532069b481bf038e08b49a9937f11be4e1c64048df8d36190432580871c16396c97491b709ba13f42c08e5d0ad6237a640d37f26a64da40df81c7045a06a402e8e511c1603ac6408e2b018132069a98e0b0d361904349864b059a39942dc85811cba13f472a856b09ba0eac6404e2ba6d206fc9a98e0b01d61c1c715538d9b2a4bfc6db537fa6a6071c7304e2b8db21b743e687bf0e0a1bb47154e9588863a7c1e084031d291c1e9b481c70e0e0d5c7434707846206fc0d480db01b2033402e869326fe4c1c71d8e0925a64e2471b930d052e0a64016803103f205dc2218e2302f638fc04387070f9e1b4404a8d9b26b638e4162825d242d1c1e38381cea717392c2108e44a71300dc01c8d9b25fe36ea9c3c47f08e211ec90693858b723a6a9c1c2cd1cc94e061ab8e7aa6ff4d4c9b4937186ae39429b4c231045a373c455d3531ba108c60df81c7045a06a406c805d046222ac6e48dd51bc603ac164936f26d24dc406086dd0f7e1c449bd937d8496372c9a88dd0a6f70364066869304664a469488dd0a6d308b44558dd5059206fc6e480eb04621934320822f06e201741db8dd304a2226c1d648ab837e01b4455936901d64b047065369915603649b4937984a2092c9b05369846206a49b482c91c3d4dd606c80cd0d2608cc914d2911c15387e02e92750f021c54119800f000a48a2455c231038e06a406c80cd00ba1a4c455936905924dd470f92750f021c541199377a522398293ac05d0d9a1bc493a5375837e036407580e31b2a4d6c7054e1f91564da4164823100ba387c3d3871304714db623f920c9c3f22ac9b4823126ea4db470f5265a4ca08e270fc1bf01b603643548e210c12387c2108e16a6eb1c2c37788ab26d208c4116864d0c8208bc1b881bf01b6036456886a9183e38ac18086091c414da611881bf038e06a4066805d0d264c047078e8701d601c436286c90f9a1efc3748709028e052c081854d26d1387e70f861d1c414dce70991b71c214db638586ef0352033402e8693028e) (q (ReplayFast.packedGroup 6 0x485414c829503de4d8a74ac08d0db61f3c35986d90f9a1b3c748808500ba1a4c167935b05260a5c6d5829903de00dc215ce95012a10ac0b0c16100293a4604e8e91276a1aa49d953b59d0246dc94853b3a36e3a8c9d7c4091d654e7632485c68e0f1c1c7514e95806e0262748c09d0a563ab43548e7a82cb1aa4756415f86aa38fa04ece91013a023c8db84851d290276748809d05ae398204ece911d523abc236939d1cc218243058e911d5e03bc0b280850462017434c8693011a4cac14982971c920a6401181f901be38c417e824b1ce218a415f82c3242a177c04e815f13f54e767488eaf0912102474f539b81da038c6d0538584a208d2746c4151d194de612893629d233a4416b852b26f13a469c293af2736023c22183c1273a10242018e90a7374e149cd53afa70a14ac2428e7aa70b14ac0db8085270a4e849bcd37925d14e163498e5b011a4cac14b81ef03f24e120b2c16527664ebc983939ca7673a1c04286931cc2023499582d727420a5c7248ea903de07e41648e3104963abc02e80ef08da4d8a90ed21d01814ebe2958165010a1a4c9bc9399011a4cac16b829703de07e49c293a18d264e2e04682d7052e00c42428442a70b01747528e3f1c5e03bc23882c926b14de62958693265e023c24284430062102472e82d7052d4cbe2048ea4846f135c0a44231846e08c4077938b270a4d4c732932f26f239429cfceb30d523aba9bed3af1d594cbe997823184624df2961c473258508c69cf823727164ecc9d281c926a64e8411853b3a73e08dc9a993b1a72239429d7c6a91d514eb66f1852b1bb14eae75186a91d3d4ea66f384791bb14e9e9a98e550b724e829d2d3531ca239542dc9382a74711b475946b58f7e1ad29d0d2e908f239929b8d3831ca108c6118823726a6497c0d4805d01821b743df86ed1ba24dc49a6539fa71608dc750c5a70b723a842108e9aa73b39e474391b7273714ac73d5399a5d214ac730539789ba05229cad3531ca14e4e06d80c7019a1a6c34c80a7015a007c02a844308bd4e469698e64a71708dc9c3d35325e54df611b9353046237c29bdc389070a45fa9bcc1c325a54dde26b9373821205229b7c5a7081e102475852f18d5239c236ac6d50c114b4e3548e60a5334d4c732528ba36e3aa291bd2991d4611d47564e238db203023a2c5b90b4e4d4c97846d58b4e18a22ffc2c51ca108de11881a901b60364066805d0d2617fc3a281c10daa182430582371c4637b47048e4925a6021407592371c720b9414c82931c6d48de71186d519024e2a711c23701b21b543a281c10bfe08c4066805d0d26388c7008e1d010a03ac945923724ee39c49bb933ea4ef19243208c810b863abc8db846d1d5148de0d480d9019a1a4c9bb93629c4708dc06d80d90e8a070411881a9019a0174349928b1c4637a407592291be20a5c01881ef08864d8c0438dfaa45311dc23d92769c474a2c11b8745038206a402e80851c46484c91b936308ee11ec9b9521381b2033434992289c470214945823701b206a4066805d0c92190434980eb1c4617242e183ef236e484c0f78005052e4ba423b9210a4274d8c2388e3388ee3a92711c0eb010a4a2c11b86d50352017471181f126c611c49b78c811d61388e0758085251608dc06d80d90daa182430581a900ba388c9b78e330182484c173536f81b20334349847708f639cc99f81ef052e4ba2739ce730b4a39a2945c251049609647194e4b9be632047014e338daa388c73985a51cd210247374e23990238ca11bc0db01b21b543048745038217fc11b8231019a1a6c3498e2305920b0c92a8e0f1d0e3944733829319024d6c17b8e890346368c2c08e8104b24a2a711c0db01b21b543048745038217fc11880cd0d361a4c6f68e091c7639241628e371c720a4c640935b26a20bdc72581a31b36388c2c08e4504c64a2e0bf856b14091b5636a920da41a0b2c1668e3aa41b39341648e8a8dab4a2c2ff823103520364066805d0d261b547268e051d7a483404280c10db21f343628e65052e07e42fe8e34a6cb0c041db470788063a5a36ad28b0bfe1b5472487071cc149ee93d8ea88e0f08c470080850352036c06c80cd00ba1a4c14b803103de07e42218e311d52092c23c93628dab4a2c38393650daa03649bd937926dd4dee354932ca6df11fc0d4805d010a4d8a9b2c2310d5237d2383c47f251608c43838ded1be208c40d480d9019a0174349829726b64d440f78d931bd6020c9acc24b26c51c1e3a281c10e0e1aa4707470788fe4a2c0d4805d010a030436c87cd0d9e1aa404280d9019a1a4c728829326b60a643838da2a523102473c528b8e8a07049974745846e08c46e385ff1bc6033434980d91ba20a5c6e781f91b96092c9b78745010a06a402e928b26c60b246ea528b81de377a6ddc255046917fe11b81c91b9e17fc128937d1ba5320606d80d926b117fe11b81c91b9e1d146ea82c900ba17fc11a474581b2033434992908bff017411b81c91baa08c46e38dcf038637240758745010a0b24326864106e206a406d80d90e2a1c3c3c087cd0dc21c7c6409367076e0b9c992860b0bfe18246f34c81839208dc38a87810dae374411881c91b8e02140e18dc901d60364066869305264d6c14c87071b211d1604282c90352036c06c80cd0d264dec38a87810dc203046e882970062) (ReplayFast.packedGroup 6 0x1934320848509123a947578e451d360ef416480c10dba1efc3a7928907e2377c26b8160800f004c003846b08de11cc23693cf2415001e0098007010a08c402e8e9d0ac64f3c26b920d08124eba74ec487252138b63a687cf0eb9004e0038231002611ac237847308da36949054013836a001c042823100ba1a6c00985630abe369490680c10dba1efc37684091d3a38b403584e70b0a4f34080935b811a0b3c06f4e9d8462158c26b84091c7a3a446eb84e91d3910fe047843e9b4b1c1c8db935a8027001c245920d010a06d402e80c10db61f3c3ae86d90f9a1b3c241848701ba034404e86930812369474c4007813a021402e8409000e4f5c0098e871cf206dc03591b71cf64f3c90680c10db61b743e787bf0eba1bb49e983bb0022107c1fd8e8509ae13b40a48dd4a7af11c4236927a8027001c20493dd241a4eac9ea91b7010a06d402e80c100261b6c3e7875d013a02149eb8e2a802702140da805d01821b743df871100264f7e1aa823aa7bb08c438382d30c1201ac30e93d927b7108473153d98d26023414982fd01bd36ee08081e4800f102404e808500ba034406e846b1b763a1c73c81b7236e122473d920d01821b6436d87cd0f9e1b3c3ae93d3000e39443498e950526368c14c844901314f4e21a8e5108923a546d14dbb88d6102404e808500ba06d49e9920d01821b6c3e7875d275646dc7158dbb27af1aa47548e61086a3a542248daa9b77102402e809d27a611ac04281b5241a03049ea86dd0f7e1c440098dbaa7ab39243548e4ca7a706d423580dd01a20214349848509123a6471e82c901821b6436d87cd0f9e1b3c3ae8da5a7a610d40038e551d2a0a4c6d2829901314f4e2248da51d2a39529e8cda31d2a39420b0c36902b502760b0809d1d014ebe73c92ab1baa04240d993078182499c0a4409da60e027411893af0ac6058473c84e7083e3a129e7c2d30c1218742108e889b3336641dd83bd265e4ee604784429b3311f4118856309ae36629d7c161013a121c73c9307a60e05860b0938781da038c0778da91cdd4e1603482d101bd36a66d48e951cb91c1e32486410e0d4d661f792c38c9219042e34e93881a100c7494ea3811e110c1e08025087e1a6416880df01f607b274ec41f1d3938b61188e2d0ac6135c02e93731d454ad695a8dde9d473a8c9558de69d2306d40428e909c5b121c2458ea28dab0b6436a470785a6182430e85c282c306d404e808502c210a4047848308860f04716842b27421c1c961920a8e0f46dc23e87069c5b08c4241856309ae023c22183c10776009401891b700ba1a4c215932b27420a5c90682cf01821b743df874f0e0e36647168e3c9b3301741f8442b88524bcc9744161a75e058423984791d4905869d782cd036a0274042823100ba030436e87bf0dda05849a993871caa4aac24393591ba105869d782cd036a02749e68161085602740da82cd010a017406086dd0f7e1bb46cc93778462017471e92ab090e373c9acd3770ac5366604682cd00ba030436e87bf0dda1b643e6871f04621a4c6cc80d501ba158c26b8e2d25564af4128935926f30a5414c82e0a6b31b743df871100ba4ee295ec05d26ce052c6e94e2d811a1b743df87110db21f3438f82cd046201743498e6904a238b414c8295005a07bc119835106c205546eb4e2d859a0b8c3078e9a9b330234118869b0d321a4c1498297004607bc0fc82bf1b32121c2b1855f01be139c07c85849b331b743df8711059a01749c28e68885702341668085036a017406086dd0f7e1c443a782310d2610ac71f8e6b04a208d411c81ef00260d441b0829707e2376406a84d702b510ae04292bd077a023402e80c10dba1efc3a782310d2610241f884d70ac6037414b8e6f03de4de20b0c08d010a0174060809d04621a4c16793511d2a0a4c14b8299004607bc0b086b308563a62359c69b090e158c2af80df09ce04042c2442b8db61f3c35986d90f9a1b3c042805d1c5a369401d842a82c3021402e80c10db61f3c35986d90f9a1b3c6cc803b26b238fc6cd83bd02c14d6602e93589b331b6c3e786b30db21f34367808500ba38bc6cc83bd006e05860b08094a79b0b3404281b5046238dc9798e552556121c9e68dd0a75f02749da8ead27463994046932b1c9a48340da808504624ebc75192ab090e379c9e6c56302120d8426b92d09c571b743df87111cca02349958e4d241a08c402e86931c560b3c12581f1052e08cc011802d06a20d840aa8de6a76b1d14118848b036a4d6c9e093b5278a4aac9de8e371c9e4f2e6e893c984a24f1e1b08e1ea78b4f0c74c846d1d354f0e23a846f1d494f0616282c91c714ed6118935b036a021402e80c10dba1efc3a78711276a4eec9dfc48b0ac6135c0da808525564ef471b8e911ba14ef634c82d70c12169431453bb80ba1a4c71e8e551cd2023416b829704a24ee60f78234a76b08c4245856309ae0174946932ea6b7122c2b184d70abe06d4042869b0c92190416986090c3a170c03592ab09ce161408080df011a396c71b8e5d1ba20b242368e9182120d84968409d9d2202748db8e9f08123aba04ece91013a03bc7574e95859e4d6a04ece911d523a1c748809d26a6398204ece911cc23a44724809d1d7a11e404281b500ba0b340608e951ce209449da860f1d5d4ede2f3917ea76b023416686932767)))) (q (q (ReplayFast.packedGroup 6 0x1236118848d0ea64d4c1688e9d24891d4e246800704621a4c3a98da9011e46dc2218df9005e05e26d4c7531b524834246823124ce3a741678e65045a396c6e881b90ddf1a4c045823102f2040c116805d010e11e471b8dd106c2051c37787a70dbe030407580e31c1649346ce5267800e08c46fc8e05248a01ac04682cf0d671acc9334753891a001c1189281091a08c493d856309ae36a490687531d3a0b3c979475387de48dc003805d1bda37ec92283bd26a20fc46f5875303e2092c3c0871504694a060478443005e0f04901933aa4f736a4246823124f63a741679390a4f7001c70292678d52380274ec69b0d263a72922c0071be112362468e9b81ba034400382310d2637f40bc802d052e3972246cda908123a6c922935325ce4d4c24685ad27b54996354927aa48b001c2048e9b1b4a36a490692449d37037406b80d104621acc74d524581de037406882310d2649141168179005a040c14b92e71d1b11ac06e80d100ba3a3471b8dd1010e0d84060926725c54916077846b01ba0344003805d0d2637e48db8df11bf64d4474a8293010e37ac6c98299018200ec22492a5013148561b593289d4706e46e84ea186c2051a74bc2c91c6d36a6169800704621a6c3498da91bea3a04045923302f200840868e9709124a4274ec08b246605e4010810d1d2f3a7406f4da985a6001c118869b0d2636a49a98e5d1be2022c9198179021a3a5c9c28e9d81f604040d34e97800e37c4045848908123a6a6f1c00704621a4c6fa8e510116378a6d4c2d3046236a4383860900d616949ec93db1cb936a66d482d3000e0344242848b09123a5c74d8e8d1b4a0b2474e4da981c603bc6d44e9d810e11ac003805d01821b743df874f081237f4715822d2512377a74dc00704621a4c6fc8de31ca93a5e00382310d2637b46f18e369d1b001c11886931bf6396c6f1d28702f136960dc81bd1bc608b4700474d9cb64d447174745a48a1d32003d387000d02769a383b318d9001e003809d1b4a3acc23e84791d3646dc752442ba50239d2003c09d000e0584728842b25d210a423b93b51cc110ae21593c282c311ac9d093bd278902763a28da51d42021402e8e8d000e05849a985ff01821b643e6871f013a39942ff83b304ca4b2c66047458e8a05866d28e8102c23694750808500ba3a5c90680c10dba1efc3768e9d1c9a4ddc96a4e9d9b4a3a84042805d1d2e483474682511d3a3a5c73293cd25a53a7604680c10db21f3438f869326c607bc9bc41618c823a5c32481609d2f3a346d286931c8a397474082c9011a0b5c14981b505324af2746cda5000e39ba6d2cda508de11cc23693d724163a348db93b51cf53a36237846d08d63a64047844307823a326d2cda508120214118805d242a3a5c9a993711ca206d406086dd0f7e1bb475186a91d393a8e6d292991d2f48546d2823125863a5c0da81b324ca366274bcda5241a3a8c042805d0d263a5c7458e3b1ca2183c128808d27653ade14c930e9d2f3694906808500ba030436e87bf0dda1b643e6871f1d46102474b860f0d520b9c12893771c913a5e6d2920d258601ac90a8e4d083e105475b8e97077e0fec26b84ed1d22379a90ad21526a639449a98da5081239542439390a42b369496184871b323694751920d01ba0344042805d0d264a0c7458e3b0c1e094490a829926254a0e6d292c3090e0374068869325060a4c14c92bd27a94b563548e48a57b021402e928b84a2485a941cda527213a8e0038da50812021402e8e671cd239d472781b5059a023499580c11c721b743df86ed1d464bc4118856309e2135c95e4ea3800e121c9784da58812001c6d293530daa122472a4da5881208c47518da5036a06cc6cc8e7924cb4a0c6ea4da588123a8c0038da51cf24ef47284da5800e1a649328629010a01742048da5058a030436e87bf0e223a8c94585a51ca94a2e9de93baa4cb10246d282c508123a8c30482d7010a017406086dd0f7e1c4400393bb0b4a4f6a751c007010a017424584891b3238f473c82c901821b743df8711277536960038e6909124ef472746d58d321b52003c231000e36949d3926508d611d423d8eaf1d4a3a8c2af526588d611bc239846d27ae482c2af85b91d463a62750c1b51d0138ae2458eae9b4b369400393531cb936961188da51c5606d40d98d991baa158c27892909c573694003808500ba10249d280c10dba1efc3768e2b26a608c474ece610ac6135c02e8e5509e24dcc6e84e2b810a01740038409274a03049a98e9d1c56394274ecea1000d38ae3548e2a9c6721dc0ea4da5881236940da8d99090e39e26d2c00726a6394400393531b4a4dc4042805d0182102471586a91cc2121c72a4da5800e4d4c24484091ca936660da81b71d0d004e93280c0800f001c7408007013a08c43268641002611ac6cc8da51c663a6c8db92ab06e24ea475992d506c218046274e3388fa3aca6cccd9926da3af423e847925164eaa6ccc46b0e0e46dc7198eae802706d40038085046201740098e9d1b4a483406086dd0f7e1d3c3768eb31b324ddc00980071d3a06d4042805d0462369490680c10dba1efc3a78eb31b32158c26b85471d224ad274ec6490c82121c24585c68027001c009939f04621c1c169860900d64f6472e4013800e004c9cf416187de171a009c0d7036a001c042823100ba) (ReplayFast.packedGroup 6 0x1a6c74a84650d26023416782970c82192c1188e7b1d024f447438e790ea611242958dd509fa137466e46b58d260234167829700464f643044231810a379c0af808d059e1a4c1498299052e3a549a8929504624f1471e87530d6a38fc6ec8e991d4a369c75482c906c2042426e80e925a11ad611886410c9a0dc438380cb252a021474a8693011a0b3c14b81ef00460074149829926a2377c08486b50a56494463646b59d5e3a7c7188dab077a010422480e90132005435a86d29bbf1a6434d84650d264eb46ef8d91089231e41d48c2c9c7b001c6fb8d7a8ea700b4011864d0c821d4a6fbc0071ade35fc6b58d610592010422480e9091b4d5c04c415f8c9219040af8de71be206d40d98d99091a37526f3cdf71bea06e46d28de71b8d37de0da81b31b3237546f3d2ab0461378e12280789bc30d546e14dd78a564eb41b08e489b870d5c6e748a784fa01e20afc8a71be2057c2218e511cb638dc6e88e6508f24b0c96984870ac6135c74880071ae203fc03286490c8239740748d9d0092370603c827d0b7d36a61c483850a5a237e35293b6914f37c40af82d30c9a19041b880070d361a646b88e511cb638dc6e8806501fe0d8446f848901be022445388a308ca10bc44f48df9ba2190432582311caa13f473084dd0a5631023aec3551c991d4e1b481548ddf4a7c80c46e98092464a373c0071ad203cc6bf415f82be192432093b1091b4aac2e3443589ae4a3203fc04f04fa01fa0afc0071ae203fc03382d302be037c00c807682bf396c72e846d1c6e018472880071ae2110c92f86490c820344245848902be03040748d9d0092481413e85c282bf396c72a83bd1be23984295846d000e35c407f925f0db61b743e787bf0eba1c4421a8445088e11247298d9d009e02ac90282f302be4bd2221ce971ca1057e1a88c6d02be14ac1aa8e48846f1e9c373423189161c1a003c00704621a4c11b8df5011605e4017848d1cf6110c06e8de2891b08dc24686cfa72a38ea246c087000e08dc92a8df50d26022c1188179021a3704919817b091a3a349808e6724961b1c3e786d10d9e06b47078e81249a368c22480968d9f123411b8e67000e49546fa8693011608c40bc810d1b823a3492586c50f9a1ba436c82c3010e040c02e80c1029211ac23b84d70ac63a1a11bc48d000e08c411b91b70d9e4d4c2ff87530dde46dc0478429000e08c434988df241637e40bc802f0886120c93248df811e08c402e86931b8636a40bc8e8d005e040c221846b0906375c06080831ba239846ce924d11bd375e02e86dd0f7e1bb42048ddf272e3aba6e1c22d1b511d4e24286d48d9f08dc8db800704621b3c377cda50906158c9dc9267078208b42748e931bf11b3e24693c1046e46dc21480070d9e49fc6fc8e3d01da08b46eb46cf846e1b3c04782310d2636a40bc802f08861024241939e8d9f46dc0038231090a4ee401783c1240637dc2018df8846f1b3c9a99245045a3a8c36793531cb61d4c3679353248a1a4c045823102f20434081802f005a1234746822d270608dc02e80870dde378406046efa6a63744034805d0db21b743e687bf0d8a1bb472a8dbd25c600e41a880710292091426b824301ba0fea367c2370ea61234118869b0d3248346e1822d0d9e06e40d78dd31bce37646e4924d0c4a377c2328d910c1e49e2367c48d0ea608dc9068dc31d1a08b4367927b24fd1b3e3a9920d091a08dc6e186ef0d9e378623c93a28d9f4c3414c80870d26022c1188179020648cc0bd8e8d045a017406086d90dba1f343df86cf0d8a1bb46f08e69271202546cd8071055a4bb2734c08700ba0a649454de180ba374c7508e388ddf1bbc7324dc3800e08c470292451be637ec6fc8ded010e11e46e181b91b4a4aac6e34dc384a203b4003805d01821b643e686c51b86371c1b080129b87094407680071b86042c9258db49b8701ac046800700ba17f40388deb006a00f40fc8033077e37da11bc753091a37849a99245045a3a34751924527060fbc91b8e69265e1a4c045823102f2040c116938300ba021c6e880c10dba1efc3768dc3046e158a734d2450d26022c1188179020608b41f7923700ba396c04380c10dba1efc3768dd100ba4e5c7304de18ea64d626e1c4091d351d4e24687530daa370c3a9848d000e08c4734822d1ce606e40de8da524ce158c2738de1083e4ad2739c48d0ea6370c734822d1d1a39cc16b8e37091a1d4c6e18e69045a3a3473982d727824f2c2468e4e9ce74f0434c86090c5217242d28e731c7a499c6ebd3c91bad39a60038df9277a37c26e1c753091a1b543a983ef1b5208b4933848d1d1a4f046e182d71cd239ac93dce3f27923762933c0070462190432581b9035e36946e485630abe3a762bc84f89d1b08c407580ed250a4e6a734c475010e4f0402e80c10db21f343628693011608c40bc810d1c9e36f49258e369b871a4c045823102f200b414b92f29b53001c2048dfc8ea71234003823100ba1a4c06880d701ba11ac2458489270e36943a9822d02f200b4081810d052e17fc6d48e691d32375c6e180870072030436c86dd0f9a1efc36286ed249601c40a38e3d048a0d441214da9a6de36a22ffc5ff1c9d36a634980dd01a208c4246875302f200b414b8103045a001c2458da5270e4f047464753800e12249a28dfc891b12346f182cf1ca1)) (q (ReplayFast.packedGroup 6 0x1a4c7328d5d1c1636740bf8a6114262924533852d073a0e2446f409d82be4f040da80850d321a4c0e5808d05ae0a4c14b8299004607e415f823101f229040b080df013a122471f8e6b1c5e3a9494a82470e0d290634c815f0396023416b869305260a5c0fc82bf046203e40f780232782193432080db038218241b884431b86070c0e080071ade361496f8d6500c208d40848361271d027634c815f0396023416b869305260a5c0fc82bf046203e40118299278206d4042816101be122c2449295190602742958e2b25ee1c1e07a92168463072c34982d7011a0a5c0fc82930532057c9e081b5010a08c471f8e6b1c5e384c030824701e2058490b423182be072c04682d70d260a5c0fc81ef0046007411880c701b6182422187071b820a0403c4707800e35bc96092df00c24cfa221c023003a001c03b8d7284631a6404682d70d260a4c14b81f9057e07bc0118299278206d4042800702c208c424580df01ee110c6b94231876e4f040da80850d3608c422180f701be12242c092951482391470487071c91290604281b52782290436e87bf0e224f7a221c0071ade4b0496f8061242d08c634d8e0d1ce214ac2c084431cdd072e72d81cb01b60364304815f0c9a190411881c103860dc460981c30382031c06993c1000e35c47278e371cc237446e5806102120d84731938f04a608e2118c1cb01b6036430480c701a6057c63c8c150461372e0248dc0982b07249e08c148463193432081cb01a6031c06d80d90c1231e40e4823098f3057c1db86990d6631e46e1c0490c5237062ef80789b47057c1db874c8397072c72d4c8781ea11c406041d383a6299c530870b0862321a6c9c6df0181320e60b8e7098f31a6c0d18d9d1c163984615c17f0a5629820e5c15f0d66072c61586e918f1320623692cc98f3122c2af85792782393c6ce8e5d1cbe039c23693bf080a3952615cc171cc1304e34d869908ca304a60bc52b0139304e32686410d2636747308e5d0a56112463c83a906d230b20e5c6b300ca4a8c0e54a41947a39bc70b8eaf01e24daa51ec46d018203d40798e0c8e9b1a6c2c08e0b1cc23974383c52b088715ac65e41cb82be0edc34d864d0c821a6423281cb0916157c2b1858509d208c61b88a3c83971a6c2c08d9d1c16398472e84490ad632620afc69302be033406c81a9039637d46fd8ded010e018416482311be238149a88e95052611e46f58d9305320104221848d01d237f2221c4491bf908c66f682c900c237ec04381a901b2033416e86931c9637f42368df126a23a5414b8deb1b2607bc12684428397057c06c80cd000e19243208693039635d411887071ca1110e07493628463072c0038d7502be036c06380d901a60334349860904620a4c14b82f7003a01e2118c4430396057c6408e891d0238ec73d80071aea031c06982312442368a118c46d265a018404281a901d2095c9b141cb82be036406680070c92190434981cb046235ec72d87078e0e0a5a118c1cb241a057c06c80cd0d36193432486410d2608c41b8874d0386304c9a88e95052e068c3838085000e35bc6b28d8b1ad235ac6b0806106c211e4020817f01ca2914953842f1481304e0af874d038608c40e580c701a61acc910864d0c820dc434d81a30d2639946ae8e371b3a3744705836102fe290451c8da914891d3632081cb02be036406686490d264e4414b87530e0f37dc2df42318396057c06c80cd0d2607243a98231003a0a5c9c84231818e034c03b41cb8e0e057c06d80d9019a19343208c810c12072c71f8eab04620dc46ec83610d26396c3a68293049a0bec17b8acc84633a9406d80d3082610747478ea7077e13b41fd41cb82be036c06c86091902033434d864d0c821a64349823106e2072c9a88e950526119417d82f718da305c0e181a31826370c1b08dc91bca36446e5817f049a27f2609cc6d1826058c51d4c178a56320404281a91c62377c6d58dd724ee39247578eb9049a017c16480e90025072e326864104620dc40af84430396070c51e8c15838602140d480c701a6001c6b88e5d1c1638dc6e8804908da03cc03083611bc6004a51ec69b0d3211940d18e5d1c1638dc6ce8dd1089205fc1b08a3c83971934320823106e21c1c1f7815f000e072c60a8c1718da1ba48c34c1781b6036430481d705f64e4a60ac69b0d32377c2328e5d1c6e36749cc844906c230b2118c15f01b6036430480c701a6033434981c1039230549a88e9505260a5c17b801d00f202140038d6f1ac236146bf8d690dce35ac03082c908ee11241184c1582be07240e0870707de4d1c34d85810d26397470593991cc215ac62583a91905304e3498c17182a10bc60947078c82057c06d870727391ace0038d7084630104953415f8d26057c04682cf052e008c1188dc11bea38143598c2a9b8308c4349815f011a0b3c14b8023003a001c6f38dc11ae9379e04282310d26057c04682cf052e008c00e829305323a549a881b51b82379a6fbc0ff004600744534dc181fe19243208dc09bcf001c6bd80071b1611e46b780611bed30ae11892c28d4b0e241c286a522fd1d4e0038d8b0d6b1aa46c242318d26057c04682cf052e3a5434d864d0c821a6432584650d6a122c24482311c0237e46fa8dfb1bda37f46c9875308920dc46e384fd06c21374615423182be1ad4244848b0d32) (q (ReplayFast.packedGroup 6 0x1c0af8d75088609f4728930d059e0bdc98e4443800e110c6ba42e585ca31b20afc09d02be03fc21a9190888710d407f9246886b012c045869b0d264c9a172c42f05ca0d5c60c442b885e30621a4c04d23110b966e7835518310a4e02f80611b9d057e116808b000e1a4c6b78d7b1ad2359416481af06c2057c6c58d71059e0a5c0169203038e1ad20afc08700c2001c34982d31afe1b9c23680c10dba1efc388823b03de0a5c6b8409d82be02749a98df082bf02749a98e51013a4d4c14985ff036a057c92f80070d3235c47278e5b05ca091413683b305721ba46ce92dd01ce2d645a988610862485a172c15f000e02749a98d7101fa01a491a809d26a60a4c72783b31cb61a6c34c8d9d05ca39943128e5d08ca183c2248c9e85cb0a4c04e806926a6057c1d980071ae2193432082d905ca007494d824320320daa172c00726a635c407e92688527057c080809d26a601a40038d7104e248d404e93531b3a001c6b88e5b02be1a6c31c864d0d320b9471283490526012c94d804f1b7a394c23381830682112c51443898382037a172c27100d249ca149c271020249a20afc293013a4d4c0af8e5a855b07dc113415f855a02740af83b726a61a6431286931c9e39946ae8e5d0c1e334c6618da918e90b6e07880e51b410ab604e815f076e4d4c36a848b0e990a4e9ca809c82cb4d4c72d415f813a057c0b493530d3239740b28e55052616b4310416581fe09c49a9806907fa0592149c0ff04e20b441da830e82d34d4c3594165a412394a0afc09d05a24d4c35980ff0b7209c41da830f0c3a397472a84071cc5027632686410d32057c04e8df51bf6059414981691c0a18941b483b3055905a66f98dfd038637b403080871bea4f04245855f0af237fc1d98169190206e46e392ab080a37e20b4c6dd0f7e1c440b44293813a37ec043815f1bea380414986a91c090a4e7008df51b4a37b403093c11be637f464386dd0f7e1c441d981699bda37d4326864106d24be41aa889d26460b5c6f84165813a37ec0af8df5278237cc1db8de902ca05a47028df31bea193432486410d3218946fe860f05b6171c1b881c9255505a66fa8ded02d211b46fe416981e206bc030808701821b743df874f052605a46fe429381e206bc030869305ca0a646f8808d22f905a6245860b0c22182470180d90b4a158c21a8df882cb057c04e8df31bd203c46fa81af1bda01846fd80872782380491492f906aa004a04ec15f013a39ec0b281690766070c00382931ae905a67338e3b1d0e14ac1d9824f1d0e36640038d7501fa0b0c03080851d02321c36d86dd0f9e1efc37b871107123754084835902d208cc0bd932d03c50e2607e86ee82cb027471d815f1cce0b0c0308e7b010a383c0d580f102ca3a2c98b80c10db21f3438f824f26660b9a0e5c67122fd05967338e0f01e206ac1db8e3b05860184042824f03963a1c7408e671c1e03c451e86d90dba1f343df871f0e9e059417341cb810a1a4c23b852b242e22cc14c917d1ca10596236848b0c1618443048e8901b216942b184351cf102760af800702ca072c0e1809d1af60ecc149c0fd00ca4a740f1409d813a057c34c86250c9a19041d9829306d20ab615682db8d2631d41d48c24855b17ec9924293a78206d404286931cea3934759806108da03d406086dd0f7e1c44732808d0eba093c3588eb70465074e296917e839702749be81cb013a057c32686410856305c7248d5f06d20d5416d41cb82be0eca0b2c09d02be4f040da80850c9a190434983b70396033406c81d31c7e39ac7568e1300c203c40b28ea903920dc499286010bf6396c9b482e483a7072c06380d9019a057c1db809d0c9a1904349838903920dc40e98293052e08c415684431c12356c7108dc906c20b6a221c2990c9a19041b88c6d278206d4042844301e24c9421886a50ea6373c02f87268ea74c9403087278bf60b92352ce4d1c6a0184123921685b731b429686930d4a4c920e9c64d0c820dc41db93c11c9e382c636852d0d2603c499284311ba239942f38d5d1c6e0d847488c110cde4dea0e5c15f076e02749e081b5000e072c6bd8e3f1d5a018472d81651d524c0c7358e1301e2021434d8da7034608c40bf80dd14ce157c30085652471072e0af83b7013a072c16d838903a61c9c7108d5b1c121934320869325864aac1b88dc918da4c941b0852d0d4b179c3528c108e4f4f040038727260635ba393c753260606d404280f100c211e406086dd0f7e1d3c00387270ac6135c7488d6525564a346bc4727811a001c34980dd05260a643934753800e4c0c6c541d38a8e4f040da80850d36068c11880dd0abe158c2b284d703a63824710937f1b2a018407380c11d221b746e487bf25561d3c9468e1083a706d404280f10ea6366c0bf883903a51d4e0da808500c2074c0bf8daf08f23a440608d910dba4acc3df83bd0e9e0fc21c4c15f013a0e2498187528857305c75e4389876e1a6c0d18389182e38721c4c6930712305c6af8dab02fe29845248da914cd0e2675e8c2b1b5d0b6e9e080071ae638e4706842b182e39c49818061036a02146d080e501821b743df874f046203742b184d71d22374c955928e8463023434c869324860a4a0e5c15f013a192432082db1b461acc03281cb011203dc06f84870b8d072e0af809d076e1a6c0d186990576) (ReplayFast.packedGroup 6 0x19403e40a9811202a2053c089014d02b604480ac82b3019c0ac415780ce055a26ac66309a9134633184d0899b198c26644d38cc6134a1a5c66506950d3e332834e8d171984345468f8cc21a3a1cbc693072d0e4e349839282e7022c0b94171811605c20bbc08b02ed0fee03583fa8da310a402246cf800e4b5a344c6750d111b2633291a28d6b0f1c8cc46b1809e464a352c0071b1518e60038d828bff001c6bf452d800e35ea247c0071af1110e0038d76886b001c6b543ad800e35a216dc0071acd056e0038d74828f001c6c44099832e0eb204bd0f70132051c0ad90f3012e41cc0da90c100c23c747dd908b01da094401b817f01834b6c0384097a0e63eec1bf8fff0306430478e825101da01840da808500720b1492586c50d8e1b243e687cf0f7e1b6436887230182025c16d82e686ff07040cdc067245d056e8798147013241cc8608f1d010a06d4030815b2116066c7ff810b00ce05540ac81c9221603b41bf81d50ad210d4884437f858a1c2c3d386df190e441a0cdc0ed02fa4b6c925415b83823964860806702aa006c1d681c100ce05540858fff0336045c0ad825101da396421a9109099e492c36583550f4e25e44be873503be0dfc2878982886b13b48818409220d10c63d88718885703b492543ad81f2022405480a722e207920a3c0992182051c1d8835512f10b962fa82b882d30b1407882e0828f019c0e081550036019c8d34099828e43dc87982c526064304839903b1f7602140da836101ce026485282e3211605fc0da816910ee073a171c04d23250266073806103e2091c14e804104661c5438787810f9a1b8436b871f0182026417182db891e441a116c5f508bd05a60da806106c24d320a3c14702d241da0a3d0c102be0b241168eef20ea40840768251028d08b611690f28527070c2bc81e48463070c2b1422d859206d481d8f1d02f3094493a41758f021d1a0b4d0d122263cdc82082c301da09440b2c1b302c30d6470f415f86aa0d5c81941478372387a04ec0071aca0d646b740798a9a2dd203bc7cd0de9011602281650c9a190404e822d06d601dc1d98693008a37649c08e6b1cf606e40038d7b011638fc97d816900f2384c0df924d246605e40c881031b8a1ccc72d8e2f046209ec16b92c880f3011403b8e6b25f60ecc3268641013a08b41b58dd9270239ec44d81b900be0b140ae88ad1cb64c3414c926d0c020584756404580f24e5404e8045037e493403c80071aea1a4c0458179005a19043248e3b028e39449868297267a0b5c13d85be828f01e403b8e67049e02740ae925506b201140df924d0c9a1904116836b115a05d4568842f159d01e604e822d00ee0ecc02281bf249a0574326864106d622b40a388ab0d361a641ab8078828f02740ae864d0c8208b41b588ad00ee0ecc02281bf249a1a6c34c8de100f311942154045813a1934320822d06d601dc1d98079048a01147078e670d9e057492a81ad00be021c45683590586307c218931924d9011603c8245013a01dc0af808702ba1934320822d06d622b41d98c6d086201149a9826d05260b9490180d91c9e382c0dc805f0bfe0b6c97f814685cb06e42ff8103021a0eb40a38e0705ca36da0a3c1b900be0d5c0a343ad837238a46df82e586ae1cca149c22d1155011604e815d0c9a1904116836b115a01dc1d98c6d086201e4122815f010e022c34982931bc24f041728045041210d406c81a9075a4d84221852d2482051a296c1a91c1236dc9ba810524b9051e07880c10dba1efc6de86ed028d110e04e869b0d324bfc23243ad845a37246e980f1075910d6116815d115a0b9421a808b0d3618e43268693246605e4016810d034e0d2c052822a82d30d641278acc80f3027403b815f013a10d40328169018e01e20bac69b0d3211920b4c09d086a0194045869b0d2648cc0bc810d240a069a0afc64d0c8208b41b583b30116001c6ba8d731aca05a41ab86b3159a4cac1278d6e808b0edc11682930c9a19041b88169010e09140ae8721278231b4218843302ea06e402280d9018e110c7068e091c0e0d8490993750e2a1e0437086b90182039c9c6810502bd110e0dc93c1045a0a4c16d92ff088603c406092170db20a643e692a10e0a36c216dc2db0462393c96e9216808b08b414993c102ea022c3498179020604342968e091c0e36dc1b081f1008a08cc00a93350e2914b6349808b02f20434919817b03724f041168293088603c491d4443852638e46df8e2926ce07c4916814682eb08b46e48dd3035e03c490b8299261a37420b4c087048a0574390822d0116001c32686411aea35cc6b28169058a017c0dc83b725821acc986932b05320dc490b843118d905a604381bf246606440bd924d045a001c6b98d6525c235846b182c500be06e401f8169012a1b443e786db190235fa0b4c00705324c346b84147820a051a03bc07702ea09c40b4417580ee01a404e822d01161934320869302ea06fc0bc802d242905d603b935300d20274116864d0c821a641da836b02ea1ebc99482bd02d2007407d807882d305a403b415f808a005203bc09d045a022c32686410d260dc40af81bf02f200b42968e51045a057445681bf249a022c34981790886006c010810100ed14b63499338885710ac6364443800e1a6c34c8d6f1af635941b08981085e11944bd415f813a))))) (q (q (q (ReplayFast.packedGroup 6 0x664350460186520e4a2a8c5510c021aaa6f8c543014a069a6f6c5cf181137ae24d91c69bd30d5c81a4de7893e140425d4de5893e140498d84bb0ed21f926f1c5d30d0d3786323834a9bbf14e435041718a7213320a0c10d02e104ee0a0801b027537662fd86ac9baf1c646ca4dd58c8a47926e9c5971ba31d343cf43ed841246d21f2c3e5003e0fb26e7c6ed1b971afc30b4dc98e661bba6e3c67723c9371638a84509b87152c2b84dc186460e626dfc7670f22165c31784b89b7b0c8c1a64db7814a11a26d8c323069536be2fc86aa8bdb1f4438585ec9b5719fc27e4da98cfe0daa6d3c4a709a136968ba82a29b471bb46d0c7190bdd367625384ce8e2f1c2c38b4d9b8cca1a826ccc4ff0af936562fd85ec9b230e5431f86a09b17077c1da4d898f0a15ba299c54b0a65361663a8d83894235fe3bd8d7b8ed212ea6bcc7030d2d35de10e889c9aeb0f4c2cb4d738262134a6b8c70b0fa135be28784b907a611a26b5c133069935a6090818c9acf1c741514d6585f60eda37fd2c70dfd358e3e88317258e0e3a6b0c3230725357e17d86249abb0c5c1c74d5b83f20a42669c0871901321e099834e99071f143cf4ad185e60eca0afcad102be0d648684c818b1217ba63cc133099d31d6250853498db022407c80de985710fc9dc83c103d9309661581b3184930ae615901f037641e2615c1b9036a06f48124c25836e06d48224c1781de038c0768fc482eb4c240ba83ae982b14f40d34c13809202a2568c15f20812b362fa846694830d5c90f4a3d82320c8c0b8407f81fe01fa46fc1af018122ce08681bf032205c2456c225044e0c941a548ab86b2415a44dc08500c20b240da921c8b6b187c14245af8b5e16d432a478182021cdc0cb805105660abc05487db0e1314fc8fe46d78a821a82363c3cb0792195204bc0ff0f0101de29d845e800b001403b8f1d01de441a03bc00500ee422c079910680ef49f404b8fff069201dc85241cf827a15040d14165894e133204ac77b0a5d01de1a79314800b226c83990c1012e43dc164825506aa229c8528165207606d472b82dd11563ffc0028fbb006e01c436286c700ee492495f8233001e073c04a8167070a45da0e7c17f21161b5c1bf4005859209541aa88a7214a0abc957873702f6422c06081cf000a1c24972823291570b2412a835500721e6e3cd8070914f07c42fe92250465227619091b49137025c78e90c1113a092444d489da1ee025c78e90c111360d5416481f104661c4c37b80ff06f60d043c08ffe91370d2485248778e560d12430c4cb0d4120e60e481548c3b0b4c30e830a8713019c1c447e18a7e1a823eec34b04511f6e09c8141021e46d23ecc0ff23211f5601c80708f9f1b341f547cd8d860e2a3e3c3bf07f51b4e04a81250dca1b4a3dfd22b04711ef637b87128f770efc27383fa8f730efc1f347b580620fa23d8c1fb044d1ebe33086a0846f08dc35b47a7805a04541a5822a8f430efc1f546cd878a0f0c32a42b580a60ad422e80aa885701c491386e0812f43cc21590c1008a025c1a886cd21ee3eec845907302fe093c07382c3036a48f411c46e78e8215ba366d0c1049e011404b90c108563eec07383510dce3c7401b87a124361b3403847a185860d4411c46d7838205ec0c18fff02161b5a373c0fd0dce42943cac04d23211b9e07382c303e20a749298232885743cc98190c1008a025c83990f71e3a06d4215908b0dce3ffc1a8875b207643dc076825105861e84119800503e2030403890a502f61b343ca86bb053205a23d0c3510eb640ec87b80ed04a21c4c90d92490dea1b3438f81cf0bfa05a40bd90a505321e52215c367038239641a8804501323ffc12882c308561e6e36292490471026602880988f2b042c90786d78dae1e4e0ab878d8cfe0da21b7c24500f50d9e1b3864706dd1236041848c8f1701849b1401380c2004a3c0c04b23211dfe0d692568ee70b14173476d88ee4a223b1c5c923651d8602b91b08ebf01946e0475d80d6229a3adc1ad26811d6620f91aa80e30174038459b8cb6166a0b3c08502cd08ce030823282d702140b54095810602521f8c06307e108ee030823a846b018411a423980c208e20a6c05f0299052602f81488297017c0a543458cbe0d1225fc65d097d12f632e84bc8977197425d4437810e10da25cc65d0971167632d859c8b2f196c2cb45998cb6166203ac06700e91d4e3e387b88e9f1f1c3b9474d8f8e1e4a3a5c7d50ebd1b963df86e48e8f1f34711473f8e961cfa397c74b0e5d1c763a5871c8e071d2c38147418f1a1e2a39ac78d0efd1cce3c6876c8e4f1e343b147218f1a1d6a380c78d0e011c663d887a08e2b1ec43b047118f621d62387c7b10f291ae63f086b88e171f843cd43a78f020e9a37bc7a70e691bd63d3870a8d2f1f7434b46ef8fb61a5a376c7d90d2d18d63de86348dd31eec31a46b98f6a18d21d3c741074d005635c80148d6f1adc00a40c181d6017406046e780ba06ac0768251007205f406046e18212017c92746df81ee012492346dd80d24ca236dc54123cd1a3633b868c8db302348e446d780ae46e2057c089015d02ae04480aa869b19941a6424380d2090a21ec08f087911060478440852f023414b428f811a0a3a148c08d05211b56046917a852b023414a43958d260e52267c663099d0556033815480fb) (ReplayFast.packedGroup 6 0x3a260539185015505ae295816a9ce706cc084814c9ccb03e40c980a69caf043c00e8325026d3906332918c9bfb07842c04def83463054086920098db31b46154ddb8dda1c642f44dd38e321df2482c15706e123de4b7892102422712475c7eb101604843fb48e98d261a82471c4a711c319fc32a48dd87b623462c48596919714f42c048c387b217442cb48c18a962304317862d0bd2486435548c18a9637f442748bf8cd21a1a455c50d0b9a21f61ed8dbe896b18bc25a859a90f7165c22788718e4e1e5a435c67f09e5219e2fd85891ba617a2428c327025a0d32427c54b0a5d21162fa80a5057520fe02a80ae90671eac1d982dd0c291fe63a687ac8feb022404682f3033f087415b418986ae426a002c8010ffa00140cf87f51c6a1fb474f8e351c7e20540b1818907cf19d48f24189811602247468093004e006428d8139031215ec74c8808833f00143fe87f911de21f41ce8e3510a20c6c74940058ff20014417417d8cba0c6c74840058ffa38fc044802b00323a7c7518005106621ec41f8dc709fe3aac1f3819f11a2238c46184a107ae12e40be876523ba14bc2248ead06b2436a0cfce3f0ffa3a7c751883310f600ac00c8eab07ce067c1ce886b109e219a0cfc83f1c7e1ff474f8ea3000a20cc43d802b0032371c75583e709fe211442788c10942067a427c49507ae212686d83592099211645f84950ade1e1435e8ddb06b23902421d02b06b2427241fcea31021067e32e8089011647b437781cd0e66067c08e84ba906700147518e9f0ffa38fc419868d10e22112419c0051d4622ac4198849108a0e746e384ff108619748f9808f011200ac00c849b092a213c41f85f107d6118a455ce9f0ffa38fc06680c3004e00640f281391d120622438c0d1019a022c46e855b1d4105f67c383591f610016751800510e205f443dc68d102105f606680c3004e00640f2813902fa152c4244871819a030c013801911ba1a340f281391cad001674f87fd1c7e0234739854311c2001443888e311d6230424c903d06b2430a438c08f119621c443d8867093210bc45590e691970c6c047808d1cca0e742958dee800b023c046808b11ee23a40028905119614ac24c902306b241b2470cea311c23abe2ee868a9ce73a8c3308e731d5e1a82759c4970c253abe470868b1d4e033c06183b30bc20c2a753c61f0765238633b88dd0a962382751cea31d4d3ab67568f8b088e3e1a756c44908964132753cea70ff93aae2a18e989d4f135c74f8e3f01a203342b08ea69d3f3a7c754c6750d153a9e1d48ea5a08a0d6486a4ea3902a152440e4ea182c640941ac906e9d3f033c01485e104853a6e24c91f29d33023c044802b00320fac2304e97892a15ba74ac1e507693a0628c8dc68ff31fe43fe4e7b8a7639ea3fcc7f50ff23a043f6881506360e74749c1631bdd3a461d48e509d1f0f742cb4e8d9f0a0d647c64e819c6a2072451c3dd108f18d4418c73309711fe63fa88a30ffa20c43f68089011615040d2813306ea1fe2418c831101a143c7408733108d212e2a18464908f0224045884b034a0474423484b8a86202440a84a1104a0f7425c48478976128440a48318ffa210c2878e810e82211c0e6866d073a19641dc884b0d7a1f0c1bb86871062172c180884e908f143c2b8854b108d228e3fe88a30fe93a260b18814914719641ce831b1ca237bc0b188a29d0f0c041d94e81873a19643774e7b8be239e2738c70f0e593976044808d05f6397271ac089011639c2446c11d0349216e29c85151b390626044808b031238d242bc857041a085442d485790ae083c4464e79811e02242324e758b12166272bc84702fb023472b817d02fe060c7f5417d9cae02240468f6f02fa3e7a739c08f008939c629e81df034539be2e785989cd7128425d4e698fda1fe4090880c9ccf10bc732d0f720760d848604e638b1210bc2f7476f8e5e1dba0e7c089004e006404581cf033d397e046808b20cd062672f83611fc2406c0c48f849cc300dc0384e5f8112022c8308fe503123e326f7c08d01160e3c6f786c29cbb17cc15d4e5b871e17ac39dc7190e753966376870f0b2d395e044808d01163e3c83181891fcd395638c85ea91470ea44514e53a5721ab2728c39d0f99393e10e82bc9c6b02240458e319c6a38c47f681831f4138d671a90649c9b0d241dc4e4b8e6612ea724c54b0a613916044808b0d3e068c1bf81a49c7f009c06681549c7b1b0425d47e58ea61f9271dc4a11c7335ec3eb4e379b9212e271acfe903123e42718c17d02fe3dca717d227243d38b613582ac9c5701540554aed95fa0f645764205840a081c32a4437a2ca14242a487790f0a15c21dec475077a0fc471684369c0f04247034477810e11dc3a34e299c52159c2b690929c5345442b590909c4b04040e180de9c470b3c15381f9051d38860178e0322ce04e270fce1f1e6209548664e1f84ce093c1328f168fbf1f7c3e04e1d87b6467a63cc53d0a2a129c63c4e178b12166a462c3d707b62312709c449088e3dd2708c6150d7e1f22707d3210a61383620f8415209d382e02b813c9c1304140848f669c0f017c9834e0580b600ca701c58d0cfa1952700c0cb019218226ffc60f05cd37f639a87e90efa1c642fd85e91bf318ac3554df785660c4607d80aa86130c4406483089beb17ec87e4df3876a)) (q (ReplayFast.packedGroup 6 0x1c436586f503a215ac46348df888a02ac00e86d905220b5c1678445015a02ac024805300a2237c6b3862691bf05ec042808720d242ac77d8ff7213e42c40c9825111be42126b3c8fb0bbe421a481c6f108a221942228903019610fa481c865088a209c42cc859015523ee108820d10e5209e43a820790ca021c04188270742081a45bc0851ab9216600f84408e3703240658291006210f20cac4510de2219404380831b4a065441382078e3623ea0cac6f108a2369432f8083230e081c0ca82090d2e359c4814195810e42940418fbb0cbe21946e28445032a02bc0288858832b021c042907301063eec0ca885986823ffa103d1870de21144884865f1b4a371404380830db2081c0648291003a07e42e083030c3e03ec7ec8fb31f52093484345c1810e020c2e08fb31f523f0c1238863210e214e07e90c88b8321942228085010e03dc0578859032a214a103c6f10cbe11446d28dc50db2461c884808701063ca410388b7044a07e42ef822b1fb2013402d8ecb08363f2a103c0850106021c7cb81c70db2187c30d82cf0522008c103935b090e170245bc083010e3ea40428f97038e3ecc0408fc3048e421c2ef828300ca189c24582d701bd218e1db88b710c53ca636c8865088a021404380ad01560074024805300a20a44167885310b341ac8348f292192421a429c17b010e020c0c98ffb1e52432442c8853210e45aa864c5df0505421e42c821510a53ca67948efb04a242aa794c24704963ca27fdd09f21a23fec86490871e1e097446f51878de22194222917d890610fa889c6470b8d442632f88651b4a371422285f68f77121c3dd4dc58be623f46b88cd29b4b0e84413890390ca021c0418875222621ca43ac865010e020c2f9911311f9209e48185f310e911463788451104d22de10a88b6919b0bcc1db4879842a0a8a38dc2150546442438d445190f2219404380830f461c9c24b84509193077c46548c79b8a1bb2432c8650cbe231c2fa85f110e623f447d83a11ae221e60438d9490cb020c6d288cd10ca17c448188790f4b334c10a83a11ace1e92432c8cd0106219410a83a1119245ae151871719a523362f985f51199457619483689cdf08447374da59b4a173432f916b0bea457443a517b8c2e073416e83b8a2d7197c464915d99a616243cf87190e9a1bb48a8c33d0b31369632f8083042a0e846d246f18de24574448915110be222c447865b0b9a334c2c4879f0e1645aa8b8c51b23c9454604380830bea45428b5c74d0b320a6c3e8515d810e020c8ae46f1810e020c378889122bb17c48a8c88f110a222c889ccd30f46442639383d908a51bc644786f12212223c3ce87ab0bf61852884c88b0b92172c7548898a207178475450fd87b2167287bc5c90d151e6e1ec85968de3334c44540b5805a006c11440b38ca2170a01cc35904aa041401c80b5243e02ec059879a816b00e412a86f1234a486c3658239016a01c2879c65306d9237e01c88dea1cf0c8c1ca50d584d64d22119c1f1049208ca861c057027d4306634839f14b942761cf8a5ea1370f7470b509387460e9459850918a72133a80cc9bb07ba27223b1c409206507d60fa87628eb307d47ae87591ec107d680c81f4a0f317642eb8b16a0ef48ac0a5507583e20b241194c1381ee304a837c279054e41b60fc8226a0cf195436690658b1e00ca831c66922d61aaa830c50f23ed1b660ff86d8a09f0b241aa8012a08b03f403e4f578a7a3d5a653d045194e141466550458a0214246575041809e4642755c0ff1d5540f629f84d2a0770ff47ad5035894212e23c5c1f10f151f4e3e985769f67020c0438fb2a06740cc20a841b22ad40ce8a28421229140ae2a08d9ca04b149c292853f094e134a772c3fd1dc93fb62038fec8eb70d843ad46c18d821a1a7f4cfe90849408e32990218c8e13f280fd01f228e108c8a4501f8832106c8ad501b8806103c2069152a0331034204840f22c1229e12588a6a0073d541ff8f4c9eaf17cc350478b848e1e2a766c4c91f89234e06b8065004a1b469dc852d8da214b2462cf5708963b3245ec8c5117a0f6446941f583ea107c210915a83eb4554211915683e707d40f986b89fdb10047a34feb8cca46127f4c7210f953f9e16493c68b8b171432185c09fcb14fc6ce4f63a4b2487a76ac6690d5536de2fa8db69c0f06cc70347ff842a16722bac5751daa1a2c3ff8f629dab15d42ee8fa09da701ac7698409082a400a769c06b00ca3b541fe8ed29fc307348f64fc5804a005c1f54f6380d601947b1915d08423d4a7b1c409080e3d8a7d8c6770d153e8640c849b10553e3624f84b89dd319e475e4eb98cee01ac03384a709f11ffe06b80d30cee158226cc06b00ce01947af8ee909b23d4a2bac57507cd053611d922b029915d62ba84ff01ae034c03480650bc217743f78eb90d1a15847ad825521d51b9e37386ae8aeb13fc06b80d31f161fec401868b0c8e19dc4078561103201a40338ea507521ffc1ca83b502ba07342ba878510261de49a546e78dce1fa27c5c6790d153e1600b80230bea08aa79bc2fb044d3cc63fd87ef06e61fda777c54302713af6034806706420db275cc82b103220844058eb791563622755c27d00f93a8e12782e68f170b0c3c54ea1852e3a7e19483949d3307c416582349d27013c03d4e91835e48ea746c2030485) (q (ReplayFast.packedGroup 6 0x159e2b385a2a0d304846bf4d858cbe0e8c0908a411b0a32fa714c5e30c5134962a583db2015168e1c886930b451dde7218e288ebf41a45de45a3a7720f041e783cd08d21a7431285a30c51159e9dc802f02e606fc0e280c7003e04fc1e083cd1b6e1a4c8db842908b2406c2c085671a491d6e3ad83a31f722984532901f0a651d6e32f8a41198e29946548777197d159e2c086250c521a8433086370ebe169c27e875b0a3a159c7dc4d25803e34923bbc5330eee35a2692c6250c521a8433086370ebe169c27e875b0a3a159c6928d08a0d32f045e28c75203f16246d0cda10ef9406e31286290b021a84330863709fa14743af85a70eb6159c5e145a38b4619526c8c6931b21402634984591b213ffe31f83949ff712143124c238cbe308a7fbc379127d37466e885ee9f8329047e085ec9fdf0f6c8df4fed87f6171a7edc4ff23c93f6652a83170f993f5e6058c050d7a172c7514fd58bf6481a7e8ca41116e355a7e5c5cb1f4d3f1e52088b71a213f0e52088b71a593f062fd8c069ac7197c6b18c7c9f77196432e8be69baf29043768dd71a953ee67dc8a638746298a7dcccc70cbe2902528c39b0746294262ac37518a93ece6a7837518ad3eae28189ce9a4b2a446a48d2502420f6c28190089f530e6c1d18a549f4f1af47d1c7c3117d3e7e51a839f176d0e3e34b86ed0e7e1c641c74f9794822bf657e83791a253e3e6e885989e531d3475a49fd94d60de44fe4f1d95d20de46684ec599aa0de45754eb98746299a75ac3db1c2d257e1bb895e9d471f0c3434e898ece1e7425c8e7f8c5e17ba736cbab073e289a72dc37506f224b2721cbbd074629726f7cd0f1bde3452714cbe117c6386e32d8a409c330e8c5204e158b9a23726ffc49b0c2d37be2e68ddd8936373a6e2ccd106ea30826dbc2fb076536960ff82d5052d35f61ba8c3a9ae3043409f4d67939614244df4cd38b1217bc3cf874d07b6166a641cbb117fa28bc6418bfe91bf0e6c1d18a4a8acf237c2b3856d1c352eb65f08a2b175a2f8c641c65b0b120e7c6d14c238736358a520c5891b45240e1cd83a3149123ee66a88f186ea308a3adcddd1c86385473f8e6d0eb635f2437cd95146915a627f85690ace15b471484b71fe115a6437914d0ad2423a1c7c5ef0c6216241c78bb291cb2ecc1cf8a3091c7143c2808bf091bf38642b58eb490eb2f2c43a85d31575231e5da839f1465230651b839f177122de6b88d9490eb2f2c5e38bc510e722fc2c48c830bdd21be25b90150ad23fba436c50f12e921a629e8dee90cb1a4c74447a782161e9a431c2c51d45058612a816090b30e7472d485381ea37fa0bcc2c302f120fe1cf91fa904f103c7f647a5a036407a3b9c5fb118105ae0db816a8edb198c471475d8372290238dc0f10ee51bc6031876c8dab016c83746058a8636da2e0c1c102ad16d607f875c800f001c8cb44518d2605dc017923101b610f69dc804486070e6c45b42778a2e3ae2103c2d50da9065602d83e881ef441488084031e3d026e2f985f10136032c42c409b8be210fa040c0530455012622886f1040e44240248083010e026c0ca8fd701023f1c30286a91fb50206024809b032a02040418049010e026c7dd85f30db21bc4064829103f23ea407b830310a6218a040c08701063f5c04180871faa09dc7e885f31f761bc40408fa9044a07e42ef829105ae0b3c313408180d6020c04380811fb61aa47e342778106021c7dd85f30db21bc413b8fa903f208ac02684091d9509de1f785f3010e020c07b84091d96019404085df0b8902062f980850106021c7cb8fbb0102186c16b80df037e218a04dc6f108a221942228827013617da05bc3c109a5026e3788451104e012443284450106026c065871b016d026e3788451032a209c0248865088a1a7c041809b087a16d424284811f7a3ee42e08fa304ee102476245c181063ef40428f8f1f820d047b781911f3e16042b5886f042a23c22dac6f110ca111421f443d887e037414880310881026e04d86f10092020c43284451f7a16d400f843d09023ee42048ec5009a012c7d183411edd16d602480831f7a1bc42288827010a3e3c43284450b6a12142408fb908123b1413b8fa306823dbc086813684ef089413d82770c4d16d604180b79f7a10f41e083c71f6e0ff47dc409b8de211444138865088a026c00e801f0522037421e409b8de2114441386d910ca111404d85b501ba0b5c21e83c7016d16d636c8865088a0a44018843d090a120405bc0b70c3e171205bc75f0c4d026e04d86f108a2209c0248865088a020c148822b01ba0b5c167843d0c4e0f1c2ef80b701ef23ec843409b8de2114441386d9009221942228083006207e421e8481013602de7d58fa708123b0204dc6f111f6421c2da827e80931bc42288195040e2194222890310ea17dc024869f01f2160407b80fb0192081c43a8865088a021c04180b7013617048859107211615ac43787a511e1170606482070db20a440fc8da50b810746042808723ba1c2c66985ef11ca18bc29a40b7810e20fc057801d052243fc78e8415220d0126103887510ca11142fb8865088a02ac0288e2b0d3e02140438049074221cc669886d0f461cd429a8c75093a134c4344049888a02ac0298049015a05ec32f80b1000202dc04280870106237c8859073214a3c740c988fb2116) (ReplayFast.packedGroup 6 0xc5463a8a4702ba3a82542c3a3024229044438d3f094212ec39987cb117e17242de4a75890a1822443c4ff0a0a13cc7e1486f95420e8c7e84835938e45cc41a888710de2a5c2e58a7510eb21d445f4a7589fe14142798a8090df45cc1d18a7510de1f4253acfcb09fe14142798d1e910f351454f84a1074604843eb87d10ed2477425d852f09fe153c2798d30906b350c54e8d59094220d425d876510df47745f6483589fe14142798d2e8aa30cd48b9829914ea3f0441a8bdd110e2f945f38be11b2a17ec33485890b961e7c38c879d0e9a1f9c3d585991daa154435686130c2a154c54a4835a2e60a645498a85145a20d451b8a3110de12842c485cb0bf619a43cf87a30e321e743a687350fce1eac2cc8c750a5e154435686130c2a06dc54ac0f504b60b1490b4a85a2e62a1454a8d950f461cd45f6d0c918e92a565fa910b09fe14142798be8950b2fec2508d950f3e1e8c3b4873518ea14bc0c2854f09762a145f84a9397f228d460384a10b1217bc3cf87a30ed21cd463a852f030a153c25d8bef150b13fc2794a75981a30146058bf714662f8c33485cb094229d47eb86870f861d9c3bc910694eb13fc28284f317d90cd6762865f19ee29d432f8d0f1bae0e8c54a8a8f15262a146ca86690b1212843cf83350ea5343e6878d831bc6143c3b98f96a20b1e7c868c769067e12ea7cbd10b150d378e3b98a8c9b07197c1d181211fa2368c3eb850f1af718bc6bd4d0f9a1e378c54c4d0f8cbe0e8c0908fd11482143c6c18d3e99ef197c7cb8d151a12345c6808a7b1a1e0e8c2e587d11f4e477427f8509109e33dc1ba849d10d630ea7cbc9e521a244145448a9f1f2e2a5a882c65f07460484880850f1c763f2e7e58d3ca203422c6a250d19a862a746ac8d7f9ba212842878d7e9d8b4344762896d22024414287910b0ee62fd2885c5890b9617bc3cf91098f8a22fa883cc75030a12ea882c77317f544065fc8c0721ff407c6e850d1981a30146058bf717fe2f8c7cbc6690a1e172c7cb50c982ba0e5234ec30f0d39430e2868d839b063742858c3db024212846e484bca157126c3e9508ba3023742837c2fd016941a618983949f731eac3094d258936184a05ac6930cc21a8429d8429016a34947544ec597ba38765f2877317bd34962e48d250cbe29d432f8e1d1bae0e8c7dc4e1d8cbe38743b988b7074641ac5434e1d9bc634fc54c8dd1094214348344a7787463f1a53acfc7074629d453b4def8b1239ba6f1c65f0b1229042f783a30f46378c5454d258b9234945fe906b17bd34967628d250ee641ac5fa4d25a0d6301a05acea908521a4c33086a10a76116484584570b92178405a8d4915222c4410883a320dd02d66f78209016a430c692892321a238748648d009c3b42c41d18e1c9bdf0afc16e8def0276349485883a3215537be32f8a7b074637ba868cd3d2193126c2a59014a1632a2454b854b09360f6c8a650ab8cbe377284fc4ff23dd422e6028bff18162f8c5fb84a1109e1dec3be874d0d7e3aa42e4908b05ba0afc104908f87b61672845c5c91bfd421e2f09020a10b19d42de506f9a9238746844d259aa634546a18d25153b2a740908d148687197c47b83431481408634586910cee147a7dcd06b151d29d653a877314f93b165ee877317c90bf62148db705fa121427a853b0c4a188417b85c90bba3b1478ecfb91e3a27f632f8a41074627f27dcccc919aa32ac6538cc09f2f1a1c2508f969d8b17246e24de38e6a3746250884e9b8b2f045de8bc31796329e250884f0a1e476c45f475f895e195227ac48501b6032c6db84f50eb3078c2c044f58c4a0bdc34987af1b6e46dc2148dc50ebe13d476241f583ea1d62564c4a11ba231d227ac65f1bc63ee4198839502262b2427f8ca70a1e13d465d4ac982ba2b22762c2f70d261ebc762475f855211a434987af0ebd1dde562837717451d7e1e987771ff20cc41ca815d0ebd3fe65fb8bff181a1284287884f1ba3477c25c4dc582e6364251dc5891ba2165a43ac3db1b7e1f0a2b3c05b07d50bf66db85671b8a0aa417e82f718563fe443a828d051610a47508a3b051a0a2c75088fa90eb4ee4017801f027e0f041e68025236e023c2148569201221d27fcd3b9079e0bdc8db828d05160e547508647048617742e14dc59ff23712804c28b01be070481083949ff34ee400f828d266208a27f8c64707292bae5758fb89c332f0c5e08bcb086e2efa6e2c56720120afa51dc65f1b8a0c546108e1914753e5e8ed884e9b0b0a3414583951d420c4c6c288fb1b8b197c7dc8dc51bc7390c8374dc58cbe37145308a6b14ca1284334858923aa213a6e2c65f074629046e24d859f762f1c5e08a27178a2f0c3af854b148206040c28ff095d7197c5758a4107462984535843714bd2bae65f8cd1086e32d243acbc30eee238c43a8bc48ad31ddc5e28bc30ad221d234ec229057d159e9dc802f078236dc349842902ba0e440b981bf0ace0aa415382f7185641cc333c6670cbe1a745758e431f2d2bae34e802f003e04fc7dc8569159336144fe469d805e007c09f8cab14ce33246668cc115d6152c09082111ff1199e017801f027e0f041e783cd085211a434e86550cce1d7c5f18bf717fe2b246028c0d18ea15a48ed8de2a0e74ee41e783cd0cc219d432a506f99562904654506b8b1217bc3cf874d11b9)))) (q (q (ReplayFast.packedGroup 6 0x421c34e4335a36e10a419a42a9a36e10a44748661066907a66a58d71016a07a421482a908ae168c01793b9090a189431082f70b92177478e85688b470aa422c80b503d2352c1c888c7051a1a4c17e8085011e05cc01980db0b460a9c17b907308ae116421486668b47036c2d142a99a9602d40f488c7236e0a2c34982fd010a020c047842909ea1ebc9dc80df079a0f040e284690552406c3ad88f511ce213446b8907024235fa6b9c0c71ae502d62148db7236e02d419a4e1d8cea171a6f1c67b0b8d375e0479167099a133c1e0812b0065368e337854f257502de0478033026e02da6cac51313c5360e2b891c10d0d35ee75c8bc683d306fc0f48d7382e6032c6b7c02f277134762a68d1c9a97006c00f817301b64ee269fc53f07c635ca69ac6590cb6302244bc6590cbe225a527c0db02a90bf617e8543014a293c69a4d39814a150c69aca8b1a1648040d28e0b027a0afc00e8d0f859e0a5a685c02d005e0a5c06e93b890d3077c4344a8b81b2036c5454cff8ef23622661d1011a9d32161bc8ae4975f1ba45e14a9f8dd2332254ec01f0451293e17e8429190a23064608a4f19fe2a746568baf19512a7667f8a4f118210a46618a9f1b2a10a454e4cc399862ebc65f4cff949e2304146828b236e10a44648d35014a150c67f8d0b0ee62ebc6834d0b9a22342c64087a30e6a213c2999165093a05746878cf899ff340c5d78cfe9a6b232405284291a6a2a7c6408d950dd2352a69acd391b2a1e7c3e28baf1a6a143c2eb88be9a7334fc69c8d438b12143c2f7879f0f8a34562e888be949f23043498543149e34543d78cae9a2b1a4c2a184290f5e232468c8d050ee6343254ecc81199d29fe24f8752949f230434985430f5e10a45278a9f0bde16246ca8d56949f1a4c2a187af085235046a385cd153923065278bb5135623244608d151a0229fc68448c1814a232421488c10dd22792463c025118d23060528d3d1a86232433485cb1a6e143c34387c311821e4431785991cde08245858d6385e60afa697c4ad0065322e25f84b9068212d2642c2fd085229346428c8b19a633dc53d8ca89a1f06940d18ea10cf60dfc27e4cf7991610a454f8c811351334e4d28c8b949a357a642c2fd149a277463e8c839abe32aa63eca4d014a150c21484a118fa30ac21c86050afa0f4c27f84b907d61d9402c91dd034a057463a4c7d814a10a45da86e91abe33225dac5430d261ebc4f94aa18ae212ec0e6811d1be1293e3498429149e25c45508bb518fa2a7c5f08be5175e2f9a63ec5ef0b1236546034bb597ea2fec5fc8baf8b962a725d6c70b0f512a862a187ae953f1284052854308521e7c3d187690e6a31d40ae81a5023a2a0425e4a9d90ce2a061e98604949f10a44b88a4d149e2f8453dc5890bde1e7c3a686050c420f4c2e488d0949f150c34987af0852293c30286210afa0f4c2e484ff1d121f0c45f906b1811293e2a186930f5e02942148a4f14b21ba44b64a59981243fc6014a4f9abe2f02526c48527720f0430248df8c561a1a463c0d7277123062a187c30ece35ba374c4a10a8637443bd87691add1a9e1ed8ff885fb46dc21482fd0d4e1cf41c388df07460e6c52786e90b12294a374c4a107360e8c34a85ef0f3e1e8c39a852f1ba2153c5288a4d22e62ed452c86690ea6434418a84ff10d628e21c3ca7b1f3e231c39e8695271610a45d688e5094216242f787a30e321cd463a8a81144a0e141c386e90bf61dcc3348e8b19062304546c53b0f5d2a0621488c70e7a23942c485ef0f461cd463a879f0ed212840c28aa094f7231c39e938b08522eb447285890bde1e8c39a8c7514f6058c6af8a2694f7357c5d548c7975e0e7c516473d9f52231a353c2fd08522a3450386a70e7a197c52088b71a222a6454e8c8c8e7b197c2148a41116e34fa353c2fd151a4e2c6d291b708522a7c39e8a7b0942295418b865f1fb20ea43e88a4523ba14bc2a786a7150245fc33f85870b8d1cf6214873c976b146457ec67709e51cf639e865f18fa42c46454aa187b612f239ec1631aba1cf439a8c751ac52a7e17e8a8d190a2a2468081211a7a0c5c32f87d723a20d141088b0b15a23302503c65f271636948db8429153e290450385c50bbe177457e4a07953e10a432f8a4113b64e2c6d291b7154217142ef85dd140e0de454d4aa18852197c5208a9d2716357c6384a9f8852277454f8c7d14f6058c6ae873d0e021cd42998d090a7616040e6892303152a7e4ee938b153e357c5334a9f88522a746af8c72953b058c63a91e11ab92a5625e8a938e661e5a546c2fd071f10a45d6865d0fa247745468a41071e2ecc5fa816314612a365da8bf71466058c63a4a8b852e00c49dc4a8597ba38745f14a838942143c6e890d10ef529fe334854b238929f62eb868694f30dac0e2811302e51546250879f0f461da439a910685fb41bc17e828b236e10a453a8550910f172c30a4551866a14ec146828b0d2645cc35086570c7e18dc31d8551106a21bc1a18fc7074629fc53c8d950b12172c3cf874d22a10d0e31b86570686221c45b85111f2e12848828d94910f0e8c09088871b4635ec3eb43438c6e195c7e883a3151a2a6c2508d950bf61e7c75d87690a9e2a0c27984ff09760d0c669486f90de2a147e383a314f92a165428a99151619a42c484a10bde1e7c3d187530e6a) (q (ReplayFast.packedGroup 6 0xc4017801f045604fc41b93b9078204848db8429151a33346b48d718cba08543eb8ff51fe647443b483450c660ffc25d4d69824233be5c090c317112a3641b8a8d087d1d6e090865d085235a45ca8d551a8a1d6c25087d7220233bc3b48d4f097614ec6cc4d6998da3332520cb811afe2e222f6c17b1af619742148bf7180a20d43e891dd1ba22ffc5468c6d1819114e0bd81e9088200bc21f84851abe06146bd801f027e0f0421484530242333464e83dd201a402c35490008aa334f46bf8d4888a719745fb8bd5180a12841ee87d70fa21bb43b491dd0e2a12f463a818308a511661808e28830b06140bd855103d211640c38d71074619742148a41085219741d18e8b0bda35a26fec379155d061e047853b030e23a406e80db0c7e474c1c98173005a0a426b8c3a30cba10a46b885ed8bf217b2333c291072511666fe817b0aa207a40c283a302421974349842908b214ec2be84ff151a199c32e8e3b1a8111661d181210cba10a433384589d6b0f3c27a44598cba46dc2148e8b106e4ee41e787d70fa21da438584f50bf217a4317845909753a865c28dd117193a2e32e8d4d21163502738c215051537f60c284291bfa17e41d1865d0bd937f60c283a31ae318842e48c5d8cba31722a8c43f08820374018802f0aa20a4406d817b1d11154622083cf087e12140c283a3236e10a46af855109ea386c668455188520e8c21f84851abe386c7fd82f706f22ba20c3d3b9003e14ec6158dfd014d06160bd8429030e06140f48e710b123a2c84985511ae13a2e32e84290ccf1f5c04f874d0bf2199a738c18502f607a475a8e71030b05ec047843f0882037406d8485005e007c0b9813f030a357c8e9418582f610fc0658441003e02a41e08429030a2f120c3c18707b6174428885a28aa30e9459387a30aa21cd427f8e8b15cf14ec2be418782f6061c57381e91d423ad61d28b2a9d43061c5738e718cba10a47384ae782f610fc22080dd01b61214018802f1abe0a4474448b787ba195a0c3c17b0cba2f140c381e9116e2b9a745cb271ba22ca20c3c17b085210fc22080cb005e007c1e080a9027e06166408e1b0f462f0439a8c75177606140c383dd1ee93a260b983969ce31f5c3e8876923ba05ec5fa84a11ba22ff429d857d09fe23dc25d48f589ba3dfa2b4c5890cb62c945e683a50ad11d6e1d1875a90d70e8c090886b11e939be3c58f6c8c6b18d43cb4e398602189a71bc3290c0219e436c83689c330f743cf87a30e9a1c9c84d829f08a5376e33c83689b93144c6834d918652361633e836c9ae70d5c2704d718bd217e46b4c5dd0c41352e32e8e369a731974685c6ed0e1e3ad267bcb8f0c011c5e2c48e170b320f4c2e484690c4218a404885f905ba17a438b82a499d30dd44c34cd386021892333c66711b931f633c88d698db1974288838e98bb14447d34c318cfa3aba5c7c6d922b92de687b88dc95d71974573c7d70e9a2a2e2e888dc94f7114c438859a8eb7024c3ad4a778b121c3c38c88d10d3a17a2526c6011af928ee3a690f70b31289e02980ae8ad315a43eb4a07862a072a483c6470d1523f65188a27070e17242e989f911f70c0431448c18cba290243bc1210746197421d842911ea230443b475b8cba0f743ad48f58cba2d9c5c78b9507ba1bbc39984bf097a13fc24e849f15fa2de2473c87701261bbc393837508a60f743008c5c90ef33a4300887690d704841d1865d16ce2e3c1ee86ef06ea1ccc59f84bf097a13fc282849d10d62de2460c093118120de065883691af178c34548d58d0a12ea460c6ef0e4e0f5c22948b7874a2c82457c66111d122461d08b4e911f1d3484d487796ce30c410a831510ed21be33e915c909b085484d4835965a0e9441a4841823a18d241bc0dd090a3fec8fa8620906b19745968c0517aa0f74049875b8dde1c9c229473d8b12230a380ce7106891bfe1bc8ae68d3b17e4333c5c90c41195e2cb9179117d18d639984be8b4736fc7d145698e9a230a27ac5dd2109116627f868888af372425f4391893e38e21c7c5d11f4d0e1e5148a3107ba28ea1a1c6930652380a19ac54d23d90c0e380863483d3020c0f4845905760af417b8393072e0cbc6a5822883d3020c0f442fda3b631d2154c15d072d0a362a592ba8517162495841e98d2602d6350863f0725027e2c48dda8107027c69c8083013e10a44604083813e029417e8085010602d49c58a8b1a1648047c88f9d0d523e6a05ac09f05fa10a452680b519a633dc53d88d4816b239c63e88d6813f027c17e81e908520a2c05a8387071d0a2e17e809f1b6e22044818a0683d30214041873d111e213446b88af1ad21bfc18140b58cbe02d452088b711f902d61d1839b106d027e05a809f0a76364205ac09f236e0a3414582fd08520e446a580b503d229d429d86930f5e0a34145916f0cae18dc31d857d09fe0aa419a886f068629dc420433591322244885888a855320d444741e9813e231c29d828b0b0213d40df8c6c816b0f3408d91a12771027e04f83350cc207a48db82fd055223a204fc1e9236e0bf415484f5016a4ee404f92c485530214041845908ae3e547cc83fd1f2502d60f480b509ea4ee4017801f027e1a4c3d784291b0a0a2c1468ea127720f3446391b7011e10a40e690091c322bac47d41e9816a0a341458d4b1ae607a419a82a908b2) (ReplayFast.packedGroup 6 0x57418991d518e902d602385f1087e11041e78485236e13d405a411f8eb62d4a05ac0470be217cc21480b5060e047c17e83871a9d047e6028ff907ba2f5205ac429008e17cc2f8843f090a110401880dd052202d408f860103a2407c3ad8ea083a3074487f875b175d0cee8bf8315185d07463ad8b2c830b191c091c5bd0b8e177c121411f90e62d5205ac6ff0c0202d441b8589023e048c87f8bd1118238646404123916e17242e9862706022b0a08fcb2921fe2c9a05acbfd18122fd46538a770b9238e2023c04703a246dc34980b5023d011e02381d10cc2061421480b50676061c091433b8cba2a445448a331482287205ac1d10cc202d20e8c185008e074419d89711356020c464843f143a2a5c5378485074208541ee86210b92467a19dc04713e625c419d86e905ee3fda19dc43f090a357c4d543399512232466041d1808e0744214830706720cec17e8d4e86770cec1c3cd4916c62e2219dc66915050ce63538c04860f19745c08bf71a7a351469b83a1042a19a428788350dde1bb418387330e1e0ce464584b50b2245fa183cb8117ee351469b83a10cd2418217ec65d10ee2e541d0910083a3011c0e886e905f60bf20e8c43f090a357c0e842fd8852011c0c28a67014a330454f8bb483a310a46608cc9178e21dc66a4047a3c6011a08fca8d0106047a0c3c6932309048e8db811e816b46dc47480b5023f10fc22084851d6902d62a181e8810723240c340478aa206140238083016a14ec2c081d101ba032c2428ffb0c42172432e82fd030e284c4738a64816b10a421f844101ba036c2428031005e0eec1488621023e02d44648a210eb62a6a05ac69314d614f405a411f8b92048c08f88c91d11047e1c1811f09fe15f429e8e888247048c4648a170eb62a1a091c5c90cba298429e857d09fe3e9c1d08b528107011c2a881850852020c29d85810afa13fc0e880dd019612147fd8621024628dc17ec1df0bbe0c1a091c12312d507469dc8c2b003e03e44328e651ffd048e34986210b9222fc3e186a10ef218fc5f64083808e15440c28429087e11040658485005e007c31080ab0b92020c0918167946e232c0ef8bca824723f429e857d027a13fc0d288bf02ba0bf2041ca2d11922f02023c551030a011c0418429087e11042428ffb07760bdc31085c91abe048c66284a119a2328453588d50a7a3662091c383070e047c27f857d0a7a27f4532411f894219a432e8fa7117e43443e187c10ef61d9c0e8852f18ea12ec2a98123023e0cec0b387b70df6162c2c488b50d6d0e1e43684ff0afa14f453040478aa206140418429087e121431085c9070e14f42be84ff008e30245fd8bd909422352023c5ed09420e0c45f87c30ece1de425d84b90a5e31d408380470aa6059c37c86e5024917b65fa8a2d0b1214f46cc85ec8107020c0f48605014a0f042b382bc8eef12846a54551830a19742148551108a1ddc5848b550b122f14250901f1ba214bc63a8ea102ba0e8474f809f0fa2316c35183150d712f163ad8b8496ab2e4c1d08e8a961319742148873161243fc5aa8bc50742386a5e2ca190a8623a431b8cf7175f0dd459d4b55887e12147fd8621060217244738dfc961310a4584875b16f92c265848b5516c70e846364b55942e150c474863719ee2cb61ba8b389613143c32e843f090a18842e488bf11ce1f0c5b18aa187ba36fa439c65d10e621dc5c383a10fa2477463a815d1d3e3152439c37506f23134584886f848221ba3bbc429106e46dc214877715422cb487f8a2f0c7a150c47486370ba221cc27f850509e62faa596cd4317e52bae2e88872954319a42148bf517fa2a0e6e8854b194e1cd42e487e91b5e18823bbc429087e110406e84851ff600c43108301052217243008a770b1222dc6538776916f2fcc5e7850f116d29de56383771749239e1d08e7091ab0f7453b876b097121162a8865d0852211447388d516ba332c520c3a121152356520887711aa2d5243bc65d10ed290632e8877198d239e5a98cc5197e23561d08aea908b2f045e290ff17851d6e1d088c08dff2f146e285d1179515462a882fb1ff610fc374c1e9010621122a8c75b0aa21ba4665842903d2020c05282bd041233446628dd11e521dea374c6e903d2020c42282f70dfd1ba621481e90106029442286e905ee32122a8c429087e12142a88ccb19a243fc662455191aa32f42508cc7193214442a848d58cba143c43688779506422a436ccbf0b12325c1ee86570b92174c31382f715c91d6e214875b03d221dc5fd8c03094237442a5877b0ef21da43c2886d154121de21481e9014a2ebc5e0475b885210fc242875b106f29645fd475b92da143c5e285890bda12842a88bba8bdb2f3c1ee86570b92174c31382f7158515461ee84b908a71dac38c8c80830b114c0c285ed02f61974214875b02420e8c2a886811c6e21dc0c3883711aa08543eb87d123a247741a2831518ae374462748d5885233ba41bc8371a9121de21f844110ee03740188290906f34f421490c28aa31d6c1d1812102f619748db84290aa2061c21f844110d60374018829111ce21da2a8c65d0aa2330c41ac65d148208543eb91d10e9a1da41a286310c6623542cc45518aa235523adc17b0cba10a45fb8b2d106a0e940c387d117fe47746e845ed82f606146bd84530d2617b43ad88372772))) (q (ReplayFast.packedGroup 6 0x347608e834a9a1b2ef438ac50d0e2934261eb84950a1a466c81a4cff8ef61da481a4c3598820dcc5814c2d986a0dcc57d4aef985a0dcc5774b398e821eca556cb3906e62ab23e9c6bd0f5645ec3e94cef997a01540d24cd187ae352a3d4c7ab0f521e748b486ab0c5617aa18ec5fb0ce21aaa11bc3d7237d049618e82370249332e5108bba99930dd44c0471589420f5c24a8715206a10bc3b38b891b11331e250842f0a1a1c561eb84950972113c38a876a998712842984cbd8342069407c80aa994f12848b64c998c5a352a645c4a11c9115a62b48bca990b46dc2794c83874231d616f8dce8abb0dfc2ae4bdf8a2614445ef4c5b86f224c262ac9e90a1a272a626ca4d12c530de06688c6985f127c6a54bc5978a14346b34bc5985e14445e24c2f99ea142c6864c1d87f617125f6c08b07292f162818d28976b0dd44a34baf9d3e05b45c7c15706cd2e262a58bf696c74d2c2a48cfe96ab170c2de823f0c112cb61918b0982660d2a57ec5fb22c62bae2a6854b17d12b2621788b6955f25b42848968839f030c06681eb039d2a7e0b783949523142c4e74a8d970a4d2c5bd4a89865e0cc40194a87811602240d24a8392f20dcc4984a778cda19ac60e4a6b83d6068a527d1b7087e293c27e4a4d8b1626ba29ac7d123ba4d2c29a8c95085e32da520c1a1034a03e40f54a378fa247748b64a338bf63b52516c375130528862178772943717247544a1783ba0eda4fec54d196123f62538517099923562e185bf119712241fd48c781b2474a45bc7d123ba1bb438c8e7f109d22d62a786aa9147180433f8b8e911b197c3eb86ed23a210c41a282a30122223243bc5e10d2121ce33b85c90d1d21b610a83a1233d21ae28985d71f4d21963498033065e419a422c215233d20de33e8cf68d4f129c353474f8e9e1dea41ac5d70ba2354a418c2c7242d1d6e14886008eb3055427e46ff8742256237dc3a116b11be62f887ae8dd317cc474438f874208541c746e58a963472023d1e3008d1ade10a8211155d1a9e28b8afc8d3b4744333c631068917b60c883b48ad30e845ae440b8cfa163c32a430780a202de07d80a68137153c2a58d28808f102c22083cf079a007c0178031087e121406e88c7236e011c04d8353016e0a4430083070a8217b46eb4307887e0374220848506a600bc06d808f060d026e205844107820f3421f80dd008e198c349808f0136102c22083cf079a007c018843f090a037446391b7008e198c2b485411bae0d0c2f6c1230b3719ec292456988820f3c1e6802f006210fc24280db01ba46dc2b440b78a72232405b459187460e8450d458b86ea25e204dc5390b02026c26981910d4217cc8e9456982e60d0c7f881228aa7174428985990aa345e434344f5842a2ab222cc6330105026e06d85390135102e02383bb8cc617c429f88e88733107420b840b22890e3e3eb8083a3a21d341a280830b350e1e1ec8e1686730f6453d41e98cf619520c2c659071d026e065875881070f4c08e84d2808f06142f8804701362f8c0418661030e07a46558e3708b230ec1b98afe8107011c04d81850be22f8c32f8d010852345c1c38b6f07420ce40418d090dde1cd4299815d1d3e35f21c3c047013636dc6554185808e026c22083cf087e12148db818509ea345a0c2c09b008e06145f18441006210fc06e829114990616023809b087e12142f98c828137478c19c80470852026c2f881850cbe36dc1c38d1316e60e84473869d013d0e1e2f88db7008e46dc1cc8485277200c401783cf070e036416b8393072e18fc0c38172870f17c41488601070e0a44300862906021b7433386470b850e1e2e48386873317c46db80470c4a188417885c907320e1e1ba838687330ca43008e9f05221b6401680312772036c0b981870c6e0da20c2c09b0be20ce4023842917ce2f840c2808317be144c57541858be20bec374409b8672011c8db8429087e110406e8485006200bc00f83cf07820d4c148860101360614689835316e6197c47385c90c4e17141808242830b121406e860101b60eec4648173030a0e621ddc42901ba1214300809b01960d4c055822b06ea30e46148c35186e2cd410a854b217642d42268fac870f197c61c88e71669026e1a98bdd1f762f9c5f086690b1215a451588c9173a2f7c091867b01362f6a1a9c5f31abd0ce602389a085fb470c45f409b8946142404d41d1862a228a0b3c49f027f0f6c08fc8dd016b20c43cb409b8a9245943bd874f0ea60d4c2704047a36e011c2f8843f088212141e784f5008e17c434f80b50be61104018801f04560f04017809b236e10a408f897113d6059c09f892303a20e846b841d190d628720b3c57d09fe27ac32e817b067204f40d2815d159231d41ee873516ce0e84377411f82ce011c34f85f3013617c405a843f0afa13fc06e844100620a4400f83cd005e036c8db842905fa0744744813d034a05743ad811f15920f745a642fd82ce011c34f85f3013617c405a843f01ba11040188291003e00bc06d865d011e10a44ab83a10dde1cd417e88c9060f05cc8e942fd9d1204f40d2815d18ea32fa0b3c429236e011c2f985f1087e110406e803105221a7c05a857d01360f3401780db02ce0746464860102e605541cc864709fa148a0b3c96f0b12007c017865d1d122f040bd84a102ce04f433481a50726) (q (ReplayFast.packedGroup 6 0x2e042ba80491816371c34684ff1d6e2f8a024d1030a6a1a4c2a186f9170219840c380491c6e05ec1c180151712084c2fd8ba116fe2ada109c6930a861be433b866111262b2c10587a917c9082e2508f98802b162434a8b2710ba0e9c58e8b2f154619c43b9831d13fa10cc3f1820b04260054252831f0f6d2e8633b85fb063a1f9c35f90f705352e265d08689158619c410789fc9703152c5c486890bf61a347cb8bdc96ff083c2e78e750ff20a6a03cc0790bda25bc555c3a112ad1bfe5fa83a116fd01e6040855900f217b46d086ff17020e8455580471a4a084474389289a4b152c74382251abe42e25c0ce3717023494743892b041e25125c0c54b1702011c7438225217210bc4b24da18bda368437fc6ff12e1368603c85ed1b411f963f2831c9b431a4c2a186f9155738dc555833d1a4b34942fd8b2f041e440c5654d2595fa152c686c6ab17071f8c59bc79d1f752aae2a58e3717020e844ad910317062aac59b8c418ce227f25c1c66f13fa24a25c0c54b1c6e440c57e892b12e627f62fd85cf0d5622ee95b8e7480f317b445d807923c61a22463c5430df122ee5fb83a1170101e603c85fb11721f9c35f8d2491730c74620468997f20e845c1407980f20e8457545ed810214d619190e70bda0d2a040c9a9010227f44638ed50a6a196c34488b9159226aa45ccc9d1e523ae46494689810227f44638ed50a6a3b143448bc91d763432344cb4d07422eea1c3c215070d15ce87b88e683a71f448ee866f26963e3c0e945358a9614d42b98b5116b62d6421791650ef21a243c284ff1d2d15ce2a5865b02f6368456486bd0d2e1f445e388bb196e22e43c287e30e3a477410a866f26361aac8b282cd08f20a8415180e708923a442b94da187422f1c5df8589085e36848b245358cb632745a68c951776162433784a3074214d48bf8f8f82ba41a276ac081118e3b52794c6770cb6150428b88fd0d1e0f4c2e48fac9dab196c5e08c9719822d4c1d086ed0e1e3b526fcc42f1181332e08e82090699231e4d589a5010216244cf842f19960c8c5f689a10a8204cc463815d1ae336842994ccb8a1a114a4fec08113fa332a6b3c5c90d210aa6154934a999735c46b38ccb135535c66608bc10b9a3ca2665c8730742332a4fec08113f9357e217894c93fb27f436d8d5f1fad359e5a68a2116b1357e4d5854b1fb127f64fe89a513560c8c3b9842f192a43247e84081810226a268ec54b0cba1af46af87e31bf1020634985430df202044d648738cb61f443858b9e8f53129c28b88fd1b3a04ac09883e110c90206040894a8c2b35c41ca40819356150c04086150f52152c68e88729abf1f4438585ea90e7150c7ec8bc719560e8410a88fd07a617348cf47a9998217ec3d48f9719491ea647e83d30b9a34943fc88d08c2b020436d8f951356020436d8fd70a963fc432d86150fa247746b3461581021b6c7eb854b0bf61ea46af88730537162430a829b1f1e3eea439c8730101357e04086db1fae152c7f884a1064613fc1ca815d1abd3fc66558fd98bf61ea4692c5cd1a493f5e6608ca51a3b17ec7cb40818d26150c37c8d1d199e3474040815d0dca32d47e88cbe98833f5c71b8c409faf19bc35585fb1c6e313a7e5c3a11f953476040815d0d26150c37c8d1d00f22d445ad8fd116a53476040815d0d26150c37c89ad13fa196c68e86bd0fa21f8c8ee8fd91fa214c465b862d1fad3f666588cc10cde3f5e2fd86aa9a3b1a4c2a186f9135a27f41d089a51a3a3f445df4d1d864627f44d28fd11a3a0d2c0998ca29fa319bc9a587350fd21aac2fd89aa9f9746049a54fc78cde19c46224fc18cb63eb25cfc5fb1f7501e62a5807895fb19bc3388b9e911b08544464081872a0c8c1948543039e0cbc57e839723a61b6416780c901b207ac0d180811f813f0e2a5854d139927f62a589fc95fb0e5419181cf0ab21a4c2a186f9072e474c16b8bc71792126c57e4fc1a60609fc54148c7918e29027ddc5890bd53eb68ce88d09f53083c4954f9d87b640d27cacb591f2a2d3a7cdc7f90c2d1dde1ed87769f3317547384eb789363ada7cacb531f2a2d5a7cbc49b0b9a22ac7dc4f958a1a3e4e1ed85cd0942047a7c8c6ed1cab162472a4f298cbe2d4c4738cbe8e9f1d3c2704d1d894234726afcd5f0a613476298877b0ed2347428089a29a3b128468e4f1d897a2a4c4684bd597ee2f546848be299ff2f845e98d0917e92d7e32d8b5f074208545e7ca3b0fad0a7e1ed850d0cb62c9c5e784950ade1e143c8874b0d7a426c14f8454998733fc6614ed587b2385c10a8b529d8b0e844a54ebb8a2e1a22447c88f0fad3ae675c8bc70a1a0f6c37d87769d73331c4cf4eb58f2e1c842134e8b84121b22744c5d51551114e21783dd08a640d273fc6cd07d139c6286813e9ccb196c4734e4987ba1dda572cb53041e2b92145c65b051538e61ee90351c532a4c2ce4e1b87ba426c3cb87330972127c6584e1987ba047a6fec11d09fe12ea6ebc4f709f2121c2af4dc5892e113a6dfc1a10346014409e4daf85b23a326c4c37712f12ce659c856e9aff331c4a64d5f9abe1dea6bec4ad0ca935c60ae8c8a9ad31284191850f1abe1dec6b3cc8b02ba439a6afc7691a39354e21483d308bd347668e84ba950b2f345ee8be3085e2a126a4c11d23e1350e2a78d37a3ba14c2694c507137d) (ReplayFast.packedGroup 6 0x2e7c2178b97030e2da21afc015170a12841ca815d19161dec1ae883716810d7618a86710ea5049618c86fd024a0ca431f8313002a0d7c1ae89f286bf005432d8c0d175216243388bfb0942152c3a9877b0f3e14bc5cf842f181e061c5ec412586321bf400a865b024a30346a283a10fa2477430a4125906e04941aec2150cb60e8468541258b12005432d817b17522fec33884a10a960e540ae8c8b024a179c3bd87350ea61fa41c9835d06be0c7435586d9181e17e452c842f17b2061c31d8dcd1c8e13c46f146ff85ba0a8237ec1d30dfa14d61918a9f0a691bf600a89f3002a0c6419186650d4e152c3648209072a0574645877b0e6a1d343f4909b13160c744de818713e91a9e00a89e08d2b0f7431a909a8c0717ec2e7829a8bdb12b470145e78a96322c99091e88a6b180436c8cf70cfe2eba280c5fb063a48642f544f5802a27ba1efc5cb05350f5674582a28537196c14d8f90872f1c2c7dd429b85362cdc3d5414588be10a438b412b8cb604ac2c48b951f963512095c12b07422a3419d8b4082571f5c37784330e6a4d2c62941258cb62fc45fd8899112a30345d488e3093e15249a585890ce6330c095877b07aa0f7c0a287690ea604946f3433b88661dea18cc01513950aa632d888e85471a1c8bc8e7484171e443b38e75199612ea0e9c01513d1061e2f8818682571d3c29840b59526385a023cc9719622b941ee849f016a426a00ac047002a278a023c047002a2792023c015008e074c4aa812b12da085433b85890cb62f3a095c3a112d9025628b868e808f162432d80151c6e011c0e9812b012a082c5bb8c4317d6337c10a8671062a10bc3eb917f1182127467a85410105082e2c4865b0cde128c2a7918306762f4204ac09516ee0e845f540959c6e162432d854f12da128c1d08b65167610bc21980948257162432d8bf316fa346c625820b042a19bc18a82a30a820aa48bf4047802a38dc2a186930df2074c0958397070605ec2c4865b0fa245a40238c4317d6349c33883150bf60c748bf8529013d011e3e891dd22d219bc251854f1b4645fc02386ab0a620c6418a86030df90e5e2c48bf316fa346c62582150cde0a8e18a865b0fae45fc15182a9893e33f2095c5890cb6082c0958beb1802153c2fd8b83008d04ae1d08b77167604ac5c5420b97e60e845be41d38a6a074a095c66f0946153c09541d3802a269a040c6b90f1e39d2024c4330fad011e5d1831d180100560e989eb03a602040238535002a38dc349868d0092197c35e87e30d26276c2a58ac9041634744db85fb0a861be44f6420b9872336418e85430df23442024cbf50a9601220e9c047002a020471b81d30416196c3e891dd13ba0aa434689c68553322c414815d0a020e5a105c5890cb619dc3498f290fa21f5c8ee820b10e62b2427a84a1191605741548989118e25ea27ac58916be150c37c89c88417082c10a89528417162451d41d3810214d44b8865b0102011c29a80150d263ca4376870f03a621cc5648fb10b923eb41ed820a855319c4834917e84172f944638bcc83a719dc5bc8bdc808f005404080470bda25bc32f81d31a7a0aa469541d39c6e005402385ed12de197c7e386e513b61a4c45b86bd15921f8c35585fb0bce074c67088c71a59011e00a80810416156402342a3862a196c219829f893a020a023c29f0a82011c4ee89d30cb61f448ee934b22ca05740e98631111a2562023c65b0d2616240238873159222dc0e989d5118e26ca023c9cd0cb61bb4218870f0d7a1f8c1998e370d26153445c89df118e011c7438aef044a129470b90b908960a8c4a944a5842213d214fc29f0cb638dc35e87710fc612944e982a98fa247749a582a902ba0234280d31123a5129668f8c4f1a0219bc2a6931b0a02127c6b9429f8cb638dc34985890fae0a7c46384a5159222dc0e98b610cea085451d44a58cb61bb438784a516ea33cc4268cdc894b3a1c5778c2d07ba1404617429f8cb61af43f187d70b1238dc14f8873116e074c67c8c470942281a14fc5890cb638dc14f910318690a7e2a688b91a060a7c6284433862a19cc3a9429f862a19cc53f420b802a17b457591e31c6e2bf432d86bd0fa21f8c8ee86ab12e2196c2c485fb17f22fbc25181d3109d01e60ae81a0802b020471b869300f214d400a86ff0a962aac024cc05174a012460388c7053e33fa024c6710cee17ec34585c91bd5005604080790a6a19dc71b80150092082c14f88d707420894219854b094a2dbc6848b66894b0e846bf858907ca2d7c5548e8904220f642ee90b6841738dc33085f711d2150488183a10866152c105443387422ab2024d103009104ae18a87e480931a4c2a186f9002a0e8403c8e37009215d4095820b84162acc1b98b3e84170e84219820a8257150c33081870cee129c28b88fd1a7e36741f0812b10ca03347228dd688670e844ad83a78a1a3ada105caa916e22cd41088c4080930e842a58952802b020403c85350cee38dc024831f002a0a7c46b8bd50416259a14fc6770a82129c28b88fd099e01641f4812b077e1a9c41c84f884170a7c25087151ce2175455e4015810201e429a80491c6e19840bd83830bee23a42a08a85220625c418f820b10be0052105c31f17120e9c1058aca874f28845d08b9a863f152c4b542138e421e5a024c08100f214d434985430df2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23242a3831d0fc61e4470a44b989722dca27accd5139613d42f886931fd633142b48776816b02d481a44f5939633147c98cd689731bf468c44a596a63e4c5ad43ed87b62f1c37d8d4a81433a0400a4049809202840918caf198a32842298cd4870f0e843bb41d183a22bfc5f18373187507460e88af917b60dcc61941d18a9e128c0e885310ef61d341c38e17164a083c55f433b8ce602020e8c4a30a9e14c43bd8387028b0f645e6411f828a047c5858c4f06e62fda08fc11f186a2fa208fc3db093e12e408f876b0e1e385c25285d5158505166168bdc81430284091cd8b00290286050839502ba33043f289c6814302840238145072a0574251854f0dca38dc251833b1779011e0238cf316ea33745f482151c35011e2c480150a7a1a4c3d785f7194a048c63e80468247127c337865b192e307c0e88bc081430e540ae80a1024605164df84531929048e2a784a30dca2682050c9c1192e0fb470d4049802a14f4024814503be13d42f8858102da158c06e84830916121c22f84650be2061c31b91cb01420fac018875b024505b60b68c3689eb27cc3be84f50e0234cc3b48cfa906f34dc3e847018cde1c043f4c5fb13e91df66828d231a8e1a2624f8768828b27cc00a86890d2617c47f58569198a13d429e877d17e233ec5bd821502891df62b48cc50cb6074a0a2c5f10cb6352c37683d30e1e0512344ccc519ae17ec65d866f0e0110ce1ca839302da1b645c74049802a2a7c02486890efa057421989c70df312841ed84b90eca47742988547119110ce00a80490a7a1a4c37c84328efb00540ef853d21ce36fa040c5890cb6085418a8080886719d43be839502ba10cc4e4468980921a24655839502ba1f9625083db09721d946a18cb68d1319d402486890efb12841ed90f7023d1da61ed85cd023d1a2634980150a7a1be43448cac8e03153c6864689872a0574219c5fb0d1210cc5b546898cde153c2518e0f0d55012634980150a7a1be433a8e370092277214dc0cb0ac501264a985890cb61c0414d8c511a42127c3b4868900922fe23b4c34b0d1604742e483db1e390a6e2fd90f705351c06681860322062bea37ec5fb0867173414d43878b12196c3a68433166a0e1c614433b8cb6324c6558c1b194645b42c4833a8dcb14c43bd87691f3913d625084a319f511662a084ce824b374c8b64015802a278c00a8459024a0ca4191863a88b31164451877508b3116409280150c75116658484f51146049400a84590c7726141ba896e89eb2a7c31d8015024a1164372865913b625bc1ba8b3d188a0e8437e4459802a04944ed8d69138904ae04881a6824b13d400ac01502560c8c1948459024a3ecc5ff4125824a1164095832312d90496092845902560ca4516445982561164380877d065233a23bec459002a27ca380c12b08b20c8c4b846a7842a0e843808e1688b3116409285130efa04940958323063e1a9a3d4d1c5165d1e7e8be8a4e8efb04ac1948015149a0c8c4b1445982560494194845917690e3e2fd849b0b9a471a1afc65b071d049600a895d002a196c095831306461624092865312ea15041c741d38a9e1bf2095c77d1146074c0958a2d06bd1df60e9835f025628b43bac6010db22a7c5d741d38256074a3b9c67b0caa1dc62c690648e2f2a7c1c983950db205b448246fd89461bbc39a86fc847b163c11e85c286bf04ac4f2835f025625b21afc35f02561c5c29a895506960e540c8874f12764d941ef89e68e9f0ddc4c147178256269a38ac3e109a50d7e095801506be300a37fc05b07d218ce018822689c31dd4270435f96120492095c12b0a260d7a297c6330a61140608e852e86bf0d7c280812b002a1bfc3a787170e2a1d3e4ac854b0cb60e841ba8fa723da0de42e581cd106e2b549b28c628e2b196c37d86ef196e1cd4864934a8dff0d7c280812b002a1c5438b86ff11462ed237fc54b0cb60e847f086fe8e2f228c52646ff8cb608541d086970e3a1bfc1d84715953e116431d8bb488b31624334845886bf04ac289835e87bf17ec1ef47078f861de437ed0c90a610d7e1af85010256152c353cd150f961d0499b85708c77180436c8bae86bf0d7c4b145e7858a1c1a2a9c5d10a6722fc3e1879115151406095835f12d620dc6644459842a154a095c35f002a0494353812b1146129c2a0865b0a9614cc1ca815d0a0208541d087d70dde1cd422c85308a032e545a085890a9614045cb83bb16d210bc6b84533872a057460685891752152c28085e7181e1e8c1dd873517b210bc299429f949a25d2095c8370d4e04942a0801506be196c1ca815d0c7604ac6988c4916f6162418a8671042a0e843eb829f22fd18ee2a58bf126961df438c85e7981a2ea42c485ef0a0210bc2f38c0e8257128c09545e787762f6222cc62f08b114be1e984d486bf2c24092835f0a5e35a42f389dc8c2b086411080328bcf143c6b4866907aa172c2f38395069606449b289de8bcf174c49c452f9ad2330428786690ba20f521afc9c7134204941af8535138225f42a58377126a46d41048395069639d40c8878f26ca45a418e89c886bf172c2e98935072a0d2c0c8936513910c661ca81910695049600a89ef002a04945c686fd180608541d08d4f1a720c62092c6fd002a0c6432d812516622e542c4835f0c7e0ca45a08b8509420d743bd879f1d42) (ReplayFast.packedGroup 6 0x1c5e63483a918351bf670f826904ce095c78346fb950624aa372c6790c6d1a9e29e87ae8caf043c08886548c6f0cb41b445698a862b322a9c10d0345114e24a84528a07152c684445387ae14348a543319342140c4d1416d82da14144d141d38a7a13fc8ec41938bf6471a050c0150a7a011c27f91d9008e13fc00a853d01420ca40e985f10b0a064c2be41d3808e028445181d30662142c65b4331808e13fc05081d323de27ca0e9c04701420cc445181d308a618dc2858b5083a7011c27f80a111460ca432d85530ad247bc0e946378ba218dc10a8e750f1e1c2c5cf850b197118de2858bbe8ad3028437e89f5213e011a2a9c3310142114e1948b088663011c198833b08a50cc60238453066213d2229c04708a602820e9c569198a074c5bd41d983b2271a229c4ff23de228c279418788a64042050c04709fe005429e80a10be2061c2c2857d0c7e064e1ca819308ca114e6158439232902860508453165a14a227ac511129d114e4a580a1008e0cc419dc511138d0cc628886fd13910cbe2858511137d0a7e013845282db142c65140a181420a7c02384ff002a05b47ed853d0c8a191c26786a70b0905b60b680a1008e256400a8e810b12196c27a8b2516d62cd45b688910946281a0b6c0150a7a011c27f833b1d0205b42a9801482db194c19783311a7e13341f091a10afa05b42b145538dca1a9c2a9433b802a3a0405080470676076419d84ff0cb617bc6b388e68bdf140c4b4433b867632aa0ecc50313a5028602381d901422d7402381d9014227cc02381d901421bf44fa458b8cf616fa0ecc4ff03b113ce27989ca89eb140c4a844f38a06275a18cc3230631076600a853d0b0a0c8c00a853d03b21a9c1a6843301ba158c2be44339ab63582023c123008d0e1e8268ee108124122154c98b06e6250a098c4f9107213ca023c047065210ca023c3870262011c4d582a912950e1e2e88130808f13d40988387008e10cc4b88589002a174429e858b094e13341e986568b1700542e8853d117e1f0c3c888d107a6133432287168a53162c4b144f5802a011c28a8775086704c43408387189904c61c384330262191c19484f48263011c33180150c6e061c219853d0d2614a442d84a7026213342f7867f1cfd17be1c38693008e198c31b8015030e14a442d81310a7a10cc25384cd053e19dc73f4529808e198c00a8637030e10cc1c3865b0df617bc2b4829f0d4e42441ca815d0a511bee37280148df314f435046378c6e27cc31b89f50dfa2572372c53d0b091a9e0c883948c6f10cc25c85ef802a011c29e8433072a16140c885539baa4242294c3290aa612744f08a37137910ce2948329153e011c00a8515086515ce21485ee8aa735140e98d308a53011c00a851b070e0a7a27ad1e5053d12e632391e4894b16242f443ed850e1e541404387965a011a154c21503a319a41514049893e2c0a023c123008e012415489c7070e07445e38b59193a33041d08e4883a3012402382a9138e0e1c0c3863719ee07421c3c665030e32741ee8cc1206a1ccc3e58d148553011c2a989a083a323c45e3412b8cd647da024c047025601220e5c615236904ae4d685cb10e9012602489c6823f17ec70888be80932d3c1ef89c8808f005402483130c7e0c8c1948047023e061c0e581df025607441548c6506e64d9458c42a983be196c2c482a909420f6c05a8847042a19c45a042a998a60dcc9b28b0c83a3196c5ec8c0d17522fec1ee8589094219c4423412b802a077c29e8b731a2e336c5f382150b12341421783d90d4e29ec08e812a839718fc0c383290646196c2b48caf039633542c482a9094207445038b4085532e141548ce2839715a40e541d1842a02d41ee8ca0823f0124023811e83972f646068df917f5047e19483230626047c0e581d107da2e541c38d4487db00540e886fb09420f6c3b480b5042a2e5a0e8cc0d181e3e4c5fd41cb8cb62dcc68b8be7187e346468283a10b12072c2fd865b0d7a027c3f185290639047e1918569195e1ddc6624047802a3a041f680150a7a1a4c3d785f706520c8c198804703be4d946df815d023e1be40e8404787da005429e86930f5e17dc02383290c8e1a2c2f18a82808f0fb400a853d0d261ebc2fb832906460cc4189865b008e077c9b28dbf02ba047c0e88971094223242c4854715fa475a023c323178e0fb419183290626196c2c484a5008e128457e83db108d129632383230971114e00c813d150d0fb600a8e81002a362c22983231956330425083ec88a700546c5863f030e0c8c22989a509ea1294323865b0ae513d625087691791114e31f818706520c8c22944b9969e196c2b98bbc88a72d3c19dcca512ce328c6568c1b0946173419d4049809202844f984f5009212e405086e508a62da41ed80b5041208548da8bd88dcb012425c80a1002a13d4476875b03be2fb429e869311921b942aa816d1b36473c2fb42a9842a0aa23adccc508a6328229ac5f70d4113d602480a1139512e602480a10a6a12e468b8b951a8a0e1c60644b98a6a13d425c86e5802a077c54f853d1192151c6df815d13c2128437244b991b200540ef8bed119215540b691cf097114d627a85351a2e1d6c6a2453589ea19940c384b9002a14d433281870df61d6e25080151192151c1ca815d0dc91bee6a386fb18a51c063c88fb88df7)) (q (ReplayFast.packedGroup 6 0x3d24204914a99170ff42018f5898ab31545f4c51117d132168da91f118fb015c09c4c21933a262c3e6c39d06361f32601c5f305ee300a5d5cc53073a2eaa275cc21075231c2271c4eb09c61952631c1530cfe13da62dc94f121e04844a24c5387420e6c5a14c519c26401a225cc512026112c7bd4c51889a111c7bc4c4f925624d4090890c989b313485182691de5313612f82611e2d2cf659e8ea4989703fc8204c4988120ff47a64c4788264552622c4a703d1310e1808288988304cc2a08a86987f127c28284ba987302240468e4e9437286c2e88824907f35e441f4c3782ae0daa04fc65b013d30d62fa91848feb1d143fa80049867191c32885bc985f09041434c2d8b92103c8194c2981a2033428d85170ab502ce32380b28ea3378434545959ed616547ba46f1894e145427c41498366042426e86f10ea246940a44745811a022c6e0416b8de21d140b54a1b943620ba60fc24105ee177c1404c1d8be61eba60ac5d10cd630362a888d098171744545486788d211941e9842910cd301607d80a89807087415c4bff8b9a1aba5fdc56b036207525eac5fb17a92fde72e8004970f174449e4b0f958a2ff41078b288d6f1adc5c3820d161d2fd622a88710b392fce36f834905752fc6288896697db0de449d4beb86f224f25f4c51313852f9e911859697c7344c2868d4c97bb14446e44bdb93de17344fa4bd992ea08544f7458b8bca162a5eac67107520e7c72948bb917637625e7c1bf1b751b5e33186d68403090c10091b4979b083c73a4bc989ce1ad25e3c3cd27710a861ce82a08f6b00743da4bbd945a25b254fca9f00652ed612f8265175f3e6c2ce45a387ae17442d14ba98d3e068a170cb7104ba0b825d2c69f05752e8621e8b9b87820112545ca8b0a2215425cac85b0a7214545c6c05909992e261d4831b07152e162a084d284730b2411c423d8cf608f4409803297070b5c14b4b819702099c130825721312e065c0824904b643325c0d0af049e428a5bfc24105012df62f1869096f7197435e468f8a361a3a58dcb7b162e173458d4b7b8bb217546ab4b7981be00a41214b7180762dc25bbc6631bbd2dd601583e8851f081414742e1a6aa0b825b8c25d00e12dbe22882da96db27bc4fa89f30cb617347d64b6b812625725b3c01b16cd2da61ba897296cf00bc1f44b65835a38cc90f4b6186aa409a5aec35916c12d4e575896c968307fc16a82429163042c4588154948303fc168830e834329040e081a0920b044c4824a7d844a0ab451bc32100ae0d2a2b7c47f08e615ba483c5f30571226e08581588457016c1154897920e46d2409c58d07ee170a3fcc5cb0fc3196c8fb862b25611ef609991f08f07194c32384f68dd7199451b46e38bf61c0473a46af892e0f6430987f90b2d0df61aa8b0b0f7a0df22f3c647236915862e583db0a2216748bc8a7c89c309041b344d988e206f42f344759fd21a1a21bd195190907ce32d8f90832307dc12141278dd61b8c093417b8be21f82060c17b01821a04292417b83222062060c0d701a6158440c80c102f606465ae882c82f7203c033806b00d214245a084d921de417c01c8fe28183203c5a9857501ae034c2b0882d0042005c0bd87f70aea225c0108017026e19bc40c850900d243bc033905f00d6456426d84e109b206440d6837924c2000c06041918cde2064284806921de019c82f806b22b2136c27084d9212a06440cb90831fbe038c40985090cde10dc2b884750f0645a40f986af06f2226a0bdc17b026d2cfe2a6881889c32cfc8fc835909c12d861ab90ce96bf20645aecb410ae92d6e201914e96a720645a0c54d101d2cfe0348067167b0d5c1aa9036967719fc75e46b986261ae259bce3d0d0d188e2f982fb0c452cd616e83b2965f47c41144853858e214a0bcc35902f1146633b85188ad302942b44b1d8cbe34d2231c0311c411186231869f08c12c2e1aa907496130bdc10e82889607196c35e4aff85f20bac06f4afd80b246f409c45198a321a3a577c21d23692b960b1853095ab0c9c1a54acd843a1b223efc7df117d2b2615f82bd05d60a5a55bc96706f224d2559c54b23d12ab606c80db0c112766045808913b12aae044808f08cd22663d28f4911323d8254fc84b111d2a4e33e824111a92a460ef9364951b144c40e4a858ca2190c1b545b78b6e1952541c1df182929fe33e85c28c0f181c14b4a7b837e4802535c1a70346043470547e580b204f204dc09b0fca34ea52cc4ad07a1293e045920101a600ca526c67f1af9092e85e8f61049643c2460c8c1135d28ee2a691f293bf069c0d1812913bd28de1908e02940f144c562475f8cf61d7a4efc08b0065276606180cd14d5239e04788e6853b43d4853829d1f7d273e2c58c1c92b71a849a181a2920b07140ab48fd81b24d3a478c1f9052923b60e2811302a9239e1e0803291c704140a448e185f60afa46cc4d31193194c1a5429b818e0a6a460cc5b12c522e626e8e06916f0c8447047938f260d9a451cf2b2236100c88e489988023d4244ac67d10961952449c3bf10bd22462898a90911f19fc3af488d825200ca42fc325064e00ca425c32b10952176277884f89ca1952426c4f518a9212e1968032908f31dc1d48c268fcb1534691477d814a212a3bdc50b12d11dde4b5854f12d11dd67e189d90a9e273a3adc50d1a51) (q (ReplayFast.packedGroup 6 0x8e2037c24d04a63dac1a48f70801b06a40068f6d1ef603ac0a58ebf07123da40378f7f0392071c7b28f731ece38241648361010a498c2488b6480df052c75f8f7b01d600347b681a9018e11c43ca91911ed6013c7ba841301721e2c037414b9ef603ac0a98f77001a3db406d841f082a10847be8f751f021f1c3dd85a509ae13b47bf8f831eca052c0b4c2cb001f003c7b940b99ef603ac0a98f77001a3db406d8087010a02e47bc8f67078e07147b28f73001e135c1fd40eb81de03cc07541539ef632e47bd80c71989052e23f847b1f0604262d28f768163081414b40118d3e18a2006c01102a649640068f7104e609c47c08ebf021202c47b98f7f0d961bd40a58f6917f63dea0a5c1c11986052a006c00d029f03c407680eb9ed20e2475f400d82a649640d4800d0e461c9496c86f501623afc1c48f6903aa0e247b48f7301d63dfc2b58f7a81d707240e38f651c121d72006c2dd002200340b480eb1eee053c2d68288829f09bc2dc8f81029e3e0a075c1691d7e00447b980eb04de335a075cebf05ba054c3a1801103523dac14480eb06ae3d940e485a709f63dfa0b4c00d01b20e247b48f6f03fe3dcc0b482990521054e362871f01623afc006801104ea3e041388f7107123da40a9871b1ee5054e3088f7a829f0b1c68640b1802202c47c0827304de3dc47b580ed16e102c600880db08363dd4211840f1efa3ddc2dc87c71f0613b40588f64829707040df8caf1ec903ae07682c505c20ebc14c8f6f0706081a008c0eb00223afa075c14f029607047b480eb001a01c436586f502a62d047b74153829607047b481c91efe00340d48153126e15340ea414f8296036406980cd1b1e363401d803d1ed63dd40fb82430cfa0d940a784e8829700447b28ebf07e2052c7be8423081a11e66858f8087e33da47b981c31efe00342ca84fa829700340a585951f05052e75f8479029600ec4478f6a8297003468a80eb0352052c03880091c5d052e02e800d035203ac684921080df328c7c0400d848a00341228011818e01f2006c77f1f02169c7c1800d1eca0724101400d8efe3e042d38f830b5a3ddc23e8ebf00de00347bf81c3002101be75f80d9048607dc67e4011965e3da2006cf7709ba3e0c0d4835102961bcc3a483f100de00340088d0924c51dfe1348ebe8b2b169c7c085b91eee031c2ca8d00821307240e18f6502123da22cacf81248e3a4c026859512791b862d38f808d5314e4269447988fa11fc23c8f771efe2f247bc40b1848a3dcc16680b1071209d41388f691f023dc430680f106ae0b9c391926f0dc23d9c3548bc681633dcc1228ebf0efe000400480b100e2325e36292590eb91dfe7b9877f1ed2070c64b477f9ee60b3412281091f0209bc3bf8f6a9a2b0d5c7b9477f9d7e04243bf8f8108fa342e2d68f76965f091475f8cfd111f04247c08ebf03ee342c2d68f7708063dd402d8b2e821304244478f82978f071c7bf488f9d7e16e4131c40f1eed042675f80eb02123d9c0e38203992e3dca084cf731a12080c7bb847d0211080e0428d0901b63afc6c78d8d111e07dc7b582630b761dfc1018479178e3de2447cf731a123afc08484791ef2223c7b5803b04c60d5c2154d0d8c1a0b9a447c3c701b6034c50d8ebf1b1e3634685841b1eea016c473884b0b66223c1fd4d0b839a3dcc86a83b106ae25e2084c109010a06a41ab92629a130b347b94d058f8e3dd2681d2471d7d34062078ebe99ff03fc13892471f02013c02685951ed609c4130893c99fb097c7b54bfb81de2fea67dc4091eed33e620a8f7499eb09d466ac4071f01330e1ab8f648d6333547ba44fb8d523e0a1c4c6b11eea0e2466a8f80871313ec7bb83891ee513ee27d8b0b8b5a3db227dc4fb0b4a3e0a27dc0fd09f63dac82282451ee62c2c972872304fa3dc44298f7a8713330c7b68389208932ee65d8f7a99e7104c7ba47bf8f7e052a66ac4131ef533262dc8f8291eb007c465438981fa13ec7b5824516161c4c8d2835511ea3e0c7b7808d05ae332406d81bf03820e2466a8f6699930b5c04680fd00ca3dec66480de9943158c7bf40f59f0611cc07a82c101ba135c6508f65001e0b567b6814d85aa3dba007c1b900be0d84005929725a24b94007823a80170024005814c99430fdc6504ce188fa11e47bb91b71ef1337e20f8ebe99bb06bc7b94cd988123dea66bc40f1f0133567398f6482c305847b64ccb80ca03fc06f44e98d9a381203fd1030a49018e031846d010e03cc1fe840500f63dd47be8f7f00fe3dc466081ab252e4b9466541ab835206b40d58f651ece13a40898156999711b404391bb1ed633546658f7699ab16b47374ccba3763dac6658cb79d2632da665c24504ea332a03dc087080e3e041fe8f7500fe3dc46608cbb1ed203cc237806303624c2490d807a99830b0c1638cc11ed901ee1fe8f75080e3e04027807b2376091413a8f6b19973db45858f729993032c662c3fd20823dd2661c8f51983169c7c14ca39d563dc247aceab1ee2328c7bd438981fa01941c480df1eca070c47a4ca3880e3e046519044997710241fe8ebf0d623dd2651cca31973102475f4cb787fa3dd2657c6e11ecd091e1238f6b1ef632962038f81081246ec75f4ca3858e183c12280f504ea09ec7b68f6b235e3a62650c3fb09e2325e3548f7e992b3a7427e4c8b9916) (ReplayFast.packedGroup 6 0x2c7b6800900c63d940078ebf000202fc05d80e1059a000c7c180710d8a054c7b1400b82d20002004c00f1d7e0724000800f1d7e3dcc16680131f05000600080bd00c63d9400680e1001e3afc7bd8161040e3ddc2398cc88003018c7b2800d01c2003c75f8f73037200047b880871eda0d847f38259114e3e0403d8f6a800301bc0078ebf0002097412880f51ed607dc7b64001801a03840078ebf00c63d947b981b900023f9c7b6400180de018c7b28f730372003c75f805d001a038400087470d8a00247ba80eb006a00ec7b581f7001a032406280c3001e3afc005824300660efc137816a81d7018c7b28f730372003c75f805d001a038400092108013003c75f803d01e100060378f7300c63d9400080091ede03ac7b581f901ea325c07840f5801a03240078ebf048a09441218f6c81e30034070800f00e23afa075cf73001e3afc00480631eca06e400680e106ae03aa037c06f010e3db2075d21f244e2dc203dcf7b001e3afc0818f6e80df018c117836680c73dec0758062801b002c006807b1eee01bc07a84871efe06ec7b280f102ad03d60788f7b00f63ddc0078ebf082a3412078c06f1ef601ec7bb800f1d7e03c47b281bb023103c67bd80eb80f63ddc0078ebf09da03c2037cf7b001e3afc67c807b1eee0efc7b7808d1ef601ec7bb806b00de003407580df07f63dcc16b80f481d73dcc03780871eda0b0c0a7800f1d7e017403d8f7709023de42438f7f08ee1c7c7bd84891f06183c4314087801e3afc0a58f7a80df01bc7c080871616003c75f825501d63dac7b78f7b1ee201bc7c0800f1d7e040e36a8cf881d73dec7b8808700d6003407586c524923a647b78f8309124d6a075c00f1d7e03ac2fe40b994fa4352043cf7700f7003c0d5406f801e045c75f400f9ef6021c0078f8100de3e0c05c8f711ef6286c032800b0b723db4161825300f61c8c972823503de07c47b5804d00660efc679407b80de3e0c05c8f71001e3e042dc8f6d04a60b0c7bd861100f501be7bd808700de080a043cf77001e335203dc14f05cd003e1c48f69001e3d9402f81ad1ef603ac03d824504fa09d413d8f711eda3dac660835904661c4c972921b234a1bd4391921f02060b9c0048493261101ee03d8f83021232dc7bd407b82263dc408d8f771ef601ec7b68247010d046e7bd847302263dc466080eb07123da40078f65035a017c0378f7f0ad6040c38687050d761d1c4298009049e3dbc5b28f6d06a22d02089c0ff00f9003e0078f7a8207053c0ea400f87123da466e800f1945018e005800d02ad003e0078cc10712018c7bb8f6901d6002c006815709da13c47bf858308e2206c40b842c80c70e247b480631ef2002c1fe8f7500ca013c473800d1b1e36342028f7d02ae13bc27282051edd003e1c48f69001615ac2b6800e810f3ddc03d8f6d194a3dac74c92e50e46214a03dccf5196d004e13486e0801f3df49ae8f7e8017002c7bb82070026046c7b681131eca01ec0e2800e802707140058f7702263d9400981ad19763da2009c1131eca046c7b6835909ae053408d8f6d00163ddc0898f6500be01ec043929700264b94123823b1ee207c47b58f7b081207fa043c1031efe0084013800d010e3de42418238829b040c7bf800d01ba158a08dc14d1ef606d475f81b31ece046c0058f77005e006c0108027005a363c6c68cf5048622542d08cd4836b002c66c8f76820707147b9800b1eee040c0898f65036a06ec26e807b25a213ec01780871ef212149dc42398536037a0d9cf7300163ddc0d9820788de3dea0d9c113038a3d940d9808500be01ec0818d93234a06d490f400b801606d47b941c984aa3db2005c00b090e3dfc0898f6508d606ec7bd80eb020601ec2408f79010e498a005cf7b005e0fec0058f7f09ce3df40378cde82333dfc27380f0801703ac01783fb095e135c0898f6500f6040c6c78d8d037611c4968808500163d9c7b68119037d06d666181138392044c7c182d71edd044e0e481131ee20b3c7b7411383920b540e480c90036044c12282511a05044e670814f1ee606d40898f67010a413a0dac1131ece06d47b941ff86923afa0e4c113022a00b47b78395052d07160758f7a837f16cc2dd86548357336475f411788423dea03dc07b1a123e0a03dc1170912122c2428f7b1eee3dfc7bc840900f5045e160802d022e0a5c7b7416b84c63e0208bc027004206ac017801b1b1e363454481170b6216da08bc02f070606ac081800d022e046c2578f6527723d9c7bc85b91eee05ac65041ab9eda05a61648f7280f701ec75f41538372017c07586c500121d1c16482c51eda3dc40a98ebf0b7233ea0a9c5a719fd052e204842108f1000e0dc805f01d60004001921f24de10247bb85b91f0611cc166929681e3107c7be40b9891200341698ccb0032286c2da8f8080df01bc05c8f81003e16d47b883c71ef2021c1df8f751ef611b407884111ef903c666083891ed203c40d585a50b5a3e0c7b6860f00c21d1c12792ce817301bc1df86b0802300442c2406f890e0fec2738f7d00de3db42d68f81083a3dea037c48707f613c47b284d71ef6052c075806f1f0216940b48f8280df0e247b4806f090e0fec26b84f11eca06b405c8f7282973dec1c48f69090e0fec2788f65035a135c05f84731f0616947c0806f06b21efa05cc36120ee)))) (q (q (ReplayFast.packedGroup 6 0x1ac03288628f8b0ebc6c58802875f20b440988030eaa0ebc59d87fb0cda223c17987f30fd60e94180882b00d601943e2820904f220842b0880b0ff2206428a81f48ff3144c3fc47c59026200c3aa83af16761fec336888f060220ac03580670042005c1a791b50272191c40d86f10a8e471440c475590f620b21d7c06900ce0d9c41687eb1142224c3aa87c5111e200c40982f30fe619641d748a1911e200c40983011056172c410481390261fba449c50b101d223e1d9880290f721ec034806706ce1fea43dc3750fed21e62a3840c90c73f1405d48538a4e02ea427c06b00ca3b4c807900708063b5a3ddc7bb00d2019486582551e55204e416806900ce0d9c40942c1893e0b0241fc1331ad6194c5c24837826635ac32984ce8eab1d54343483591a6005c35082b11159206e03580672045205e1cf847090270ddc3fd47bf8be2366a3ddc06900ca1d9e13287668f6f06646b247a78f4e1fbc2ee880300d2019400b80230dfa3cdc0a947a79006031403483010bc60fb23c5c80311a6031400b8a831eae046c05547898ca642423c3c13317091dfe09984d481eb029407a440d80d601a4033840d1b551df609988c917090e4632e83908edf146c13b80c08ecf093c78847638be6366a3aec35706aa40e23adc5390af91b9e37390d68b23164459583a514611c763c78799258e1c74397806e8eab19ac33688a08e930f645fa45518aa23d745ad91568e8f016c4564743a18a0954791473b8ca2191c32686530b8636bc619473984de171a394c3d9007515463b185511ea913562a084d48d6f1adc58747259b4a0ae2391c8351aaa17346ac40fd81fa0ee2150c71d05411c7e58d85d120f2176c58a44018802311a38dd15322b60ff48b0426d84da4bf238ac65b0cba344a23dca4d153d0216042847a8dd70c841b541078a1e28fa01fc03f020d0f361e686ea80873ab40218f89089a415a389c5fb2285070e2c281c30af91c365dd83a314b51c161ec8dc48e03142c4ea46f5843a0d3a15ac2b5034d1bce28289c883130d640c446e786b2411a370c39b14211b561ba89668da724940908972830707041da88fc820f041c0c186d28d8b194c25484ab0c2a35aa35dc6470ca216fa163c4a302c60b1a2f4c5e90f851ac60fd822889131744244466780322dd230dc55718c518462e88ae8842f085c10f80328c1f038c73045fd938204844b545eb894e05c22f4c7671cd5174e4e58927024225d22ddc2731b4a0ada2dbc76f068916d6323863f0c9a194c05845b19f3e0e6c1d18a568b47144c5d145958ca2191c3268653040a36945c185be8adb29445178a51073e2ec22b5c39b0d7905ee331817a8abb0dcc4b14551880e3122298c6631889073e62081ce820719ec081452f85322eaa27dc53f0e2909c61388a4080ef17c403b44f985f6241a279c67b102513c62f988e08357065c0d544ef894e2e52272c6410c92170c8db804488c700ac231447b88f622e226ec6751fd90d7632f835c89a7006c3d3440b8cca22da197c32f09e50cae195840a895f0efc1e484d28927015c8f5440d8c8a43ca05dc0bb1916103420283ff1e8d02ee05d8493083210447a74493a28a107c7a140bb8176451a248c5390a3615f2244c6590fae47dc3a6862b118512062898e970f0a1e1c3c887c511be230a23cc4790aed11fe2a686e6812b19dc04a447d8be61b5a23ccdcb0f1105862f982fb02c2238223bc79b07b23ad2239c65d1c7511c60b1883688df17d436b44578916182203cc4a11cd614c408e8078889302fc1f4440f8bea23a21f8c49f19a10f8e32c8fa6875f0e943eb438b8a22168a05dc0bb22a90e2633d84f8835f06c40d787de854b0e94049917505490d962fd870111a10d863ad8fab13850c7629f84cc85cf15742bf42e1820207aa16bc4f9021604c216ac059099246f409e40878d260ca40438e9e859f12e48da42c98a361a42163c42f024a17a2162c54f15c90b0618d87b684c708543c887290cce16620b0c225045217cc3aa415382c2054a12cc5d306ee2612129c61b0d410946283854923e509363f187390ef214bc1c6424794260e7452440eb890603aa11dc06b112508e632e845684673d1c2248f4480873ab4825404183fe08cc5794037806e01040218ef6846b1b1c1fd401d803a00b409c423387ae2bb2103c12f02521dc2101c0590f9d07fe1ed8aec83f317847c541f181f202b20f7c31d03ab4adc46841c9a77211820e2d16122a606ee20a8f608373044469741b58bd61cec1c541b3873e20fa0d6c10d02e506ae07c819d80a202a20b5c5d107b2162443d41698cca217c21e865482c3095c6264153989a09541248f00807700ec2e88550829f00c414a414d805a006c113414b8932184a08dc5f122dd046625384a91525045e1f1903c821f28dc44e4109864246d46d4822302a200ca081c58d07ee16f207ac5f5057d03c6190889d23e20ecc1b480571c5903ae1e093b881c314e42c240bf805e007c09b40bd86f225ca05dcc8b082a3d42043c6610cf23e2c8f78ddb06d61684427890480f72f3c1d9406f862e0e8c10a8d5d10f2060c1a2406386360ea41ce838a807717442ce4013844604d41a6400f8bea1df2006c6510c860da2005d1b5069e043c028819d015214fc09c400992f20ea44c64003a36e1182000c0631eca34547b9800d1ef6) (q (ReplayFast.packedGroup 6 0x2b34577859505711bce37989d4941f2c0c507839d14492d7e62c850f18792d6e5d1850f17392d5e1cf86c28b97172c31d4a478746291a5a2c6450c9e2d52481c6530c8e3a3435d4725920639b2141c72505052cfe1538d608e7718fc39d4aa387660ed40eb876e95132a2453249f795460e8c1d089f6954727e41d28aa2828305041a54b1b963625e259dcb2b044208645904b2f8ca60c9c0984b2ba36a0d3c09787ac949b29345d9839d16552c863d6802506952c7e608839d166514be629852f16412c6e4a5806313190e4e19186c91ab60e4a587d1b50696053463e4b0b81b20a446b0447b864a11ea581c3a5073e2c7a57fc0dd07f502fe42d80bf11850e261ca88ed09ee0e240e383f90abd2bce2fa870895db2da44c44ae98ec6300c9d0804495cb155c17344478cc6111a413cc2d104e3d0c2098f4e956724b41ba892a95431eb454fc5b706952a4e42d88c307ee0b5a544c3a516ad04861d18120886703642194a81874a0e8451248a7873e0e744fb42598bae229c743825894f74c0c1444a7987ae33aa535c0c9047e0fb2528c17d191929361cd83a11689292628889c48b7f1dc42df42598bb609645c346578cae04e2520c05300ae069a51fc575099928de17992ac94632f5c4b8842f17f1284e06c80c70615186e25385150c35141628289d0942324844db809312ad055e349815693bf2d5c1ce8c70848f091c1cf83a516852416018801f044d239e48283669173129c27e45db9172175c33e85db1b6e239c483c321113a29f41b448fd8bfe104c22148eb83ae0ed2473c5d111c32fac4b74463803e118a1b8c32106e2241487348df8a1624da2dbc1350b6d0ebe19483af0729176e45c85da91a7193c2d984fc918713bc4614611971a133a2edc5db0c212316277851511870fa42f548b98bae22e445348bd8482225633e8894917317241808b7f185e22de1719364914f17444d448a18f4e0da244ac32106d1175e2e885d6912704340bb488f8946153c40b488d865229e474f45d78bae27b22dbc12d0065141628289c488e3128c2a784708243127c09085b7097507a66d88323236a086411086650d2606e40f48773040e04b443141e9837207a243dc615095b12b43b9487983c2219617f83b890c70c8c8da822110bf0e546d8810d027121662ba8064909f0f4c08e8b84829717ec0a5484b8d8a133a126c39f07522acc2a581630499062e42d811d0315210e2f8862885cf129c29c82e6906b14542f542e790b61454173418ba66e062a416c39d160520ae2f88fea904317ec72a46c382c61b0c92d481b8a763902102c2050529206632d8e58824b058c251812488fb11f400a444d80b615d2092c1251cc50e5e1cb878e888f129c3b941a585ea037a010c021118a111c2268eca80d301a40d2480f861e0ada405c3e10065201e25780b28fb30a143ec828090070a146258280834323b40d047fb8266232208cc64f023111ee00e834c81f703ec0564017802e11ea249c01709251b1600b86c4842f005c10b4109802e04220dcc01703711dc600b87708ee7005c3b94207802e081a0b4c01702d113a600b84e88fef005c44a423d802e08f23f7c01716f11fae00b8afe8f8b005c47347bb802e277a3d6c01710bd1e9e00b884a8c2b005c30a4799802e2192231c01708c51e2e00b8e248edf005c8e640df802e037a019c017006515d600b9166881b2a0446843af920a0daa15ac0a30579026604c8b368543103c05042778d6a171a119c5f50f5d072e5508ea282af199408d40c5818a39d206bd1ef1bfa47c206ac58910b1034e2fa80a505790316150879881830874179834f051249f41dc4099823a36c2035c017039501a653d81a680cf17c40f6406587c20c72012c017025e2232011c10b02ad00861198ec8802f005c401806500460094010834f059e146c6c587da8043009440180650cc2234c06a80c50042005c3d3851b027a3f1442788eb0d4e4ab43c58a830566440c185402590060ed40328025004646d42ba854710360b3c1a780d3018a3b3428f877d03c9009603285750a8e008c0348067004a008400b80c104ee103409e83eb109e202c3fb87fb10420f6c1a08842804701941d780231d02203a011c76f075e0ad4104806500d6019c2ba85470f7617243d687c50cee13f440d849d0696047401188bd101612ec3b5870f0b3a2082011c8030ede00841d787ad002e01942ba85470f763f143e2881b069604e433088d301ae034c0128023186a089c9dc827908c202641dc47c596be01923d6c7ad00c91eee03290210f5b09dc407476f8ede01948818f308edf01948f78ee90ede1eb40328ee90aea21e406043af875e135c03287a70a362d7a3d3c3e700c90ebe1d780650f4e1f143f58065100620648f280170046089c3f783b51006019433088d30042005c0ef857b0272366c41a85f50f7620ac24b88069033019440188138d161fce13c83b28fd71f144018021002e191c1a58d8b02711f1626b80c10f5b1eb4032880311a6005c353853d03be4ab45358f851bed1eb67e28017004204f4475884e8eab100c86d43af80ca2cfc2ba42b580ca13fc1f3418983122d84814406590060ebc46980c500ca198c2a087ad03be1a843aa81330efa0ad41a747ad903220b4447880310260c0416e882b1f42175c289861722121eb2032c7c50a4e) (ReplayFast.packedGroup 6 0x2a7c12c86c904122a24151862d0cda04fc4be416d8d0205b41388c55135209c410582591f4609643c8887d19561cf42068c9284e316ec105416d813205b413882838a222682138c099159a05b410e8283135209646bb8fa310fa09646558a651959082e0318acd05d105b66bb821d0cf6216c2538851026a145416b85eb07ee0fe41f48ba10bea30e45ca409980c609641388099048e0dc445e820b09fe05b422cc1330ff611621eac0630583245c1d2894a8417277c53b86870f821f0c58f82470cb23034151858907a6082441f82c1073a31a41058c6a858319645a78b5105822d0a105c49f0d72082a1b8cb59073a31ca04ccb1b06e209c412c87010ef20f540508a77195232d424f80988ef31c04191874507aa1fec6b5813309f60e540b7861487ab09c4031825908ea2a241b88a7707a91c061b8827104b2296c3808047199a29dc34387c30ef20c8c64d8ca9072a05746538cbe8e03018c1b8825915121c0453b81cb169e29761d28a5c86e319f4120837094b72cb413880630e022a24031827108ea096453b83d918191c0652d83a5169911d65ac83a514cd09c610e8acd050609c2174c98d073e245a138cacd1aee0ba40b68a7b0cd2096434387c122d21c0423a8271195a072c64f427194ca072c1384a6596c2306a380c2590cd226e44e381cb199911d623a8cce85d30ba42ddc21d190d11d62758dd885d319a4566806304b229944d582e915164302174cacd043a0a0c38082e88507177c14142e980c62b34174850b213a264a174c2590cd2018c34387c30f222b34534821d14ca0ba45778c9d0ca2191c12c86870f921afc3e1874b07b23acc24b847508aa17e41f780910b8e16ec61942e994d229946bb873d04e32d8460c423f847e0ba413f406380c6087436482708677028c02c846884e3018c10e868104e20cec37a82f30e120b94524c21d0dea0bcc38480a907ca1f6c956852714911c26028804b0b7609fa054c2f30dea08746438135033e16ec91f80a88677018c19d870914f5202e33d865110161eb253dc5f5043a1bd4577832516ea1f6c05182bf14f60af25bac0d301ea29ee174829685cb08741728da5033d1c26031833b0e0317d4577864d0e110cee38082590cb21f5c3a6833b07c5292637a812f033e16b413a80ba8e03018c57786f51aee04d45c3870116ea2bbc19383250c8e35dc27f8a8d165e0fdc5b847018a72145419386470c9a194c2668b2f0cce2e520cfcaef043a09fc9819191033e03242da46078f3e011215ac6510c8e194c1e88a750b8d09c6031821d0cca09c437a91b505e628942ca819f03560ee2138c27100c6087433286070bea30e437a8aef0b2a0ad4069801f0fb50ad62fa86650b2a0ad43d6460784b2018c6bb827107ca1c041f142f587b60f644d8427180c60304031821d05061a04332825905ea17d461c86f515de04d432985950f5a1f6417283e104e20c74303852507ee1542303c53f0a2a117c35a8550850717cc17b828326060afa17ac063043a181c41f86650dea2bbc09a86530b2a1e6c17a80a9057a1a7c26684ff16e9181e03187b51492300c17b86070c4d292603187b50cce087442886650dea2bbc4018b71099216541df879b04e207d23cdc21d14f6067a3ccc665002639fa379c2890b2a304c0cf4063917a018a1c4c6c509f62cea031c0631d0e018c37983888677096419d8a490a2216243cd89b08de7177c379438987121e62380ca490a2200244d883d922590e261c487010d261d141918a9f170f09641f18b1b8a16268a54fc665094e216c277812d0ee51c061c480630e022dd432c850b12fe00244a887cd13251c06332867b094e216c28a82d7236e0fdc022811b11850e263408389170d1bce1c982ef14d51b0e2c78a9e87132e745ba84a70cf613fc58d8323071106d6289898280c722f40da80630d861bcc5ba46c380c606d44d687f503d21e62031c1b50cd20964031870123ed018e5d187f5036a07a433482590cb247dc3e886c30a264b1c5c58c5900c632225d1c1b513592de63a283231b6204b422341b5917a06d2405c3f70b8d1abe190867d04820db433281510bda18520dacb79174606d45ba83230e8a096434084ff065e142c29c89d113a616242fd86af136612ac8da834b02e2184410c812d101506d6334825923ee142c4c9897f13a2274c18d83a90bf616240da4ba396f22e764488b7496f32de432c86c316fe1e6612c86590fa24b1c1f1851109ea25f403189908d8719ec63c8515094e216c2778171025a0b5c1fb83f90f322e845ca87ed0ffa20043618814972b199411d87728f3319943a28798971b1fd411d806a970f31545ba4b7f8e8a07a2075d1b701d613f25bcc3df16eb09641f143df8a2625544f283df13c5212e620813310952dc62db8615069d2da61fb8b2e96cb0c942db81170f592d86336868716ab1f0c3ce8b9e906717ec4194b1b8cb21f449638b1a969319643eb874d0d7a1f0c343862b0cda2d244be8e8f12f52d26336898495bf10e45aa44ab8ca612ac55dc4a900d52a96565839b15bd229e45389fb074a2a92553cabb07422a9a2a9c1df0a7a154c5414b0387362522532ca6518e1295e4ab839d132d1d6611f8457955a115c3ac4a1f9606295c1ce8a1e96070e7c1d28b48944b17d45124a65873e2992188c2af06212896332821d05e6))) (q (ReplayFast.packedGroup 6 0x16c532c3eb14c70efc0fa4a6180a21a042918259065e296c0e24a5d819203640f24a5b80a2295634080630bc9292e35d80b307ea18224e7c0dd05a6273a344c2e31c9901460288688931f082c190886a8d130cbc34445c3846a170a4a6c227061600c40fe80cb1c02273a3a1c67d06d11a264fa8689139511ae08081e501b20c2a165c5a9046b1b1c8d0823484ef272c4ce895d02fa262a0a4c523065e18e2028d1031362014475440ef87d603da030c0611e46095c782406184d21d0a028c277059e46d4192834f0d9222742e491030666147c10587db006a016402880610b4e16945c183b5076615e445982d314ea118452a80210292059c12480ef159d059e52d8f1080c30d3c3ed805100b200d400f889d04160b3c28f84ff236a0c9432886470d92440c19983b5076604042bc88b30dba30942e384dd0d6a037423585b506160a640b384611e0a3c7c0108f1b149601840748041091a09241658f0282cf22748da832507661b7432686c911ba059a0a4ced91dda3be477d81491dfd237612f8255212d09de1d9867523ca147c881827705a60ed4080857b14ea187429682b11b35234e4c789b7018a253213bd2af0cea479428f83b5020215ec3758d9b05620c2c58785f705a219441a3874704ee1182375c6750c921934022886b0d6a1bac86a8e1c82cf059c46e88d294b73c2c1fe8f0c94af15ec3508c2b00892956038882784aa1d563aa8415081243623aac75521c5154678c82cd1e1103de413855081df03dc07783fd16ba3b8a077c38706ae3cca038c3810dee1b2c038860f01de3f4c2018fcc94973b04761813f1d8d292620a840320a51f563ea86cb0dee0e0251ec05900b60d3a519ca33082a10847e74a339fba106c7e64a25893621ea3eacc170c1e1f5400047c78f4a400a2bec57d03ea121c3e340b78bee02dc230448f8bfe110c1fe848e943f1e548c88135069d1cde39b8865014d287626486f387c21bca4efc9e90a0e275a4d9c53f09560c7426783e1025a01ae299806a93634bbc97e834e932738045568e9492b3435436e91b51cae0d3a41bc6650e8a0c8c6d886c3106d246e32883d08d8719442c686c2922b2bdc2178b0c8d13275c34489ee91bb237448d8993073e2dec41948dd893e23743b4898491bb127c32e876912422f544cb48d3938a24d42fd858910662ffc3c889b11cea14ec720820f129d11de24b84768c6b0f6c31a88dc90f72ce430b416796022c540b38b0490d746d41a58057231d16ce2d9836c909b0f6c7148fee907f02a42f2483789821952138c271069d204632e86ed0e1e0f6c2cb862f1a951fee28588108fef14ec573807703864a4a252c7910f3a23446a984a4830f061c57347c59c061dc43fb479b8e6e161215dc0890186033c18782ba857b023404482bc828328f40a0477997820e8c530471594c62f0a380c58917cd1bce299834a89ab0f4c08e84d48c27142c4d9409992f2026430946d787ee149c09846d38c8e1b162938b2e8d733a2c174463f857a343c15f46058c0a1f140074625990e04cc3a3877c8c270ddc49844d98bf6047c7ea8a3309b2184a30dc6d3139117ae33d84a70a2a2a4a2ddc49b19c916561e981228b1f199437c45738be60bdc29c8ae90c4914ce3298b6488fb1a4c23e44fb8c86234a150c5430541120631f859484c70e8413144758ba2120205cc2fb017110ce30d8ae4881b0e7454043df8a8220da1becc410d890dc632c871485cb12a427d4247864232120f4c269176906b632c886a817309e405c419f8a16305209fc24906f9048e2b98568813314a4031c8bd035a04fc04c80630fea048c0f4819f09ea2fa41d2839d1b161444525419f835a13fc04c81230fea07a409f806307aa3a1c50f83df0fea12ac42d84ef0bd604b41234123813206b409f80630246067c6c58890835b048c09f81ad00c6096417283710a66295a1b8c94f073a2642172c959073a26620d6c1ad027e02640998c4107120d2c3268e870bee1b5a138c0590fb5091e33d82d707ee2e32105c89b15aa05620d6c063027e048c0cf416d82da0e941ce8a54833f067c1d2839d1229067e487839f129105b65a3839f1439048e09f8099024604fc6d883230d920e5421981ac827f0264179821d027e03d456686811492030209fcacd05e61bd410e813f0e1202a43ed413f959a0bcc577821d0cca289437940a98dea04d456682f305ca067c0548da50f3502660318681013205b409f827109fe0dc412383d5109a082c1ce850f18dd0f56099902a86e313fc5f483230e8a1a4c25385310b1a163c2db8dbd09a23f945b3861484e304fc0b6806304b209c400a837107aa082c206889d23e2277c104811d1cea0a8c3cb862d1c951036031816d027e09c400a8b1f0cda018c0b6813f04e2005412c837107aa082c54589de87ab1ef409987fb163e2e1433683d3181a277a138c16d07a904fe04c813f04e231e41414271827e05b404c8063048e1a4c3a28323153e13d42888a5c827f05b404c806304b204fc123837118f2082c138820913be39d415187970c5a19b439984bb1a922c7a138c06302da04fc04c824718f2082c12c889d163e19b434387c310fa277a105cb4f073a31a209fc0990cca1a4c3a28323041604fc0b7c6c904420e540b7887a84171d1434986af113904fe031816d08ea02643a286930646) (q (ReplayFast.packedGroup 6 0x1f5418989d713de27cc6c08ee71ea2137c26d8700810b014403883e702f203a41488219044209bc44a87f515420efc4d98b67001602bc10581e5001602144498b0b02e502162ac808485230144005807107ce05e407481e50432088431c8665025604b41a38291050e30bc3fa84ab0d862a8416181bf07a10a4616580ba83cb086411086390cca0bb41358279052222543fa89b31542443c2fb8a4b06962184790841b084103a603883e702f2002c074805b07ce1c7c2f2906d221d03a6074807100160144095813507ce1c7c2f282ad20da1bf4121910e81d301c41f3800b00a206ac36180e900b6179411382ad0062273c4a641ab8186033c18540e980e2014400583e7025604d42f28227055a03dc0188aff129901c603883b28153059c12788271e4e228c1fe8f2480e3002c292910300bf11ac1da403780b61324456400b80a201c41a78135236a0c943268db70d922274054800b0a72206c02f851b107e120401b83b903560ada01bc6510c8e0bac36e8a4b11a9002e0288071069e04d46db91b50152002c34f85f500be00dc1d9405f8ca6227416784cd0bca199c11d873a806f01c48da8325113a014405486dd05d60d3c09a8db7099200dc04786b5056a2a8201bc0711b6e01441a784c900160aac09a85f5180a46d4192889d01521b7417c820b05320ed40f28993057206a4262824904be3c447618edb0aa23c3c010846d006e03a402f848c898b237477a42b9927e24ec4998941144224e2005d1b5064a191c32686530d921994564800b057202c452e83b0801746d4192834f026a0224550864d1b6e227405482eb05f21b74602800b149608cc2f243818d6a03da121c8df128501c60288071048636dc111821b011e2a8433283c10aea05c428d80a9107e1c7c0a38ddf06f70ac41d9424380e2014410d8223011e2a841e083b305f6090a161c31d087e46b41dc424385d6086c111808f0aea1ad4054824323e20d2c81e86dd056a1102121c2eb0562023c36186b50152199453a8243231616f42e2867d21a9090e2148525098e1ebc367844307fa17fa0dbc495093626ea073c4cb07c239e42db407187660144054866505f60a9c15880711d521c7c0a38ddf1d52039a0bcc89113bd039e38f80e68257232426840e78ab21dd4888407185620bec02880a90bca19d48f2807109921314335834a80e34abc02882fb056202a42f2867523ca146c175821b00e2090c29687af098e082c2ac877501ce04ac59e892d08c22cf412a802112f504ae78a841521bd039e87590151eb600e482d40718cea47948f884c7008a1eba01ec3810dee1b2c1bd80710c1e00f2042c12b09f205e47788f511d9e3cb47738f5f01ce0b0c0424179881241fc82a9159223e06dc0bc44f9a2423d6482c91552102457c1618c170109114e6738cf11a32114c6a843b79c3a1b741d941f19e9640ec7a9403d807a0d647c340a7924a24844938913123219b42b0405180a21c8c05381f126ca097693e834e83e326c4053c0511d0e1c8c36483b300a21c8c44e847b0d76225c1db84f9014e0a5419785230dba210c0f8829d04ba229c55a8aa918da2ac212ec25d0baa09645c944f989f22e0c31143b78e461b2402887230d76225c1978523076d029e39186bb112e0144182832f0a46092c0fa80a707ca0efc2f888cb0c41029e0fa86b5084201042f884610c4223d40534421a2a6452c2108f488497092c2ea825913dd0ede23d8d65052a22741db889702a6443c12c89428d771c8c35d82cf065e295c4c783b3059e22742e48959128d1aee52b83b500a23a9c35d43b78dba0eda02cc0590cad1c8e0288723116e4bf2391c0511d0e1c8c1da8a5714ee2a2434f8b0f064a089c00f8a0d03e92a263918a5714ee01443108b0f064a089c00f8a81919607d253bc0510a461a2c3238e87161d295e6db8050941b0fec8ff91ac93bb0f9405d4723876617241da805106020bec30f80b9131e0d9c35d8723065e251e0b687548f6346b40e485448eab262c4898947074a0f8a391ca5723c91aee291851f0af62c3c335c64d0f5d0b1e35d85f904b22c5c5838a0d16322b8457b8b0d0b120b1a2bcc37b06b2383482c442d885a3c4a26ec0570f6110b686e841521d10dee12a837b0dee1b2c3078fb7082a3ef2072c0e50859076685f8357205d05b60b6835906aa410a0b6cde921a504ae78990e5081243a2060c35906aa40fc76f82550081014602884dd0cd60764060886302da15e439189d3025627ca0b3c75502cd19ae0288a5513e615e688184dc84bb3d8485e824b04ba1b7489144dd80a2076426e85790d221c8c34889f313a6271c49f849f0cd60ddc59b8d49130d1bae4f989f1138e27ac33485608af317941f384dd89ba22744c780510a3e0ed41d9857912b2261c59e89d30a9e277226ec5230dd613743458a578c8e2c3a26ec5230dd6295c52d851f161e19441928227003e0ed41d981e10616187406e84dc94af47c4087801d044d1bae291851f0cca0ed41d9857b255e0ac43508a570dd6121402246338c660faa530c469087d296e86a83b280a31994028868104b2148c1978a5b14c229dc8da834f0c9a191c328804b0cad29de13d8219043a218c14a910e94c326c452dc0510d020cbc12c852314b6298413881c494d300bc00f813894cf1f6c1a74a6194b60144340852314c2) (ReplayFast.packedGroup 6 0xf7c02ac05514c906ee0bd800b036f07641f286670f6a04cc1ef844d099d01560db800b1b1605e402a85e5117a1fd44d981bb043a295400a8276837717943fa89b30b920d3c08e8a5513e627bc31a89ca836f002c0bd805503b2179442583e482f7002c3bf832f0332002c0bd877f065e01542e485e514aa22f405d86b50b5a118421681b7069e08244f9898b13ea27bc1ad8355117506de0cb83b482f7002c3bf832f03320154332800b0efe0cbc31c817b0d4217943f980550bca02ec2d6827f05e617da0ccc4210332104c0dd41999eb2106c8b0417b80aa002c29e877f065e021202ac199001605ec02a81c503b231040998037190e28741a585e30dfe193460e40558016148c29280551882287202ac1df152201546b286fe80ab04cc541805503be35ac3268d6516ee06dc715417b8332002c0bd91e50c82191c463834b02660f920bdc19900160794105813307be05ec267420b83320cbc1f286390f7d07960cc800b03b315042a183e483330664005877d038b362c28f41b79bee285a0cccdb703b2066445e8234833307640cc800b036e1a443be832f0c72366c2f88e870842296c020842d04ae07120ecc199001606dc348877d065e18e46cd85f1113a46d419288990842310c197804102a6076436e862683b316e412541b78332002c3be8d8b06c218e47538d9a8333002c2a0853d0a3e1a7c0cc88fb033236dc0db869f120a0aaa0ccce87036e002c2a0853d06c20ccc0cc91f11b62296c10580bb085a16941a988ad11e2014c2bc8f20833306dc00585410d361994094812f03323594482822709620a420dbc00b0d361a7c3328df3069d05ee32584a900b605ec1f44077823601dc35a848e81fb417420a905080a33cd41fe8f38801701440058a1f13620bfc07e4195947a023c1e08aa082e346b41da40858ab201c43ba915e80e306dc4f38497136900de34586910c8e13241a5400b80a2002c0388539006e22748da834f03ee193419281351b362a8404283e10bee3a1c01b889d069e014400581f7236a021403885390c9a366c09a832515420f842fb83bf0ca2191c0c3873b0c32171a042c07100a214e401b91b50c9a366c0428171050a09fc30f82ed032a29d401b91b5010a065435a8651222506560b88085006e09fc03880510a7246d43268d9b050a187c005834f026a02da0afc46102be262c1ac81d882e30ecc0288071006e46d429c864d1b362274332817105e2094c30f890282e3002c038803700a246d432981710a3619341a78539076a1e041618071006e01448da865302e2146c2f2408580a201c401b91b50a7219346cd834f026a2274005818707660c041398084830f25641d94037832a3a1c01b415f808629cc63d8ce302c6407201bc00b032a0144038815f006e016c29c86ff115a1e6c0c3415f80e20ae452d819500a214e40af81710c8a192c32784a916ee235430c85c7141a16120afc19500e2002c028853911b20ae410581e502be0eca0f8c35902570e1c524812a82bf2414033844105e2356c52d851b00ce14b45bb861f00c224fc496815f122a076412c835521f5061e2f88186832b002c15c81f700a201c40ca805b03e214e4163821913662a842fb83c1008a366a163c1f10a7219948c5857c857322f4005823594fa22520f8c539099247c41a581f70c9a28740f8419580a201c400582b9032907de3a28004832b05c425486450c9e479429c864b1b3606540fb8a5b11a907de2f285f70fea26ca0cac1710c8a4794325853911b20d1c09681350cca0da40fb8575046a065444c87fb105d0b0e38f81471b3617dc1c0846085730ae402880710a72236400581e50a7203dc35a84610bee366c47e814685730144038851b0fe617920f2d2af260906562f2826f112901c6005805100e222748da86c9069e19341928005026a2a840ca81e509920efc2658d9b1d4e07d20f2c071236a1934028819502f6002c44e86c9064a0a5432982b9059e13340bc869f03ca18a418086dd02a60b1c88741e580e22274005819505720b3c10580bb0b9205e40f242b980a20d3c8da864d0a4a131c44b8ea70f5d06560288071236a0c941a78135001622743648005154219340ca84cb07c207c62fb8d9a832b002c03891b5064a1b2414a8195059e05e40f88421038a106c79041f180e206541678179113a02ec005820b0b9207962d68946832b014403891b5064a0d3c09a800b113a1b2414a864d041619941998525098e1a0444b86a1032a1cdc1d982730bee118435a8559007a1dd40f8419580e246d4028834f0016199432684c70d4217dc03891b500a20d3c09a800b0cca193426386a1032a1ad423080b7260906560388525236a0c9444e865113260eda095cee51dc501c60388e8700e201440f2852502f218e40bd800b0dfe0654038805103ca1494005812b026a0ab4113890503fa235432284cd0d3e0aae5408620832b01c402881e50a4a05e431c817b001624140ca81e500160144038852502f218e40958135044e0ecc332861f1b36130c148c1fb0b5202ea0f2d1e300e103a646989b8807b059c413803c810b0e0405b40718016014403883e702f203a4110821903ca0a440428c2f0fea298c5504085852201440748219044209bc44a87f515420efc0058071136602bc10585c907a60f9c0bc81e500c6091419980850696))))) (q (q (q (ReplayFast.packedGroup 6 0x46dc53f4005800619341a591b500ae002c29680050d1a05c46b78138803b17941684005800619341a586410c96002c02282b9236e149c264848e8007002c33280030cee1a3400291f1021e0c8432b886b1509001600191e30016000c33b868b0d1a371c01c866501ce028c1a591b50406007411180f9024e092c2c6919500c60ee40028292814700e400180e70bea0c8c19281050446028c56441058016440c0c380e70d1a041401583eb01f1041619386530cee1eb440583f708ae0bac1d940e7a206017c1d940038006002c33f832101ce041207cc08902d1039e001889d01f2086c01c85f500160c848f8853f0eda039c55586c282d3023c23040f9800603be005867f01e1010e1908b0e800b03e423040038766000c17d81f705e20c040218005001619ec1fc876f030603bc1a58653076a149c3c584f681df000c18082fb0086001401c830701de002c1fb83f905f607dc8da82ff0391000e00183b2827f0a242d6827e8007010c0028039027e000c1a7834b255e0c9c17f8461078e18540b44003807200140218003027f0064044808f0f421182001c043000a00e400586650cf604fc0bd92af00ae0d1c3e7800282f746d417f81698bca0b1a09fc00b0cf6001433282f3060e04fc8da820304f20b1a09fc03900860bfc00140ef868e2c3a031d2af08c1010e0028043003200ac3fa874517ee1794077404380160014031834b236a015c00e804280c71b4c00540438cf606e429382d6800b00e4005853f008600141fb8062800b1d1409f800480c71b0c2998530808700e4021853f0f7e002c25386650cf6018c0fd85e50e760d2c29881350d86089c09fc5f51cf1018e0b491b4808700e43fa89b3143a409409681350a7e1efc00584a70cca1dcc1a38043076609cc07b40438cf61fd4253827f00aa0bb422b40398016199401c91f1021e0c8433f80430d1a3e2c32b886b0b420db2021c00b008600e444e91f1021e04fc031817b0cfe08ee19086650cae21ac2d9417b864219fc33286c7094e04b424986670bca06fc6c284ed033104fe09f803923e2010c2f2823a827f00e40218063913a082400586af1436018c48589091202339c3714039808600e4148813f02f6002c34683f707ca0ed41d992af00be0ac43d887ae82f7010c01c829106a604fe00586770d16440c2d6800b0d1a09c419980fd827e01c407e825f04aa428209fc681008205ec89390b3027e436a148c039060a0d6c14883b286c30d64496410d827204341ca429180161a3414882b10a8a1eba148c00b14b619dc345868d161e194414885c686b70c1401c8353801619dc40943058072002c0219103236a1944346847b076e0ecc8da83270ca619dc1698456856b19dc34582918c3a04041da423b81ee0a440fa403980721fd41d98043001608ec1fb82b5060a0f94163430580161fd41fb82b505da2dfc33d82f30cca09e48da83e50ca60a3c2938c5500c6114c88642b58d8614c4193832516e108ee01c83b304760ad41f280f6856b002c33d82790d8a46d211dc0390fea0ecc00586c30a620c9c1928b71003e08ec86a8279047908ee01c87f500161b0c2988327064a2dc433d8b2f07660bb4021834f099203dc13982b481fb3bf41248f10807300e41824061a36a054c19286dc80730ecc4ac8043001601841a585e50e760d2c38f8039147a199c11d40399b4e13b407e8071202e43b401c8f5c80c30ecc4ac800b008604d40968b7906a60d1c71184470bca01843f8435392b2002c8da83250bca06a40a987f10b6d0c16021820b8a4e315410541a987ee1cea0b4c5e50e750416435836a8087478c02140a982ce04ac1ac80a91259010e00583b306020bec021889d23e20c84587867f0cca129c26e404387660c1402180db1d29015633d87710b8d010e1d9830105f60bc418281f701be060c021800b076a149c3c58783161d010e0b883b30602002c253830505f607dc17880df0352060c02a834b0c8e05a421d82ff05f636c41a783330016135c25983011b4e13fc07d82dd041222b401a804304b227bc074c5d51285010e3aa867106a6010c08281c501d10d4e45391f712850bfe51e823a82d3060c1da878b09f901561d9830105f60bc418281f701be060c4ac800b094e04d409683b50f16015417f84c71b36187c0b442ff894e1e0c27b91b5120a46a202ac4a709fa191c02a4043808625ec1bb89bc85c70dfc56a815485a31c7c0a342cb87aa315431c42c385860b1e29381988417179410542c3894e1e1a15cd1b7026200bc21b42ab8f3e00bc220429189922bf213bc2d11d19037606e80cb0615097689b84152251094e2cf84e2849719ec09c81b90cae042c2cf84fc837707d43dc8199837606642118417083a3d1a11ac23500a301442018415225d08d68938f330812449207ec0fd1dd5082e1f28198824f1d7c2568032820b041409388e2838b112c6289004837706640dd841908223d720ddcf4d083e453a0bdc17b092a126c57a417b9626125c57841698cf613cc3b8816880ab129c33d8607088d00de171825c8017002c01b8689069d002e01b800b025e49f49778865232100de0058d8b001605ec02a851f0efa00dc64387f30a8204cc1a5864d1b36321c1bd862482f701540058d8b0a4901561f3817b038a016c00581bb00aa079662081330de507160bd8a3d0016) (ReplayFast.packedGroup 6 0x2dc41a7813501fa002c700807f0307202c13a810281fb46d4192885116e20d3c26480fd060e060a07ec34f099203f40c1c003027e02e207ec003026a03f426384c901720f1c1fa83f7016e119c2af8009020b1dd4082417b84ba3cea0b9d1030a4d05c60048071224e44ec20d8f3882d3177c58440058cca002c98180ff019200120a6c51f0a4e19dc46b412b8bc64082092c4b90695043e32d92b0816336c400480b0810b05e4292806501090416038913881fb0364063830c81ef05cc1ca40f191da0e52077c2e5015e00240f3817701d738c448b40c18ab21dd489f40b9801208d2058c52718aa01c489b40a982aa157c45c409793e6249c4eb89e1133a27bc09289bc808706e411e867b0eb2040a01ec49f1c3100865cb8c9118ce05f468c400b8f2a4644025834e800b02c415b4003800a000c1a4803707710016001834f24fa0ee40018097069d000e0018d8b0016001433f80030f7a0c84087889d007a00846e38f8b076609e402182fb017218cc1b684ed091d010e002889d0016000c3de803d00423e2c8f883b30252043c13c8043043602a48d0843c81530fdc5cd848e8087037448286d0807b000c00291f1008600f43db876280870014005867f00061ef4190810f0cca00f46bb87cf008604147c583210f1a1684205849d1436207440688251ce220a2021c0050642002c0018665007a17b4093403d81de00160018d8b0016000c002864d06961a6c32086990c960ed40eb82e3032e011407584690555008629382ca800b00146db80050006002c33280f70db6371c7d88c3507ca04ac04680890186033406780d10fea38fc3f78021174a0adc0548a87068e094a010c00b01ee000c0028665186a1b6c1f2812b1c7e0ed40e687f50186033406880cf0fde3ec42e48dc709fe1a0419982dd01fa0824078802107de010c45288f311fe126c42440218186033406880cf0fde023c044808d07ca059c01e80c10042227a07ec3e501f904ae001800b01ee1b6c0028665186a0f940938ad1006200bc00f877107ee0edc52c8485076a075c3f583b281ef000c00580f7003200ac3fa8c410bca0fac16140f7800600140938ad101ed049e595821b04462c8207bc003000a002c018802f003e18142f2820b026606a41a540e7805e19ec36b40db94ca0662031c66500721792030c6e3138d010e17a859d042603da002c3b30006002c0218063000a0c0406d834b025e18cc0308fb105850186002800301b60d2c332806081b7010c0028301029a000c0fb8aa301b6055400586530c8e018c6eb91e30a4d00160fb804300c64354001800b0cca00141a58129025e039c113863303fa04146e3885d09c601542fc812b02ce0d644c18989130a3e5c4be41058bca0b0a073c003069604bc094800b0cca00e62568b3a800b010c08281f700c600141a38747064a089c029846121aa191c328832301ce0fbc10482dd0016082c6e3868b09fe17241da81cd01e203dc3ab87210f221ecc2ce89e31bfe00e2082c04321aa19441a381f700c600143a391b701cd00e65c8803918bd03de038842481e30bd407880f7093611e207bca791a2103c668383d719c9039e00180f70bca387430e80df83ba0ed2002c3270c8e000c0058b3b04f21a2c002406380061504099877d165a0d2c51e81e5064e0c4403440618c3e37ca021c003236a191c329834f025e04a40fb8b2b190e002c3328005008609dc15a880a8087000c8da800b03ee321c595834f0252440c002403994a23442002c6470ca61b5a001c00b00063a040028043007235dc03040398086001432691b50006002c74080e7076600e400e4043800a19348da800b00063a04021821d00c336dc00e405986fe3252021c003000a19341a583b30016190402291b7008600148db864d236a0d2c02b800b00063a0402c8e870c66123a02cd1b70c92190400e82ed04f229d42de40438866066c37840358a2a20d436688c2800b0ecc00580050cfe0c8400183b503b600d4078883510361e6201ac67f0642043c8f8889d0cca091c32b886b004e0db413584fb008615543f540058766000c002800b06020bec0fb83b503b61dbc2aa82e705c62c3c329864707f23252002c00300163a0400280351036087452d85e50e3e01641dc86fd03b60b8c03083e5008243841b0905080c3145409381f480b3002c0018e81000a00d410e85e50446206c33282b11bbe0ed46cd857b037500d61d981f7006a01641a58651000a000c00590d500c501660058003069621e41768005064e18543238653076a076c06f82e307e6325201ac035000a0d1c0fb800300162a7c5874035800a07dc13c82ed000621e402b800b076a076c06f855505ce04e401783eb07f203da002c3b3000646d432383b50ca6002c1a7837f192a1b24459810510360be40ce8665000a09dc3288e810bca1c7c03081270cae016402080351f9e41f48288f4d225a43841aa80e30855049e28a8835077e230a082c3b3236a199400286470ca609dc32880030016018e74083b502020c2c169858a800b0ecc176834f236a000c43c87f50c8e194c00583b506fe076c64a83f901bd000e00580030c9a0014031868d01f321ac6d44063800a000c0318db701cf3a1c320890680c7000c031801c81471a6c34c804517422982031c005000619348da83b300731924135852d04f2)) (q (ReplayFast.packedGroup 6 0x2a2002c00300220014058854313b22cec1df877d000602641fb9103108e026a058c011000a029c00180b11676023471f85b90132440c48488ef119e399c45440b1802200141df877d016206740018099108e0fdc04d40b1a20603040088005077e1df42dc83c9003e000c05380450cca1f6405883470b5d03062d28004814f023c1e38b3a800b004400280a7008a20ac060410d991e31845c9817d1a25041637682391a961c3c25a40c1a206000c0538045002200142a18feb0132380455688470182117400880050a86000c4ec81eb1676068c0179200818300443be800313b22cec2c68a590a422f1406040a7800a00440538105118e190446b41058022000c002808f167602641e0877d108e029c2f8852718aa3a147f540a78022000c0478b3b013200bc24286091c022ab416c810d020a178433a80a6820b000c42381051fd50436900845b03d62ea2082c64d09ca056c13d91b481d72df446b8647069604cc0a64005800a0044075810507ca04cc3a841058efa4082075c5e10009032e3be83d1010a2cec50d912c815306dc065400581d62bbc3238653043a02a407b80450022001422c89dc81d7004405480f7008a11643328c5507ca02ec065800b069e46d406480c70252194c323828f02aa03aa054c003002201dc59d80a9043a321c29340a9800600bc008852703321494099877d0a820df467781a109fa122c0e380a881ef121421f40cb817609ec06540eb800602ec065930304fa09d413d816d053a2cca070cbdd17c5032e07083990196453c202914881c31c6c200914b080e451a065c41107fe455a05cc1f102cd02be79e9133081244e204dc51d178a156404d913e814713ac4238717015e17441ed84bf0ed61ccc38787cb0d0e18ac2cb4085810a028c689407f8132211c03f40af908e144438b40a78b1a46dc56f407f991e318418d807e81470f5c1ed8cec810b0f641ed8cda80ff323c7288b9280e702e45b9406b89a6056201bcd191aa237946994011800601fc035800b260600dc07f80c700e602140518a6704f60044075869114ce05041048009014d028e03f806b006e0384042c06b001601cc0428a67043a01ac00580c7000601cc0428a6704f6032c98180a3006e01fc88180eb0282299c10484ff0cca0024053811b135202bc04c89f3023a272c34a89bc814f029c05b908d1f9205fc83d40eb8646217a05bc5d717b50216035800b00fe00dc28a853905361602035c06b064636c43648221010a0432045c77107a102160358db1025a0c8c57780f701b20e4a035c07f000601ac00c80270186033406881e3010a04e429c808b0a363a042b1857e811701ac0018077813220ba035c00300fe01ac03b808b15de08743298647064e09c416780b7001205ec19787830aae04c4243823f034a04fa05bc0b71072160a05cce5118fd01de035808b22062bbc3268169000601fc40d84ff05d202e403b89ee817302e42e88bda81730ba403b8811139502de0e082e2815f289c075408ba206022a04bc811137e26444e084711231022e001806b06e202644238c2112b901de2eb8b4880d701ac10e8077059e000c03f806b0ae601dc57786530a72133417483d301322db203bc07f0006146c28a809905d227bc493899d13ae196c23889e080d701fc03b806b0f120d2a035c07700fe14e4001812d026a022c266806b07d20f0402285eb012e1ebc5be85f68117194c55d406b87c201aa03bc07f0a72000c28a851b00ee236450e809680ef132403f851b0a2a022c001866500fe01dc04bc099012d022e03f851509921304096851b011608641a38615052a000c04c889b0cca02e41e383cb008a05dc32a81bf0b520a1c183815e811701fc28d8515099204d48da87ad0006026405c83c7027e0c1c05b9011012d01fe03f87450ffa207440087ed049a2052042c0890116002471887ec80ff01fc37a821d010a1f6c577864d0ca60c8c323800502d229ec138800302e2172438482dd00120ba40388e7d1b9e26b2042c07f15de193410e86530646191c0028169064a1bd42db80af23ca194c04280ef8c8e2da2057c07f0dea2bbc19285b70c9a087432983230c8e001400184c9015e145c2ac8775001244e489584151e7902be5778323020901fe03f886300fe02bc0018099001221dc62a895d133a262c74187cc815f05cc03fc003013201fc05780ef16fa26ba057c00300fe02bc5be8099133a262c18d8196815f000c03f80af06960c4c32388d7032f0264004895d133a27bc32d8e50815f065c110807f00061324263819b25d602bc2f8845f236e02e20cec67511ad066e0cb834704320884550802f0aea19940cd800b04f609b406580a30d86066427985c2833713241a380030cca02e41e383cb008a066432a4197800601fc04c91b50c8e235c0c3c003135d041600185250132211c1fb823480ff01fc1918db1072604b406c80f681df1a4c0cc883680ff000c03f887701f901fe077800b00fe08641108aa104da09ec7008199005e16fa077c07f0432088455080ef043208842ba80030012061c07e8677032e0f840824197863a04162ac810481df01fc10c8221154200bc00180ef032e066633a859a832f01fc1a38003043208842ba809900061994361865502b6440c423407f800646d4323807f030f479407ec099135d01fe8da832510a2) (q (ReplayFast.packedGroup 6 0x1152065c3a3073628e2060c0ff057d02ee060837906ea02ea060ca0706ee168a05dc51315a502e605c83a30742285205ccb25074a28aa057c0af145102d605a83a30742243a05ac945074a2442059c513016628641d08a2e81670e941d18b28816333a44b840af874a0e8c59140ab80060212012c1290642199410d802509d20f342b440a9811a276434f82ba814f023404480c3019e203a051c9e1085e26f204dc3971ce9014e0298310811726141bb893c810b36240028930809312840244013802646d410d8aa080ff1d3c49d40778a262552039c93b0a1224da035c5cd1021001645e800480d3146c8f74063892e16ea02cc32101f1004629c80110eb500ce01981b9021613da021c0190085015609a88590b6d01464738394808700ac1f58aaa801704b409a866500661b3400540118536004201cc5db07c500de1ee8a951d1d00be3f489f2804313fc0b281788023070c0f18584801704d451f40058cca0044002853d004200bc37483930a7a0c8c364815705de032418c80f1165a000c04c83e5001629ac2f1826f131616142c0852309ce02e2017c011000a19940108039005e046c73d86410c9a011459d88d706960f0409985230fed00be017821d000a004401080390a7a23c41108219000602642ef9103108e00dc0998c41154212bc1a58cbd18660c4c0ae85f9133a27cc4f780d512b900e60018011000a199401080991d02211c01c85f1023639ec022815b167610e49818c2a8073000c0028e81005e00440108099108e31e411083e5010a010c1a581291cee19942ef912d143600e2021c221043a14f41938347197a0154034402f800600440028665004202648da8c870ca619343238f5711ae0814423802f006f148c19790f8805f00440028021236a1934643864711ae0dc400186650132211c08d8f570626194c155807f00e646d4329864711ae1944643800301320f941ed85df019644b41fb8a1b1675008600880030042440c0178323165a2bbc04c832f008e27ba017c0032206004401b802f069604cc0108058805f004401b834b0266008457791b500d6000c881826f065e148c01740378086440c0088003006e008402180052206004429e800300c60144257805880a3018c1a780432206008461980b304da0142031c043002204cc0108003220601661978523001202dc8a04043804200442f080431676006406180d11882002c1fd852307d602ea021c5e1064e000c010801102b2010c1df85ad0b4a1df4197852302da02644238c650e26319a021c0210bc219443238043069e09ec39c8051955a000c0088099108e0d3c10486f5064e007c01580050a7a480465e838900a20cbc37589cb13de02d44f040558156031c90040438042000c2f085c90ca2191c0088133065e148c02185c704ea026442391311e76102420189f313520d944fa40438bc2008400881330a460cbc19381590006169c017c16d0132262a010c0110cca00843498745064605ba010c00500223a0429e8003005e2bbc8da834b04320884094805500862cec8d08a4f0112030c06781a3061a01641f685b90041016633d8b4500b1010e01583f700850156008802f069604a48da8221043219ec0028e810a7a000c13d80550056022406780d10f76018c2d2802181320082031c0590c9e182439c405580c60264423815a805f0044002802f1d02000c02a80379676026401b40558cf6194c017832702060fdc27982d908ad00be00180051d0200440178077167500be0458003000a3a040088c790b920c9c19286510626194c33d802b003e0fdc077805503061ce427f822f069e026c5ba8099108e00bc27e8547131627cc4fa89ef00a207ba017c099108e050c41c802f015e1a8c423837100fe01cc613887d0e620d8a04dc11d1d020f9404d408b8cf6001400885a5014e007c01583270c9a194c33d8c79014602a464a84fd0aae3fac9008ba908ba116c04540a9864e2ab40aa40a7864a194c29e8b3b0032022471f8c950f75028e1f280f70261026e0518234800b0044002832315de005201bca1b011a211c87d4021811a242448588471be900160088003000a2cec4ec80990a86073c881890911de233c47c8cc711b5001601b8021000a2bbc2408c02800b000c008802101d6001401b8099108e00c414a809b077e0f1408185bd0332277c87c409b80620a5400180990efa04ac4238103016100de2ef8020805f44d489e84091e810086002802f020602a400880030132440c4238037014e0efc2b4877d178a1474010810d0b9a450201bc5c5186646d41a5826b13be149408e8133222e450c8a0860d006d00be0548011000602642f08847005e029c1df83f70ad21df45e2851d029e43e2017c0030022001405480990bc2211c332802f03ca0f041e18045186a053c04d80b1978a147487c409b8bc2039a017c77d0bc2007c017802b013608d413a8054815302a41df80110efa000c1fb809922062f1428e884708a644da054c011027e01140548665028102a6058800500221df42c680c1015105060ec83e502661bd429a41318ca6246a058c011000a17842c680b107ca04c41378c86827f00141e780c100220f041e78005016104c600f802f005602c402a8525036d03062f0908481631df405880a9815216f2058c77d0152171c13a88528153191c33d91b50a3a) (ReplayFast.packedGroup 6 0x5020a1c5fb0949050633e8b1b0bb60da4194872507c5041e00180b18ba202c2059c7d70d3a043a058c05102de362c57680b1026a144c5de40998fca11a2042c031153901462e88051010a14a4028c00300a205041ba80b301d501460a0837512e2026402883e3020e050c1dd8aec828716c46db80f6828305040da80b3800602cc1ba897100a2026429f86630cb625ac4888b5702862582059c051013214fc331865b130e02cc0a1c3bb081e2bb405a8872816702cc4c086970e06244c4bb888f02c6062c4bf414180a2026429f86630282103c0b94099813205ea072c6ef0e6a1a5c39f87030d7a1f8c0b1881703660e3429b818d037a0eac07240cb94060e7c56c40b98a2221d204cc099000a050a04cc14b017202641ba80ca817322fc3e1800507c636dc05c414b917e1f24002814b15da2084058414b80a214ec45f87c3000a17c466985f9094a02c20a1c51102ed050633480b323ed041e5aa88be819700144b888bf0f861e745cf800512e219a46058be48133001404c8b5b01960e8c0838a428133001433488bf23ee1f2404c882112e20e8c5224135966a047a065c6690cb60f8c3768b5f1042315c8308c3a8167032c0594099948e2e9a028c0990006014206ac791106502fe38e8e7480a302fc0288178817f2594028c5d100a102ae3da822a80a314a40288001041202ac4b88001041239d41458791106605a405a8db702fd02ae1d192a880a324441ba8912807719a41ec8513007500d64f5918313b5000600089a9000201440558035113a1c3201ac051113a00040558035017e000405583d9033e35ea05fcbbf0746297a01ac001015600d438a8d7b092a05ac2178778806b000405580510e4a19fc19486930716390c331803481570004055899e817717a445f40ab800202ac0b889a6815702ac44e80508157000434088c1015602fc02840ab800201442ed828307c501ee0b18b6e80a30264000c051000202ac44e88e08003014405d80ab113a000403d837912c901ee55e83a313fd000603d80ab0bb62274028800101aa0de40a08971026a02f20a0c3790bb622746008971173e17ec3ce809b0f56096c44340d580f602ac2ed889d0176014400080d502820e8c19e8a0b09321b8c5044141913a03545658971026b2e7c5d6814a80f702ac44e80bb000236dc07b8e9f00f60ed206acac50746281205dc0bb0bb6035409a837901762274000896c826b014400080bb113a05040a18135035a2bd20a1c14302e3144c24441438002014449d41419b6e02ec2ed800100a2227406a86b7027f0a2c588413597a20de457840bb8006096402880010175035628983e2817702ec1f140ab80a202ac0b440b397320e7c51140af800a25b2028c0510bb602bc002863a80a302bc002805101aa02cc5e983a314d903560008005015e144c54783a317f902ce057800500a2164414c8245000222fc3e487c10d7e45a405980d51116301c444817081ab0e8c09f40b3815e00140288db70b2101460008051015f02bc3428ad1015e001400080b3015e144c00089b50cb21f5c3a6800101aa04d44aa40d59d0e000405780050166144c00280010cb21bbc3938bd1123e2ca4600809317a20f6406a413587b21ffa057c259030a091400088bf0f921f0435f9169015e0e8c1d0891f1d0e04d4538883d107613645374135917e1f2c3a087c90e221f0c3a58791026902be45f87c122d21f2435f8185000a09140a08143015e220c4428bd7053205c626c8970828722fc3e18005028505066db8185000a02d2095c2150fc101466ca83e2800304ac02880010bb619640a08379121a25041d186bd10663fda0a0c12b113a000402888e10bb625cc4b888330f3a0502000cad10256227405a8001017f14e42ed80bf07c5059e4478952817f13fc0b380ad8c8a194c9854001800204ac2ed889d016a02b428283e2815b04ac44e85db016a05c2000c12b113a02fc09d817d11ee28440008879015905f6095889d016a04ac44e80bf0bb605c60b882f507c6211427a417197e20f8a028c12b1b6e2274743817102fa014407b417d82e205f20c1c7911ae905f6470868102fa0de44998243091105f62ed89711f820f8c1ec861282e3176c05f80b518ba2ada05fc515017d04ae001812b02e2172c576412b825605ee0018168825704ac002817a825705c40bf812b0cb20dd40be8986825704ac00283e309fe02fc3bd417f800a2bb20bec6bd106504ae002812b02f72b4405a412b800a05ec1ba897b025605da0bdcad1000a2fc40b9414d829a23920bcc37512f505de36a897c82e702d41f14171815605be74381699cb6257c5594121862e04820b3c4cf0c2211242664165800a26c2032c4a900c9057e337847e82bb00a4044829f0d3e18fa0adc86905661be20abc911073e25820a7c3a3073627ea0a6c3a30736294a0a1c7910e7a25c20a0c971173e28c4640413f951e2a640a58a96826b144c74b849507b21cf42a5854d089e0ef421240b990fa02e2098cac707422ac2095c51107ae196435e87c319321a1a08dc4bf206a17f448e4073955e0de4039410d9fee25c2081cda50b6a0a5c016879281f31a4c1948cf700a2190c3b640518652180436c805081ef283c20683a30dc103c66d2836881df2adc2878bed17bd02f605e894081d7144c4b640e792e20e6c56e40d5892e)))) (q (q (ReplayFast.packedGroup 6 0x268400b8963074208543eb810f233e474431884b70689002e01180011296002c2ed883507a621b44b140239636005a010c79104c6213c3ff40178002252c2ed801112c5002e4d38513134a00044a589a70bb60d440054011874204aa005c669117e0f8c2a587cb073a0e8483187df05fa360c3a0888110fe15bc16680f3035e05d2000c0010006005c046800b000200140108001002e227400285db002247c402b80c3248e19a4104899f004605f427f80da8047000400580170cfa05dc01588c4804317d473d82ba802f000401080170046227410d91f100ae05e40bd40238002005c010889d23e2015c19086650022176c34081650a460cbc0a38f610cfa00943e7823b0f49005e00080030042000444e821b041247c402b83210cca00442ed899f0cd205940a38023002e161c2cc870f0f920a0c45f40238d020cbc39440218002227410d91f100ae0c8433280110bb604b42ba8165028e1f12005c0010006000444e82090cd200842fa899f0086000401085f50d3e1a6444e821b041247c41908033004613fc659867f00150086000889d23e2015c01080270112023c02584650a7e3bba025c021000222743348209133e010e546872880430004334889d041247c419080050cca00442ed80210f7a00cc2a180430cfe3fac207814701e22fca021c681023a2f140214033800219a444e82090bb6012c4cf4021800219a444e821b041247c42ed803300aa29a40848681178a008202ac89d043608248f885db00aa13fc0104033800219a444e82090bb6267c019804b97d205f2019c001113a086c10491f100ae0c8433280110bb62a84096802309fe32cc33f8165028e1b1c27487c6804719a42ed8021854626aa000c0230042362c02c8001156e008c6db80bd0bb604342888134800300440118db700b202f401085db021a00cc2fa8001041200ee06a8e748067198c6ef8147076a078403e4021804600ec179802101de36dc05e82dd0bb6016a010c02300760bcc01985411b6e02f416e85db0d0204342c485fb023e221c01081830f5500ce011803b05e6012c01980ef156e176c43a404b8bea0ac40004033804600ec17981710cc600440118db700760bcc05e82f90cfa176c3348067094e012c000853f00fa051c195810d026a20842fd84ff0fce1aac7f280650c22151c019404b85ba19f42ed8761009613fc02d4067804636dc01d82f3017a0b742ed807300b7047c086405995a2008a025c6631b3a369c253869b00b61ac201dc3b30047004434088c1100a016401182410076087c60f8803050a26b4981816b0bea07b2011c0590d02201446080110bb6269c289824100ce26b424d803b043e0a14140804b05ba185c3d588ab1342046408b80228077090427987d90f4e05bc10b40238076150434088c10022046433189a70bb6090428980590cfe019c4d6849b100a267c1ec8eb122c2453c1958b6710060b54011403b8d0223040088119048200ec05c82850fb2012c08b40b98bb600444d3868111820904289805900ce26b427988050412085c0a181511b21016634088c10022176c1208b1b00b2268429183db22a6200c10f85670f42163453f40598bb6004458d86811182090405c811900b2200c14287d900961aa205cc681118200442ed89a71966090403389ad0a4a126c8b040678d02230417b828100b326ac10481d08047198c10b880709d1004605c800301720c840118011029617cc02c802b011e39ec6d48045118a163c4354059804602e4008814b113a086c1118669041247c42ed806700b214f40948b21040e0fdc30283e5133e29640be917d1b31019e2f9889d043620d45bb81950089004605c86810cca008c0a585f302ca00443de81490df1004605c8681113a47c40088523065e0442008c0b90cfa05dc0a580230be619a444e821b044608241908aa116ee0da42d3801107c24c7c15780668023267c39484ff002105de1908027019a30da0b8c1410579010e15186c102e232aa011c0b90006008c33f80b9064246d410491f10d02052c2f985db0cd205dc62a852702ca05f40888639133e150c021802482fb0a8c0e589c682f70c848da821b23e229a40844177864246d410485db0f7a245c0b281770eda1684006417783ce2dbc1d689ab03020a2a011c0b900061a0405c802302ee14845e28321236a08248f886690cfa04440b28639004a1ca44cf417982521812011c32123e2033401183670b560daa0bbc0b9000602e419091b523e2015c10d8aa10f7a19943408cb308c614940b2863882e339ac61f8cb08173052c05c86811b6e23020a5c0b90d021792088c3210cca19f443582471b0a04442d0826d0c7219520a0c029003208a205cc5df15a209040a581410bb626b40b58171017226820b8c8050cfe14542778065114105be0a88d8482d7176c4cf849707b205c20a5cad10bbe269c28985db135a22fc3e488211355050e39287f88077000410489a70076267a0a0c141029628dc2ef8b1b0bb605040b785f5117e1f0c2a189ad028626aa0a5c14b112205040b7816b0d02149431c89a708de26842ef85db135a22ac3e18687135618b43b4416f828205bc51b899f0bbe0f642ed89ad092e05c61b289aa82df05bc0a5c2f3029505be4cf89a70eea11d20b5c27d04f603d20a5c2410cfa0ec427086370b81050656880050482) (q (ReplayFast.packedGroup 6 0x17248f2851b09fe198402f8d8b1296269410789a11c72267c150852f1021017e33c91e50d16172428d84ff1d02021c07b865b012d01264e089911232223c4df4041801a19e48f2868b0096172428d8e810082000c44e820900be012406b80618ed61c3c847405f80962b8a011c023161d0106006867923ca146c27f804b00c2017c02089ad134a24d42508769127d010633c91e50a361a2c330808711d64ab4434815b1d56029402083e50885017e00686790d1617248f2851b09fe3a0402580870cb6017c32d8811029e032c56089f9111e2ae2030c6790d1617248f2851b09fe012c0308d8b126a2a9c4084061809619e434585c923ca146c27f89f7102224d202fcafb14022be44478ad6804320cc3c88dee80270844426400d9862198400691f10026008433c868b1386047402585c9231613fc31a89e4804330c40068013004219e43458661113a47c40258209023a17248c584ff00be018431a89f080c31724035405f9392126c030402198620034025889d041202d2008c9d513360484492400d9862004c025800d134e26b449885d5017601ac4d0400d802600348f784ff010e00444b680db13860f6c010401180963e2c2e491ef09fe021c008805f12e63e2c2e491ef09fe01ac4b3405b87b622ac02d40ad9a9618bc40c405f8422017c4e4899b07b60e6c8cf405f80be0e6c4c8806b87b622ac24d805b8eae07a4213401192760a6402d8abf15962154008405b926a24bc4a0839b00d5004e02d87bd001a05943308321002612a433c91f108c60d0c07886b280b719e4757800d00761a3402d89ac807700ec4f3803b00963e2c2e491ef09fe19e434683af015a02e44b940bd91d603d406982eb020502e610880b90736266a01dc04b1f1617248f784ff0cf21a341d780ad017a02fc06a80db007625c206dc39b1329035614589e4817f196c108825f017e15b44b88589106611dc3c8879d17a2165446840bf8d7a20cc4b840bd8cf21a341d7804b1f1617248f784ff015a02fc05c80d5166a02f206ac39b0016266205cc68d0cb60a2c05c89d2817f084412d80bd95d62892056c68d0cb602b45898b05154a02e2056c0ad017a2b1456d839b027d02f632d80b30016039a05cd337066902b632d80ad158a2b6c2b58833162102b634680ac8167126c3e940ad80be0cf45608ab91586126c0af838516c5017e32d805f039a0ee416e8ddc80470c84011400d98620032011c89d23e204bc011400d816602b400680b9017a269c05f8cad0baa02ec1ed859d0f2e21048f840bf8936173c4a589a105be0f6c5d740bd801a012c49840b98096003405989310172279c4aa860313c902e602589310f7a196c4d6894b0582176424d8c74816719e4757800d015a02e44d380bb01663b144b140bb8a1a2682059c65b0166268205cc00d0d1a26b44d3896312960e8424d865b134609444d240ad8412227405640b387b6041202fc65b215500368f183b5016623ac0258f8b23de19e402f800d0765019e35b820f04b6097c1088b270a963cba006c1dd01ba4e14006806680bb01741da40b5928224ec005893e81670ecc0258077076901961f282f500c902b6025803280ef36ec8f18a1280e742b41328efe80e342a41328ef680bb23ac0ee83b300ba03749c2406783ba0d9c30e935e80bf017c475805d00be23ac02583b301ba037c9c240338066019a02fc3b30096017a033c9290422251202bc1c51011012e02b80050002012c0fc806710de31da033c39b1795002e2e6800a80972b4402b9103000a0004437804a80af015c88180010cb61f4438589f3173e27d202bce8700ad019603890b280bb1b945c74017800a005a02dc9ab134e268c2e6854d093619bc0c9405783f2015a02cc5fb0d5a17340ea4057800226ba02ac215017d00461ed80108097012c598839d1771012e1d0839b1695010e24d815e8073126c51d40218cb608e41a081048023173424d83a711563e5c28687570f0a1eac2b784270aee185c02e80ed036220c2005c49b0dc50006005800300aa00845f88011001601546c58021000202d434185db0cb61bbc3eb87330086254c62d894f094200e425e83370b261d4a021c5db042a399449180388043002c00880010bb600846c5804b016a00cc145810c8043002c008800100aa13fc6c5801701f203dc29c85db0cb60084021894912a2059c48740558022002c00085db07c6362c05a4033842a3ea2010c96112d22444447896a8023002c001802117d200444b68021002200042ed896712d6015445f84a10a9600ca02ac94512c20e741f14011804200042ed8011129e254c1f1833f0175010e10a886d0a0200e2010c04301d6010c0108001016a01dc27f85db042a21b401c83d3023a13446d386450ca60da412080728087008400085db02e500860108043000201da021c02101d613fc2ed83a1042a21b426a8038804300042ed8021009622fc3e1801500860e841f14021801600042ed80210cd222fc3e5874100aa2ca45938dc30a9607349b287a880ab0f8c00a8b02804321bc01085db117e010c3e140218bb622fc3e180ad0041012e4a283791251010e41689608073196c059403386521c1a012c50b0071008e15683688017002c0028321000246d48f88057055a1d0a00bc67f09de216c09b832d02a209041b6400b8002176c32d894b0016) (ReplayFast.packedGroup 6 0x8e7548021000600840348ad10056008402089bd00d201cc4ba895d13de02dc011404180823aa401580211b6e27d424b89ef016e0f641b289f2808300ac0208ea912b90106222802b00e201440208ea9004201ac4fa807713de0c04049844507b2021443c91910f2a013c7d24085800a0a240558a331d9101de002802b000d01ae028800500563aa4003860b012600ac24b89ef016e1d22028c3a5005601dc035894300a20b2439989350cba1bba035c20906e6021428c869105921a2c03584ff0bce0fc44b3408580560084001897480ef024c2228077005601c432e808512860b2449a40858002021404380fb1b5a365c12b826921aa0d246b640879b3e289c713408584ce09946d68c131b0d01de04983a5088a00ac03882a50dde0b74399805104ce09941278077010a304c5138f00810b3ebc1368ed080ef1bf436f8fb480a3250c28c82c9126e08dc49a402b8d02008400180710002014401540738602210a038cd8b1d520082035c029000a25a2034c00102d20aa44ba4057980e015c4d6406792c6478c0008975016225ba024c0050091019615788ac80c70f9c010406192ae25bc106893c80bf0294433405d842a2cd40624057800202c2029c67107520a32025c1df0a7a13c452081608093000404540358cde17ec45a4029800225fc0148003134500ae000863a805324dc1b98968804f1d74373402584ae09a47844021800203f200cc65b1f821bb41e987190245005e32f83a30dd9004606c80c7061d003617080d902020c3a003cbd912b9000600380011049001e00089a90006001c0128001001a3a0400c400d804a00040068f8b003100360128001003219f4003801700021984034802b23ca27144e8808709fe003434c8011255a23ac0ad400d800201a44e289d1093e13fc0158087001a19844ed854f004e1a9c95681df11d621a47558021055e26dc21a8035067a25ba013c9c5002323dc0a68390800f00044d48011004a005c00080190002278c7c591ef0b9213fc8f189ed000e018c013854b13b5009e59a887a800f021c7c580010a8608cc05e89db008a02148dd854b000d00862fa80a50a86256a008c001135200a4000802513c60044013800100921c7c0708001001a05341f18d41191e2a6c68984a1004101260008027029a47bc47b89c509fe11cc4ed401180220094000868d003323844f740118002006400840299b6e005a012c00113522b4400bc0011352000402488e1002e01240148d8b000219a425986590aca164447b802513a219fc4b7881f104624844ed888d0942265c18b80e4802f01240148001138a362c0008025002e2742012c0010b220092024c0290002012474089ee809300ac00089ef0052362c014800100d227140438a4d23de13fc47b839113a1010697580fb144e0a2201dc5491d3500a6014804100563a1c01d800113d900a6014800113dd00ee024803b048a0102024c0290002353401d85d90052000424d8b1d1812320c5c9403b807600044f140418002238201dc001007601042ed851302620f8a020c03b0052000458b403b805200044378a4d035a27ba015c001135100a600089a9000200a400691e3010e29344f191ef09fe3e2c2e480b313d900a601491ef0a2e478c881805c8053440c1da8077076500464b7892113a2265c4ed865f111d003632e865f17c100060068001135e000c00840278cfa2232008c011001a00044ba40118096003400080e90096003446080111b6e0034000802312b900862a588168023000400689750002003400889f50b9e012c460802113e5008e73289f2803319f41d74011801a012c0008942801b003406680270cf2012c008832100323a0461b40198046009c00c8029113a089c8f881391f16000c2ee80a880471a3433c8176802300340258019005619e4008802323ca1a2c28d83eb101a00ec1ed85dd0282030c00c9247019e029c187894b10ae01c201dc0230cf247940068e350022146c029880c8047478c006808f0046006401583eb011211840258087004e04f40a0803b02ba39a402b403b801a023c011801900560fac04480c301a2118402580110282491c06681ab0abe019c03240238d1a012c0068023134a004406880cd0cf2156c7578141019e030c047808d014e26b4187894b10ae397c16f90a50a5642b2011cf8b0bba1a3400691ef018630a4008804b02820064923803b03561dd401980728023003402587f0801b19e434585dd0cf2003434585c923ca146c27f804b0082008c008832123e20474977889d04120da42d3804900c20f6c25f40498006271c2c489c90bf62ffc352881b192500460068041004619e48f2851b09fe1a2c7408661009201ac4d68087002223ac956886902b63aac05283e52032110a008c05f0c3612ec3b291dd0022025c5fc40118422004204bcbef176e0b1451a406b801a3a0402080230092017c33c91e509fe01ac3b489aa80d700340208023009219e48f2851b0d161984043805311d64ab4434815b1d5602941f283db0885017e250849f1399014e33c868b0b92479427f8811010e19e434585c923ca146c27f83db02361dac387859d0422055a024c00d0cf2479428d868b1d02198432d89a1010e012447592ad10d2056c75580a500a610d41f28211028a110a011c67923ca012c28d805f0642008a02fc6790d16))) (q (ReplayFast.packedGroup 6 0x3c1bb91e30009002e1bc800a802b091400a400f848a003c001801580ce002c02240138cea1a4c41b8062801f00044bc400b801e478c0098373000226244c282110016261a009c3730002260c1f3837300023a04011851b12fe17244be80131309003e1b98050800f126c2ec850d00b5001600289e900a627d400389bd13e628844f0400793de061c022800f135e001c1dd803307360c5c2f8853f13e6197c2c480150c7a1f5c1af808312ba082417d80f4802b061c022800f135e001c1dd80330736197c49380170d2e10c4397873f00de36dc4ae4007801e14fc4f98187008a00bc4f780b7000e249c1d18e651f82027c03b895c800f27bc01789f513e6061c02f80070135003e00e89af030e011400789270746174c4f9865f13de1a5c39780730422250c0f985f9005e177c311400f801e001400a803312ba061c022802b1396197c01c8c230e661cd4018854313c214ac01a81cd18aa01e201ac187008a0014007895d002a00cc4f48c230056197c4f0852b00721d0462a8570801f00c40158429001d00c6038802b800a272c4f489f313de32043d187351ba2278200ec187000e061c022801d135e197c59a804a803b25740c380450742001432f80150ba601fa002c187000a01ac00e806100e226f44f989ef000e162419c401d800a01c44f089bd00d6249c02389af13e600744f78589005617cc4fa80b707b21c144388596805714e43318b7711d21144019816305b637ec609844100622b2200ec9ef13c2272c250806b030e174c00289bd0aca27cc2c4804f006d001602389af0aca27cc0c38045000a00744ae89ef0142017200ec1df0a7603d42fa80a51be20bec17981130aa600742378098800b14ec02389af13e6061c022865f124e0e8c01a804300561a4c4f78589000a17d42078af3139604ec6dc82111286358c000809113160c5446689e1039a19c42508303031d00164f989ef006a061c0228927074615944ae80070009010e01a804312ba249c4f78187008a0e8c32f821500fd010e01a853b030e17d4021813b135e0e0c4938047030e01144f0816300921a844f78db91b660844918894303b62332024c4511b69010e2fa8035124e011c579845113c2058c6da82db0092010a01ac927008e15944f98187008a04742e989ef006a00cc02a895d0bea45cc579811713c2010c03d403593e604740c385d313de162442d89d70cc614ec20783bb000e27d405b85990f1e45a401a89e0808f011c4d7818715a201a203fc72b00e501de21483d30459011e0c3804713ea089474389ae808f061c022895d074227cc4f782090aca182c023800580e61cb4387804f0009011e0c3895d13de26bc4f98045023a011c2e9885b13ae00044c58673016e020425189e080ab013c02a40478aca011c02ec033009e0172023c1d3008d01ae6c589ae80a726bc743818700d1012e4ae8033073a45da024c53f0675010e98180c1232101062838042804300840248040807700ec12782551db900ee76d8265206100e61ce86ee806700e400c898d0006011400080328073440c01540059cea2f3400c8005042a0112015c99d000200ac4bb403386e625da015c37506ee01140028019803213fc03f83e700d100660438675010e01ac49e865b003224cc3eb874d006601fc022834100561a2a019c019127a00cc0ff893500d608e2019c039006624da01cc07f0d1a01a2019c07f00d219d48f19171003224cc4a0893d00d6196c49d803b127100ae49e85c921f9006603f8077010a250c00c807f008a01ac49e865b005600cc34b872f000224b418a8345189e1a3449b91e307ce250427f851b007224ea015c019121a01ac49e865b127224fc2c487d700560004496402b80fe011449e865b16ae0d7449784a10d262bcc49a401980fe0114035893d0cb624fc00c8929014224bc73286970b921cfc5c4802a803324f449f858900fe01ac05280531276012c4a085cd0031014e49e893f0b1201ac00c85f5127a150c035865b0b9209644a18f8b115e24b449c8053125d021e4a18085927a0086000802080d701ac03fc003126101ae02283a307362434497808500d624ec49e8661054224cc49f807f08fa021a03fc07f1279021e49c85031269021602283a3121a14f41cd892f0d260e84494893d00d608cc60e8933127e01fe4a0858924d62ffa03bc0010df50086340802080af015c6074025804a3cfc12a90d6809f17240274073868a000418a898a8043041c01040678d0201a2022c07300d201dc346806712e601fc022849b12d90116033897300fe25a433780770a72146c2488585092e2594118896f00ce25cc039892b0a8e01dc241897113fa0114579803280ff25bc4b8806712e601cc49585cf12d219bc3bb819280e7019c4b9807f12da01cc4b48b530cde25bc1c7897080e701cc2f0809500ed01fe03980770cea1784347407780ee25a44b385ef12de0f6c03f87970e663e3203fc06712e625bc4b38e1512e101de039896712de01dc0338973063e0e9a03bce8112d90106340804080e725d4020c041004101c605189f280d70084001806880c326f45b58926806700cc030405f8a8617d402f40518002262a027c0231d5200044f4807f145a02ba020c001020e18ea015cea9004200044c581071309008e000802b00463aa44c54023805601c40118ea9124d) (q (ReplayFast.packedGroup 4 0x3c2ae82451342001c1ed89a71d020cc401480ad0d72213200fc01d048a006c0078023004a005c2ae880502ca02740158309024e007c0168c870a8204cc03281a6805b091400b8309001e157400e85c9134200b4740881b066200a44d589a9007a267a016c017135a269c00389a88057006c007803b06b20d5c015401b802a000c01380150036091400b8001135a23b40aa815921ce00447408009134e031c122807d09361d9c88a402b9e1209948634027803a009600b82450bc9006e00581150216006c1a680448037042c08a801b005a09143ee401d801e00741ac824904ae002c1228001004a054c81688b1069e0112012c00f003a0d541278257004a0d2488c401d801e002c000801d00da09a462686fd004e00bc844837f1ffa00ac14c82af1f6a038c01f88ed20e100ae00e806d048a31341128003005500be0e683b5005700740368c4d0dfa091400b8309001600940158044803b002c0228023003a3c5c1228001005e22c46d8800921ad00be00e8027001d008e0018014803b005c00783770016008c754801d04c2003c122802f170203fc0c48075069d00be026836e80473aa4011402b854e00046b080088047009412286fd189a005c007837700160004011830917962cfc42340238006005c0078377001600766f68056802f) (ReplayFast.packedGroup 3 0x6440c000400380420012000c019002a000c0078377000200240024001802a001c122800103220802004c001000e00541228b411ac2005c00780c9135a0024338800b135201f411a83d300b226aa005c6750b5a1a2a003c00b008a009c0068125000e0914938802b0202005c0118011001e006c04e802703c604cc016400d804e001c011801b048a005c0079045013a00ac006851b0059001e00e8017048a179400e85c90046007c4d480070cea3f6c00782450046005c00089ad0aba006c0b680130a2e146c00480290082269a003c017135a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38161 : (runProg 6 (evenMask 217) (s38161,get4 s38161 0) p38161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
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
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h21 h28 h32 h36 h46 h54 h63 h64 h76 h94 h95 h100 h104 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38161 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3996 u12 12) u76 76),(R Z7137 u95 95),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4911,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1821 36),Z5400,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2839 63),Z6284,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z194,(R Z4263 u32 32),(R Z7388 u104 104),Z194⟩,⟨(R Z1018 u92 92),(R Z5025 u117 117),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2016 71),Z5552,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,(R (R Z6584 u95 95) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),(R Z4688 u114 114),(R (R Z7662 u21 21) u104 104),(R u71 Z368 71)⟩,⟨Z1226,Z5154,Z1226,Z1226⟩,⟨Z2243,(R (R Z5764 u109 109) u117 117),Z2243,Z2243⟩,⟨Z3456,Z6804,Z3456,Z3456⟩⟩,⟨⟨Z655,(R (R (R Z4805 u12 12) u76 76) u109 109),Z655,Z655⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R Z5288 u109 109) u117 117),(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6013,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3756,Z6899,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4026 u12 12) u76 76) u114 114),Z7182,(R u65 Z25 65)⟩,⟨Z904,Z4935,Z904,Z904⟩,⟨(R u36 Z1837 36),(R (R Z5437 u32 32) u114 114),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6348,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z291,Z4334,(R Z7496 u104 104),Z291⟩,⟨(R (R Z1098 u21 21) u54 54),Z5054,(R (R Z1098 u21 21) u54 54),(R (R Z1098 u21 21) u54 54)⟩,⟨(R u57 Z2089 57),(R Z5606 u32 32),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6648,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z459,(R (R (R Z4745 u12 12) u76 76) u114 114),(R Z7723 u104 104),Z459⟩,⟨(R u121 Z1265 121),(R Z5195 u32 32),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2291 u76 76),(R Z5793 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3546,(R Z6825 u21 21),Z3546,Z3546⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4828 u12 12) u32 32) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u62 Z1518 62),(R Z5319 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u115 Z2643 115),Z6060,(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3806,(R Z6937 u95 95),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4083,(R Z7259 u95 95),(R u1 Z41 1)⟩,⟨(R u115 Z952 115),(R Z4958 u109 109),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5473 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),(R Z6429 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4524 u109 109),(R Z7572 u21 21),(R u7 Z317 7)⟩,⟨Z1129,Z5079,Z1129,Z1129⟩,⟨Z2166,(R (R (R Z5628 u32 32) u109 109) u117 117),Z2166,Z2166⟩,⟨Z3337,Z6717,Z3337,Z3337⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4765 u12 12) u76 76),(R Z7792 u95 95),(R Z492 u76 76)⟩,⟨(R u28 Z1302 28),Z5220,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2393 126),(R (R Z5826 u109 109) u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3603,(R Z6855 u95 95),Z3603,Z3603⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R (R Z5344 u32 32) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2662 115),(R Z6136 u95 95),(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3858,(R Z6979 u21 21),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4201 u32 32),Z7294,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z985 28),(R (R Z4983 u32 32) u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1972 u104 104),(R Z5497 u114 114),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6484 u21 21),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,Z4596,Z7610,Z334⟩,⟨(R Z1203 u32 32),Z5113,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2212,(R Z5719 u114 114),Z2212,Z2212⟩,⟨Z3388,Z6756,Z3388,Z3388⟩⟩,⟨⟨Z606,(R (R Z4785 u12 12) u76 76),(R Z7844 u104 104),Z606⟩,⟨Z1358,Z5259,Z1358,Z1358⟩,⟨(R Z2452 u127 127),Z5956,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3675,Z6879,Z3675,Z3675⟩⟩,⟨⟨Z804,(R (R (R Z4881 u12 12) u76 76) u109 109),Z804,Z804⟩,⟨Z1743,(R Z5376 u114 114),Z1743,Z1743⟩,⟨(R u115 Z2701 115),Z6220,(R u115 Z2701 115),(R u115 Z2701 115)⟩,⟨Z3881,Z7037,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4008 u12 12) u76 76),Z7148,(R u1 Z12 1)⟩,⟨Z864,(R Z4917 u117 117),Z864,Z864⟩,⟨(R u36 Z1825 36),(R Z5406 u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6300,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4289 u114 114),Z7421,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1022 u92 92),(R (R Z5032 u109 109) u117 117),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2022 71),Z5569,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3118 u128 128),(R Z6596 u95 95),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4716 u117 117),(R Z7674 u21 21),(R u1 Z398 1)⟩,⟨Z1230,(R (R Z5166 u109 109) u114 114),Z1230,Z1230⟩,⟨Z2248,(R Z5770 u117 117),Z2248,Z2248⟩,⟨Z3471,(R Z6809 u95 95),Z3471,Z3471⟩⟩,⟨⟨Z663,(R (R Z4810 u12 12) u76 76),Z663,Z663⟩,⟨Z1459,(R Z5294 u117 117),Z1459,Z1459⟩,⟨(R u57 Z2512 57),Z6024,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3761,Z6911,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7206 u95 95),(R u65 Z29 65)⟩,⟨(R Z914 u114 114),Z4941,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1871,Z5454,Z1871,Z1871⟩,⟨(R (R Z2930 u104 104) u128 128),Z6360,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z295,Z4364,Z7514,Z295⟩,⟨Z1105,Z5063,Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R (R Z5611 u32 32) u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z3231 63),Z6664,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z472,(R (R Z4751 u12 12) u76 76),(R Z7772 u95 95),Z472⟩,⟨(R u121 Z1274 121),Z5201,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2306,Z5800,Z2306,Z2306⟩,⟨Z3564,Z6833,Z3564,Z3564⟩⟩,⟨⟨Z705,(R (R (R (R Z4832 u12 12) u32 32) u76 76) u114 114),Z705,Z705⟩,⟨(R u63 Z1566 63),Z5325,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u115 Z2647 115),(R Z6084 u104 104),(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3826,Z6953,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4096,Z7265,(R u65 Z62 65)⟩,⟨(R u28 Z972 28),(R Z4966 u32 32),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1928,Z5479,Z1928,Z1928⟩,⟨(R u121 Z2958 121),Z6440,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4539 u117 117),Z7582,(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z5084 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,(R (R Z5634 u32 32) u117 117),Z2177,Z2177⟩,⟨Z3353,Z6723,Z3353,Z3353⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4770 u12 12) u76 76),Z7801,(R Z515 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5232,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2402,(R (R Z5839 u114 114) u117 117),Z2402,Z2402⟩,⟨Z3613,Z6859,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4865 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z5349 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6176,Z2666,Z2666⟩,⟨Z3862,(R Z7007 u95 95),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4215,Z7314,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z990 28),(R Z4988 u32 32),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z1976 u104 104),(R Z5511 u32 32),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6508,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4636 u109 109) u117 117),(R Z7623 u104 104),(R u7 Z338 7)⟩,⟨Z1209,(R (R Z5121 u32 32) u114 114),Z1209,Z1209⟩,⟨Z2222,(R (R Z5739 u114 114) u117 117),Z2222,Z2222⟩,⟨Z3422,Z6761,Z3422,Z3422⟩⟩,⟨⟨Z621,(R (R Z4790 u12 12) u76 76),Z621,Z621⟩,⟨(R (R Z1389 u92 92) u95 95),Z5266,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2461,Z5972,Z2461,Z2461⟩,⟨Z3710,Z6886,Z3710,Z3710⟩⟩,⟨⟨Z808,(R (R Z4887 u12 12) u76 76),Z808,Z808⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5382 u109 109),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6236,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3885,(R Z7059 u95 95),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4016 u12 12) u76 76),Z7155,(R u1 Z16 1)⟩,⟨Z879,Z4923,Z879,Z879⟩,⟨(R u36 Z1829 36),(R Z5418 u32 32),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2897,Z6324,Z2897,Z2897⟩⟩,⟨⟨Z247,Z4303,Z7464,Z247⟩,⟨(R Z1072 u117 117),(R Z5038 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u36 Z2035 36),Z5584,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z6612 u104 104),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4735 u12 12) u76 76),(R Z7685 u21 21),(R u65 Z422 65)⟩,⟨Z1234,(R Z5174 u117 117),Z1234,Z1234⟩,⟨(R u36 Z2256 36),(R Z5776 u114 114),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3501,(R Z6813 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z679,(R (R Z4816 u12 12) u76 76),Z679,Z679⟩,⟨Z1490,(R Z5300 u114 114),Z1490,Z1490⟩,⟨Z2563,Z6036,Z2563,Z2563⟩,⟨Z3776,(R Z6923 u95 95),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4052,Z7216,(R u65 Z33 65)⟩,⟨Z919,(R Z4946 u114 114),Z919,Z919⟩,⟨Z1885,(R Z5460 u117 117),Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z6392,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4408 u117 117),(R Z7533 u95 95),(R u7 Z302 7)⟩,⟨Z1115,(R Z5067 u114 114),Z1115,Z1115⟩,⟨(R Z2131 u109 109),(R (R Z5617 u32 32) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3318,(R Z6684 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z484,(R (R (R Z4755 u12 12) u32 32) u76 76),(R Z7778 u95 95),Z484⟩,⟨(R u121 Z1280 121),Z5206,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5812 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3574,Z6837,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4849 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5333,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u115 Z2652 115),Z6104,(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3830,Z6963,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,Z7270,(R u65 Z66 65)⟩,⟨Z976,Z4972,Z976,Z976⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5485 u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R (R Z6460 u21 21) u95 95),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4564,(R Z7599 u95 95),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5094 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2186,(R (R Z5641 u32 32) u114 114),Z2186,Z2186⟩,⟨Z3373,Z6729,Z3373,Z3373⟩⟩,⟨⟨Z535,(R (R Z4775 u12 12) u76 76),Z7812,Z535⟩,⟨Z1341,(R Z5238 u32 32),Z1341,Z1341⟩,⟨(R u63 Z2415 63),Z5850,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3647,Z6865,Z3647,Z3647⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4870 u12 12) u76 76) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,Z5366,Z1706,Z1706⟩,⟨(R u36 Z2680 36),(R Z6188 u21 21),(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3873,Z7016,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4228,Z7330,(R Z162 u12 12)⟩,⟨Z1002,Z5009,Z1002,Z1002⟩,⟨(R u7 Z1986 7),(R (R Z5515 u32 32) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6524,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4651 u114 114),Z7628,(R u7 Z342 7)⟩,⟨Z1217,Z5141,Z1217,Z1217⟩,⟨Z2233,Z5750,Z2233,Z2233⟩,⟨Z3428,Z6775,Z3428,Z3428⟩⟩,⟨⟨Z646,(R (R (R Z4795 u12 12) u76 76) u117 117),Z646,Z646⟩,⟨(R Z1393 u95 95),Z5274,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5984 u21 21),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3718,Z6890,Z3718,Z3718⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u51 51),Z5388,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u126 Z2812 126),(R Z6248 u21 21),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z3980 u12 12) u76 76),Z7079,(R (R Z3980 u12 12) u76 76),(R (R Z3980 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4022 u12 12) u76 76),Z7167,(R u65 Z20 65)⟩,⟨Z892,Z4930,Z892,Z892⟩,⟨(R u36 Z1833 36),(R Z5432 u32 32),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2905,Z6334,Z2905,Z2905⟩⟩,⟨⟨Z270,Z4307,Z7490,Z270⟩,⟨Z1076,(R Z5044 u114 114),Z1076,Z1076⟩,⟨Z2044,(R Z5601 u32 32),Z2044,Z2044⟩,⟨(R u126 Z3197 126),Z6632,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4741 u12 12) u76 76),(R Z7703 u95 95),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R Z5188 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2274,Z5786,Z2274,Z2274⟩,⟨Z3531,Z6817,Z3531,Z3531⟩⟩,⟨⟨Z691,(R (R (R Z4822 u12 12) u76 76) u117 117),Z691,Z691⟩,⟨(R Z1498 u94 94),Z5313,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2582 u54 54),Z6048,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3783,(R Z6927 u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4069 u32 32),Z7225,(R u1 Z37 1)⟩,⟨(R Z942 u51 51),Z4952,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1898,(R Z5467 u114 114),Z1898,Z1898⟩,⟨(R u121 Z2950 121),Z6408,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4453 u32 32) u117 117),Z7554,(R u7 Z309 7)⟩,⟨(R Z1124 u94 94),Z5074,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2157 u46 46),(R Z5622 u32 32),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3325,Z6704,Z3325,Z3325⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4760 u12 12) u76 76) u109 109),(R (R Z7788 u95 95) u104 104),(R Z488 u76 76)⟩,⟨(R u28 Z1291 28),(R Z5214 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2386 126),(R Z5820 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3591,(R (R Z6851 u95 95) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5338,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u115 Z2658 115),Z6114,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3837,(R Z6975 u21 21),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4167 u114 114),(R Z7283 u104 104),(R u65 Z70 65)⟩,⟨Z980,Z4977,Z980,Z980⟩,⟨Z1959,Z5491,Z1959,Z1959⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6470 u21 21),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4582,Z7605,(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5107 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R Z5711 u114 114),Z2198,Z2198⟩,⟨Z3382,Z6750,Z3382,Z3382⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4780 u12 12) u76 76) u117 117),Z7827,(R Z543 u76 76)⟩,⟨(R u28 Z1349 28),(R (R Z5243 u32 32) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5869 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3656,(R Z6874 u104 104),Z3656,Z3656⟩⟩,⟨⟨Z788,(R (R (R Z4876 u12 12) u76 76) u109 109),Z788,Z788⟩,⟨(R u36 Z1724 36),Z5371,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2685 36),Z6212,(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z3877,Z7025,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4243,(R Z7367 u95 95),(R Z190 u100 100)⟩,⟨Z1009,(R Z5015 u114 114),Z1009,Z1009⟩,⟨(R u7 Z1993 7),(R Z5534 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z6576 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4668,(R (R Z7656 u21 21) u95 95),(R u71 Z362 71)⟩,⟨Z1222,Z5148,Z1222,Z1222⟩,⟨Z2239,Z5758,Z2239,Z2239⟩,⟨Z3445,Z6799,Z3445,Z3445⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4800 u12 12) u32 32) u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 Z1409 28),(R Z5281 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2487,Z6004,Z2487,Z2487⟩,⟨Z3735,Z6895,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z843 65),Z4905,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u115 Z1808 115),(R Z5394 u109 109),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2825,Z6268,Z2825,Z2825⟩,⟨(R (R Z3988 u12 12) u76 76),Z7092,(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3998 u12 12) u32 32) u76 76),Z7145,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4913 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1822 36),Z5401,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2840 63),Z6288,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4269,Z7392,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1019,Z5027,Z1019,Z1019⟩,⟨(R u71 Z2018 71),(R Z5559 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u28 Z3081 28),(R Z6585 u95 95),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z387,(R Z4711 u117 117),(R Z7667 u21 21),Z387⟩,⟨Z1227,(R Z5157 u109 109),Z1227,Z1227⟩,⟨(R u36 Z2244 36),(R Z5765 u109 109),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3458,Z6805,Z3458,Z3458⟩⟩,⟨⟨Z657,(R (R Z4806 u12 12) u76 76),Z657,Z657⟩,⟨Z1447,(R Z5289 u109 109),Z1447,Z1447⟩,⟨(R (R Z2505 u104 104) u128 128),Z6016,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3758,Z6900,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4027 u12 12) u76 76) u114 114),(R Z7183 u104 104),(R u65 Z26 65)⟩,⟨Z907,Z4937,Z907,Z907⟩,⟨(R u36 Z1838 36),(R (R Z5439 u32 32) u117 117),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2926 u128 128),Z6352,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z292,(R Z4340 u109 109),Z7499,Z292⟩,⟨(R (R Z1101 u21 21) u54 54),Z5057,(R (R Z1101 u21 21) u54 54),(R (R Z1101 u21 21) u54 54)⟩,⟨(R u57 Z2095 57),(R Z5608 u32 32),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z3228 63),Z6652,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z460,(R (R (R Z4747 u12 12) u76 76) u117 117),Z7728,Z460⟩,⟨(R u121 Z1268 121),Z5197,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5794 u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3547,(R Z6827 u21 21),Z3547,Z3547⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4829 u12 12) u32 32) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 Z1519 62),Z5320,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u115 Z2644 115),(R Z6068 u95 95),(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3808,(R Z6947 u21 21),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,(R Z7261 u95 95),(R u1 Z42 1)⟩,⟨Z964,Z4959,Z964,Z964⟩,⟨(R (R Z1923 u109 109) u117 117),Z5474,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),(R Z6430 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4528,(R (R Z7573 u21 21) u104 104),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5080 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2169,(R (R Z5629 u32 32) u109 109),Z2169,Z2169⟩,⟨Z3341,Z6718,Z3341,Z3341⟩⟩,⟨⟨Z493,(R (R Z4766 u12 12) u76 76),(R Z7793 u95 95),Z493⟩,⟨Z1305,(R Z5222 u32 32),Z1305,Z1305⟩,⟨(R u126 Z2394 126),(R (R Z5832 u109 109) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3606,Z6856,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4861 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5345 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u115 Z2663 115),Z6144,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3859,Z6986,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4203 u32 32),(R Z7295 u21 21),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z4984 u32 32),Z986,Z986⟩,⟨(R Z1973 u104 104),(R Z5503 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6488 u21 21),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4624 u109 109),(R Z7613 u104 104),(R u7 Z335 7)⟩,⟨Z1205,(R Z5117 u32 32),Z1205,Z1205⟩,⟨Z2217,(R Z5730 u109 109),Z2217,Z2217⟩,⟨Z3413,Z6757,Z3413,Z3413⟩⟩,⟨⟨Z609,(R (R (R Z4786 u12 12) u32 32) u76 76),(R Z7847 u104 104),Z609⟩,⟨Z1367,(R Z5260 u109 109),Z1367,Z1367⟩,⟨(R (R Z2453 u109 109) u127 127),Z5960,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3677,Z6881,Z3677,Z3677⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R Z4883 u12 12) u76 76) u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1756,(R Z5378 u117 117),Z1756,Z1756⟩,⟨Z2710,Z6224,Z2710,Z2710⟩,⟨Z3882,Z7050,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4010 u12 12) u76 76),Z7149,(R u1 Z13 1)⟩,⟨Z868,Z4918,Z868,Z868⟩,⟨(R u36 Z1826 36),(R Z5412 u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2878,(R Z6304 u21 21),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4291 u114 114),(R Z7428 u21 21),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z5033 u109 109),Z1051,Z1051⟩,⟨(R u71 Z2023 71),(R (R Z5573 u114 114) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6600 u95 95),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4724,(R Z7675 u21 21),(R u65 Z415 65)⟩,⟨Z1231,(R (R Z5168 u109 109) u117 117),Z1231,Z1231⟩,⟨(R u36 Z2250 36),Z5771,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3472,Z6810,Z3472,Z3472⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4811 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1469 u21 21) u61 61),Z5295,(R (R Z1469 u21 21) u61 61),(R (R Z1469 u21 21) u61 61)⟩,⟨(R u57 Z2525 57),Z6028,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3762,(R Z6912 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4038 u12 12) u76 76),Z7207,(R u65 Z30 65)⟩,⟨(R Z915 u114 114),Z4942,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1876,Z5455,Z1876,Z1876⟩,⟨(R u57 Z2939 57),(R Z6368 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z296,(R Z4371 u32 32),Z7516,Z296⟩,⟨Z1106,Z5064,Z1106,Z1106⟩,⟨(R u121 Z2119 121),(R (R Z5613 u32 32) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6668,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4752 u12 12) u76 76),(R Z7773 u95 95),Z473⟩,⟨(R u121 Z1276 121),(R Z5202 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R (R Z5803 u114 114) u117 117),Z2310,Z2310⟩,⟨Z3566,(R Z6834 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4834 u12 12) u32 32) u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1568 63),(R Z5327 u32 32),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u115 Z2648 115),Z6092,(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3827,(R Z6954 u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4100 u114 114),Z7266,(R u65 Z63 65)⟩,⟨Z973,Z4969,Z973,Z973⟩,⟨Z1931,(R Z5481 u109 109),Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6444,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4540 u117 117),(R Z7583 u104 104),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5085,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,(R Z5636 u32 32),Z2180,Z2180⟩,⟨Z3355,Z6725,Z3355,Z3355⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4771 u12 12) u32 32) u76 76),(R Z7808 u104 104),(R Z518 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5233,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u63 Z2404 63),(R Z5840 u114 114),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3620,Z6860,Z3620,Z3620⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4866 u12 12) u76 76),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1701 65),(R Z5350 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2677,Z6180,Z2677,Z2677⟩,⟨Z3863,Z7010,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4216,Z7326,(R u71 (R u65 Z127 65) 71)⟩,⟨Z997,(R Z4989 u32 32),Z997,Z997⟩,⟨Z1977,(R Z5512 u32 32),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6512,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4640 u109 109),(R Z7624 u104 104),(R u7 Z339 7)⟩,⟨Z1210,(R (R Z5123 u32 32) u117 117),Z1210,Z1210⟩,⟨Z2223,(R Z5740 u114 114),Z2223,Z2223⟩,⟨Z3424,Z6762,Z3424,Z3424⟩⟩,⟨⟨Z625,(R (R (R Z4791 u12 12) u76 76) u109 109),Z625,Z625⟩,⟨(R (R Z1390 u92 92) u95 95),Z5268,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2463,Z5976,Z2463,Z2463⟩,⟨Z3712,Z6887,Z3712,Z3712⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5383,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z6240,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7070 u21 21),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7158 u104 104),(R u1 Z17 1)⟩,⟨Z880,(R Z4924 u32 32),Z880,Z880⟩,⟨(R u36 Z1830 36),Z5420,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6328,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z267,Z4304,Z7465,Z267⟩,⟨(R Z1073 u117 117),Z5039,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2038,(R Z5598 u32 32),Z2038,Z2038⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6616,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4736 u12 12) u76 76),(R Z7699 u95 95),(R u65 Z424 65)⟩,⟨Z1235,Z5175,Z1235,Z1235⟩,⟨(R u36 Z2259 36),(R Z5777 u114 114),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3503,Z6814,Z3503,Z3503⟩⟩,⟨⟨Z680,(R (R Z4817 u12 12) u76 76),Z680,Z680⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5301 u114 114),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2570,Z6040,Z2570,Z2570⟩,⟨Z3778,Z6924,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4056,Z7221,(R u65 Z34 65)⟩,⟨Z938,(R Z4948 u117 117),Z938,Z938⟩,⟨Z1888,Z5464,Z1888,Z1888⟩,⟨(R u57 Z2947 57),Z6396,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4440 u32 32) u109 109),(R Z7541 u104 104),(R u7 Z304 7)⟩,⟨Z1118,(R Z5069 u117 117),Z1118,Z1118⟩,⟨Z2136,(R Z5618 u32 32),Z2136,Z2136⟩,⟨Z3319,(R Z6688 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z485,(R (R Z4757 u12 12) u76 76),(R Z7779 u95 95),Z485⟩,⟨Z1288,(R Z5209 u32 32),Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),Z5814,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3581,(R Z6848 u95 95),Z3581,Z3581⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4850 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z5334 u114 114),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u115 Z2655 115),Z6106,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3831,Z6965,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4123,(R Z7273 u104 104),(R u65 Z67 65)⟩,⟨Z977,(R Z4973 u114 114),Z977,Z977⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5486 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z6464 u21 21),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4566 u114 114),(R Z7601 u95 95),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),Z5095,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,(R (R Z5647 u32 32) u117 117),Z2187,Z2187⟩,⟨Z3375,Z6740,Z3375,Z3375⟩⟩,⟨⟨Z538,(R (R (R Z4776 u12 12) u76 76) u109 109),Z7813,Z538⟩,⟨(R u28 Z1344 28),(R (R Z5239 u32 32) u109 109),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u63 Z2417 63),(R (R Z5857 u114 114) u117 117),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3649,Z6866,Z3649,Z3649⟩⟩,⟨⟨(R Z782 u32 32),(R (R (R Z4872 u12 12) u76 76) u117 117),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1712,(R Z5367 u114 114),Z1712,Z1712⟩,⟨Z2681,Z6192,Z2681,Z2681⟩,⟨Z3874,(R Z7017 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z179,(R Z4231 u114 114),(R Z7337 u21 21),Z179⟩,⟨Z1003,Z5010,Z1003,Z1003⟩,⟨(R u7 Z1987 7),(R (R Z5517 u32 32) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z6528,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4652 u114 114),(R Z7637 u21 21),(R u7 Z343 7)⟩,⟨Z1219,(R Z5142 u114 114),Z1219,Z1219⟩,⟨Z2236,(R Z5753 u109 109),Z2236,Z2236⟩,⟨Z3430,Z6793,Z3430,Z3430⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4796 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1396 28),Z5275,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5988,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3719,(R Z6892 u95 95),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1802,(R Z5390 u109 109),Z1802,Z1802⟩,⟨(R u126 Z2813 126),Z6252,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z3982 u12 12) u76 76),Z7087,(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4023 u12 12) u76 76),Z7173,(R u65 Z21 65)⟩,⟨Z895,(R Z4931 u114 114),Z895,Z895⟩,⟨(R u36 Z1834 36),(R Z5433 u32 32),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2908,Z6338,Z2908,Z2908⟩⟩,⟨⟨Z284,(R Z4319 u32 32),(R Z7492 u95 95),Z284⟩,⟨Z1087,(R Z5045 u114 114),Z1087,Z1087⟩,⟨(R u36 Z2047 36),(R (R Z5602 u32 32) u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 Z3198 126),(R Z6636 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4742 u12 12) u76 76),(R Z7707 u104 104),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z5190,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2280,(R Z5789 u109 109),Z2280,Z2280⟩,⟨Z3533,(R Z6821 u21 21),Z3533,Z3533⟩⟩,⟨⟨Z693,(R (R Z4823 u12 12) u76 76),Z693,Z693⟩,⟨(R u62 Z1507 62),Z5316,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2585 u54 54),Z6052,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3801,Z6929,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4077,(R Z7232 u21 21),(R u1 Z38 1)⟩,⟨(R Z943 u51 51),(R Z4953 u32 32),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R Z1919 u109 109),(R Z5469 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2951 121),(R Z6416 u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4455 u32 32) u117 117),(R Z7558 u104 104),(R u7 Z314 7)⟩,⟨(R Z1126 u94 94),(R Z5075 u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2159 u46 46),(R Z5623 u32 32),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3326,Z6706,Z3326,Z3326⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4761 u12 12) u76 76),(R (R Z7789 u95 95) u104 104),(R Z489 u76 76)⟩,⟨Z1294,Z5215,Z1294,Z1294⟩,⟨(R u126 Z2388 126),(R Z5821 u109 109),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3594,(R Z6852 u95 95),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4856 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5341 u32 32),Z1659,Z1659⟩,⟨(R u115 Z2659 115),Z6120,(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3839,(R Z6976 u21 21),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4168 u114 114),(R Z7284 u104 104),(R u65 Z71 65)⟩,⟨(R u28 Z981 28),(R Z4980 u32 32),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1960,Z5492,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6472 u21 21),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4584,(R Z7607 u104 104),(R u71 Z331 71)⟩,⟨(R Z1177 u95 95),Z5108,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2204,Z5715,Z2204,Z2204⟩,⟨Z3384,Z6751,Z3384,Z3384⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4781 u12 12) u76 76),Z7828,(R Z544 u76 76)⟩,⟨(R u28 Z1350 28),(R Z5244 u32 32),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2449 u109 109),Z5894,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3658,(R Z6875 u104 104),Z3658,Z3658⟩⟩,⟨⟨Z794,(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114),Z794,Z794⟩,⟨(R u36 Z1726 36),Z5373,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2686 36),(R Z6213 u104 104),(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3878,Z7026,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4244,(R Z7368 u95 95),(R (R Z191 u76 76) u100 100)⟩,⟨Z1012,(R Z5017 u117 117),Z1012,Z1012⟩,⟨(R u7 Z1995 7),Z5540,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u115 Z3058 115) 121),(R Z6580 u95 95),(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4679 u114 114) u117 117),(R (R Z7658 u21 21) u95 95),(R u71 Z363 71)⟩,⟨Z1223,(R Z5149 u109 109),Z1223,Z1223⟩,⟨Z2240,Z5759,Z2240,Z2240⟩,⟨Z3446,Z6800,Z3446,Z3446⟩⟩,⟨⟨Z652,(R (R Z4802 u12 12) u76 76),Z652,Z652⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5283,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2493,Z6008,Z2493,Z2493⟩,⟨Z3737,(R Z6896 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z845 65),Z4907,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u100 100),(R Z5395 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2827 63),Z6272,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R (R Z3990 u12 12) u76 76),Z7101,(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4000 u12 12) u32 32) u76 76),Z7146,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4914,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1823 36),(R (R Z5404 u114 114) u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u115 Z2857 115),Z6292,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4271,Z7405,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1020 u92 92),(R Z5029 u109 109),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2019 71),(R (R Z5562 u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u28 Z3091 28),(R Z6588 u95 95),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4712 u117 117),(R (R Z7668 u21 21) u104 104),(R u1 Z389 1)⟩,⟨Z1228,Z5162,Z1228,Z1228⟩,⟨Z2245,(R Z5766 u109 109),Z2245,Z2245⟩,⟨Z3469,(R Z6806 u21 21),Z3469,Z3469⟩⟩,⟨⟨Z658,(R (R (R Z4807 u12 12) u76 76) u114 114),Z658,Z658⟩,⟨Z1450,(R Z5290 u109 109),Z1450,Z1450⟩,⟨(R (R Z2506 u104 104) u128 128),Z6020,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3759,Z6901,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4028 u12 12) u76 76) u114 114),Z7185,(R u65 Z27 65)⟩,⟨(R Z912 u114 114),Z4938,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1839 36),(R Z5440 u32 32),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6356 u21 21),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z293,(R Z4348 u114 114),(R Z7506 u21 21),Z293⟩,⟨(R Z1102 u54 54),Z5059,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2102 57),(R (R Z5609 u32 32) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u63 Z3229 63),(R Z6656 u104 104),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4748 u12 12) u76 76),(R Z7769 u95 95),(R Z461 u12 12)⟩,⟨(R u121 Z1270 121),Z5198,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5798 u117 117),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3548,Z6831,Z3548,Z3548⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z4830 u12 12) u32 32) u76 76) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1520 62),(R Z5321 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u115 Z2645 115),Z6076,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3809,Z6951,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R Z7262 u95 95),(R u1 Z43 1)⟩,⟨Z970,(R Z4962 u117 117),Z970,Z970⟩,⟨Z1924,(R Z5475 u114 114),Z1924,Z1924⟩,⟨(R u121 Z2956 121),(R Z6432 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4530 u114 114),(R Z7576 u21 21),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5081,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,(R (R Z5630 u32 32) u109 109),Z2173,Z2173⟩,⟨Z3351,(R Z6719 u21 21),Z3351,Z3351⟩⟩,⟨⟨Z509,(R (R Z4768 u12 12) u76 76),(R Z7798 u104 104),Z509⟩,⟨Z1313,(R Z5229 u114 114),Z1313,Z1313⟩,⟨(R Z2396 u109 109),(R (R Z5833 u109 109) u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3609,Z6857,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R (R Z5346 u32 32) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u115 Z2664 115),Z6148,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3860,(R Z6987 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4211,(R Z7298 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z987 28),(R (R Z4985 u32 32) u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1974 u104 104),(R Z5504 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6492 u21 21),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4627 u109 109) u114 114),Z7614,(R u7 Z336 7)⟩,⟨(R Z1206 u32 32),(R (R Z5119 u32 32) u109 109),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2219,(R Z5732 u114 114),Z2219,Z2219⟩,⟨Z3415,(R Z6759 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z615,(R (R Z4788 u12 12) u76 76),Z615,Z615⟩,⟨Z1381,Z5261,Z1381,Z1381⟩,⟨Z2454,Z5964,Z2454,Z2454⟩,⟨Z3707,Z6884,Z3707,Z3707⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5379,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6228,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3883,Z7055,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4012 u12 12) u76 76),Z7151,(R u1 Z14 1)⟩,⟨Z875,Z4919,Z875,Z875⟩,⟨(R u36 Z1827 36),(R Z5413 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2885,Z6308,Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4292 u114 114),(R Z7459 u95 95),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R Z5034 u109 109),Z1054,Z1054⟩,⟨(R Z2024 u104 104),(R Z5574 u114 114),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6604,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4733 u12 12) u76 76),(R (R Z7678 u21 21) u104 104),(R u65 Z418 65)⟩,⟨Z1232,(R Z5170 u109 109),Z1232,Z1232⟩,⟨(R u36 Z2253 36),Z5772,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3473,Z6811,Z3473,Z3473⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4813 u12 12) u32 32) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1470 u61 61),Z5296,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6030,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3763,Z6919,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4042 u12 12) u76 76),Z7213,(R u65 Z31 65)⟩,⟨(R Z916 u114 114),(R Z4944 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1877,(R Z5456 u109 109),Z1877,Z1877⟩,⟨(R u57 Z2940 57),Z6376,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z297,(R Z4406 u117 117),Z7519,Z297⟩,⟨Z1108,(R Z5065 u109 109),Z1108,Z1108⟩,⟨(R u121 Z2123 121),(R Z5614 u32 32),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6672,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4753 u12 12) u76 76),(R Z7774 u95 95),Z476⟩,⟨(R u121 Z1277 121),(R Z5204 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,(R Z5804 u114 114),Z2313,Z2313⟩,⟨Z3568,Z6835,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4835 u12 12) u32 32) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1569 63),Z5330,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u115 Z2649 115),Z6093,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3828,Z6956,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4107 u117 117),(R Z7267 u104 104),(R u65 Z64 65)⟩,⟨Z974,Z4970,Z974,Z974⟩,⟨Z1937,(R (R Z5482 u109 109) u114 114),Z1937,Z1937⟩,⟨(R u121 Z2960 121),Z6448,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4543,Z7586,(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z5089 u32 32),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,(R (R (R Z5639 u32 32) u114 114) u117 117),Z2183,Z2183⟩,⟨Z3357,(R Z6726 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z519,(R (R Z4773 u12 12) u76 76),(R Z7809 u104 104),Z519⟩,⟨(R Z1339 u94 94),(R Z5236 u32 32),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 Z2407 63),(R Z5841 u114 114),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3644,Z6861,Z3644,Z3644⟩⟩,⟨⟨Z758,(R (R (R Z4868 u12 12) u76 76) u109 109),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5363,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u36 Z2678 36),Z6182,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3866,(R Z7011 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,(R Z4223 u109 109),(R Z7327 u104 104),Z141⟩,⟨Z999,(R Z5006 u114 114),Z999,Z999⟩,⟨(R u7 Z1981 7),(R (R Z5513 u32 32) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z6514 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4642 u109 109),(R Z7625 u104 104),(R u7 Z340 7)⟩,⟨Z1213,Z5138,Z1213,Z1213⟩,⟨Z2224,(R Z5741 u114 114),Z2224,Z2224⟩,⟨Z3425,Z6765,Z3425,Z3425⟩⟩,⟨⟨Z628,(R (R Z4792 u12 12) u76 76),Z628,Z628⟩,⟨(R Z1391 u92 92),(R Z5269 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2472,Z5977,Z2472,Z2472⟩,⟨Z3713,Z6888,Z3713,Z3713⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4891 u12 12) u76 76) u114 114),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5386 u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z6244,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7073 u95 95),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4020 u12 12) u76 76) u109 109),(R Z7164 u104 104),(R u1 Z18 1)⟩,⟨Z882,Z4927,Z882,Z882⟩,⟨(R u36 Z1831 36),(R Z5423 u109 109),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6330 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z268,Z4305,Z7483,Z268⟩,⟨(R Z1074 u117 117),Z5040,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u36 Z2041 36),(R Z5599 u32 32),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 Z3190 62),Z6620,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4737 u12 12) u76 76),(R (R Z7700 u95 95) u104 104),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5180 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2269,(R Z5783 u117 117),Z2269,Z2269⟩,⟨Z3505,Z6815,Z3505,Z3505⟩⟩,⟨⟨Z683,(R (R Z4819 u12 12) u76 76),Z683,Z683⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5308 u117 117),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2576,Z6044,Z2576,Z2576⟩,⟨Z3780,Z6925,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,Z4057,Z7223,Z35⟩,⟨(R Z940 u51 51),Z4949,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1893,(R Z5465 u109 109),Z1893,Z1893⟩,⟨(R (R u57 Z2948 57) u61 61),Z6400,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4445 u32 32) u114 114),Z7543,(R u7 Z305 7)⟩,⟨Z1121,Z5071,Z1121,Z1121⟩,⟨Z2145,(R (R Z5619 u32 32) u114 114),Z2145,Z2145⟩,⟨Z3321,Z6690,Z3321,Z3321⟩⟩,⟨⟨Z486,(R (R Z4758 u12 12) u76 76),(R Z7781 u95 95),Z486⟩,⟨(R u28 Z1289 28),Z5212,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5817 u109 109) u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3585,(R Z6849 u95 95),Z3585,Z3585⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4852 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z5336 u117 117),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u115 Z2656 115),Z6108,(R u115 Z2656 115),(R u115 Z2656 115)⟩,⟨Z3833,Z6969,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4127,Z7274,(R u65 Z68 65)⟩,⟨(R u28 Z978 28),(R Z4975 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5488 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R Z6468 u21 21),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4567 u114 114),(R Z7602 u95 95),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z5098 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,(R (R Z5648 u32 32) u117 117),Z2188,Z2188⟩,⟨Z3376,Z6741,Z3376,Z3376⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4777 u12 12) u76 76),(R Z7823 u104 104),(R Z540 u76 76)⟩,⟨(R u28 Z1346 28),(R Z5240 u32 32),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2432,(R (R Z5858 u114 114) u117 117),Z2432,Z2432⟩,⟨Z3651,Z6867,Z3651,Z3651⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z4873 u12 12) u76 76),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1720,(R Z5369 u117 117),Z1720,Z1720⟩,⟨(R u36 Z2682 36),(R Z6200 u95 95),(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3875,(R Z7022 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4239 u117 117),Z7347,(R Z188 u76 76)⟩,⟨Z1006,(R Z5013 u109 109),Z1006,Z1006⟩,⟨(R u7 Z1990 7),(R Z5518 u32 32),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6532,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4659 u117 117),(R Z7639 u21 21),(R u7 Z344 7)⟩,⟨Z1220,Z5145,Z1220,Z1220⟩,⟨Z2237,Z5754,Z2237,Z2237⟩,⟨Z3441,(R Z6794 u21 21),Z3441,Z3441⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4797 u12 12) u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1398 28),(R Z5277 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2479 u64 64),(R Z5996 u95 95),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3722,Z6893,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4901 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u115 Z1803 115),(R (R Z5391 u109 109) u114 114),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u126 Z2818 126),(R Z6260 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z3984 u12 12) u76 76),Z7088,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4024 u12 12) u76 76),(R Z7176 u21 21),(R u65 Z22 65)⟩,⟨Z901,(R Z4933 u117 117),Z901,Z901⟩,⟨(R u36 Z1835 36),(R Z5434 u32 32),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2911,Z6340,Z2911,Z2911⟩⟩,⟨⟨Z287,(R Z4320 u32 32),Z7493,Z287⟩,⟨Z1088,(R Z5051 u117 117),Z1088,Z1088⟩,⟨Z2083,(R (R Z5604 u32 32) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3205 126),Z6640,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,(R (R (R Z4743 u12 12) u76 76) u109 109),(R Z7713 u104 104),Z440⟩,⟨(R u57 Z1250 57),Z5193,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2289 u100 100),(R (R Z5790 u109 109) u114 114),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3534,(R Z6823 u21 21),Z3534,Z3534⟩⟩,⟨⟨Z696,(R (R Z4824 u12 12) u76 76),Z696,Z696⟩,⟨(R u62 Z1509 62),Z5317,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2586 u54 54),(R Z6056 u21 21),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3803,Z6931,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4079,(R (R Z7233 u21 21) u104 104),(R u1 Z39 1)⟩,⟨(R u115 Z947 115),Z4955,(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R Z1920 u117 117),Z5470,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),Z6424,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4514,Z7562,(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),Z5077,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2161 u46 46),(R (R Z5625 u32 32) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3331,Z6708,Z3331,Z3331⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4762 u12 12) u76 76) u114 114),(R (R Z7790 u95 95) u104 104),(R Z490 u76 76)⟩,⟨(R u28 Z1299 28),(R Z5216 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u126 Z2390 126),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3595,(R Z6853 u95 95),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4857 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5342 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u115 Z2660 115),(R Z6124 u21 21),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3840,(R (R Z6977 u21 21) u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4189,(R Z7285 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R Z4981 u32 32),Z982,Z982⟩,⟨Z1969,(R (R Z5495 u114 114) u117 117),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6476 u21 21) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4592 u109 109),Z7608,(R u71 Z332 71)⟩,⟨Z1182,(R Z5111 u117 117),Z1182,Z1182⟩,⟨Z2207,(R Z5717 u109 109),Z2207,Z2207⟩,⟨Z3385,Z6753,Z3385,Z3385⟩⟩,⟨⟨Z599,(R (R Z4782 u12 12) u76 76),Z7830,Z599⟩,⟨Z1352,(R Z5245 u32 32),Z1352,Z1352⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5906 u21 21),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3663,(R Z6876 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z798,(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),Z798,Z798⟩,⟨Z1729,(R Z5374 u109 109),Z1729,Z1729⟩,⟨(R u115 Z2697 115),(R Z6214 u104 104),(R u115 Z2697 115),(R u115 Z2697 115)⟩,⟨Z3879,(R Z7029 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4248,Z7375,(R (R Z192 u76 76) u100 100)⟩,⟨Z1015,Z5018,Z1015,Z1015⟩,⟨(R u7 Z1996 7),(R Z5547 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u115 Z3059 115) 121),(R (R Z6581 u95 95) u104 104),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4683 u114 114),(R (R Z7659 u21 21) u95 95),(R u71 Z365 71)⟩,⟨Z1224,(R Z5151 u114 114),Z1224,Z1224⟩,⟨Z2241,(R Z5761 u109 109),Z2241,Z2241⟩,⟨Z3447,(R Z6801 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z653,(R (R Z4803 u12 12) u76 76),Z653,Z653⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z5285 u109 109),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6010 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3738,Z6897,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z847 65),(R Z4908 u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1819 36),(R Z5397 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2828,(R Z6276 u104 104),Z2828,Z2828⟩,⟨(R (R Z3992 u12 12) u76 76),Z7105,(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4006 u12 12) u76 76),(R Z7147 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4915 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1824 36),(R Z5405 u114 114),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u115 Z2858 115),Z6296,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4273,Z7417,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1021 u92 92),(R (R Z5030 u109 109) u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2021 71),(R Z5568 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3092 u64 64),(R Z6592 u95 95),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4715 u117 117),(R (R Z7673 u21 21) u104 104),(R u1 Z392 1)⟩,⟨Z1229,Z5163,Z1229,Z1229⟩,⟨(R u36 Z2247 36),(R Z5768 u114 114),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3470,Z6807,Z3470,Z3470⟩⟩,⟨⟨Z660,(R (R (R Z4809 u12 12) u76 76) u117 117),Z660,Z660⟩,⟨Z1453,(R Z5292 u114 114),Z1453,Z1453⟩,⟨Z2507,Z6021,Z2507,Z2507⟩,⟨Z3760,Z6909,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4035 u12 12) u76 76) u117 117),Z7202,(R u65 Z28 65)⟩,⟨(R Z913 u114 114),(R Z4939 u32 32),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1844 36),(R Z5441 u32 32),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6357,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z294,(R Z4356 u117 117),(R Z7508 u21 21),Z294⟩,⟨Z1103,(R Z5060 u32 32),Z1103,Z1103⟩,⟨(R u121 Z2112 121),(R Z5610 u32 32),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z3230 63),Z6660,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4749 u12 12) u76 76),(R (R Z7771 u95 95) u104 104),(R Z464 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5200 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5799,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3550,Z6832,Z3550,Z3550⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4831 u12 12) u32 32) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1521 u32 32),Z5324,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u115 Z2646 115),Z6080,(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3823,Z6952,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4092 u109 109),(R Z7263 u95 95),(R u1 Z44 1)⟩,⟨Z971,Z4963,Z971,Z971⟩,⟨Z1925,Z5478,Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z6438,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4531 u114 114),(R Z7579 u95 95),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5082 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2175,(R (R Z5632 u32 32) u114 114),Z2175,Z2175⟩,⟨Z3352,(R Z6722 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4769 u12 12) u76 76),Z7799,(R Z514 u12 12)⟩,⟨Z1322,(R Z5231 u117 117),Z1322,Z1322⟩,⟨Z2401,(R Z5835 u109 109),Z2401,Z2401⟩,⟨Z3611,(R Z6858 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R (R Z5348 u32 32) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u115 Z2665 115),Z6172,(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3861,(R Z7003 u95 95),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4212,(R Z7308 u21 21),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z988 28),(R (R Z4987 u32 32) u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1975,Z5506,Z1975,Z1975⟩,⟨Z3018,(R Z6500 u95 95),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4635 u109 109) u117 117),(R Z7618 u104 104),(R u7 Z337 7)⟩,⟨(R Z1207 u32 32),(R Z5120 u32 32),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2220,Z5736,Z2220,Z2220⟩,⟨Z3417,Z6760,Z3417,Z3417⟩⟩,⟨⟨Z620,(R (R Z4789 u12 12) u76 76),Z620,Z620⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5264 u117 117),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2459,Z5968,Z2459,Z2459⟩,⟨Z3708,Z6885,Z3708,Z3708⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4886 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1760 u100 100),Z5380,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2731,Z6232,Z2731,Z2731⟩,⟨Z3884,(R Z7056 u21 21),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4014 u12 12) u76 76),(R Z7153 u104 104),(R u1 Z15 1)⟩,⟨Z877,Z4921,Z877,Z877⟩,⟨(R u36 Z1828 36),Z5415,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2888,(R Z6316 u95 95),Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4299 u117 117),(R Z7463 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R Z5036 u114 114),Z1070,Z1070⟩,⟨Z2033,(R Z5575 u114 114),Z2033,Z2033⟩,⟨(R Z3121 u92 92),Z6608,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4734 u12 12) u76 76),(R Z7683 u21 21),(R u65 Z421 65)⟩,⟨Z1233,(R Z5172 u114 114),Z1233,Z1233⟩,⟨Z2254,(R (R Z5775 u114 114) u117 117),Z2254,Z2254⟩,⟨Z3498,Z6812,Z3498,Z3498⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4815 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1472 u21 21) u61 61),(R (R Z5299 u114 114) u117 117),(R (R Z1472 u21 21) u61 61),(R (R Z1472 u21 21) u61 61)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6032,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3775,(R Z6920 u21 21),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4044 u12 12) u76 76),(R Z7215 u21 21),(R u65 Z32 65)⟩,⟨Z917,Z4945,Z917,Z917⟩,⟨Z1879,Z5457,Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z6380,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,(R Z4407 u117 117),Z7520,Z298⟩,⟨Z1114,Z5066,Z1114,Z1114⟩,⟨(R u121 Z2125 121),(R Z5615 u32 32),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6680 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4754 u12 12) u76 76),(R (R Z7777 u95 95) u104 104),Z483⟩,⟨(R u121 Z1279 121),Z5205,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5811 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3570,Z6836,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4836 u12 12) u32 32) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1574 u32 32),(R Z5332 u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u115 Z2651 115),Z6100,(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3829,Z6957,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4112,Z7268,(R u65 Z65 65)⟩,⟨(R u28 Z975 28),(R Z4971 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5484 u109 109) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z6452 u21 21),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4548,(R Z7598 u95 95),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5091,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2185,(R (R Z5640 u32 32) u114 114),Z2185,Z2185⟩,⟨Z3372,Z6727,Z3372,Z3372⟩⟩,⟨⟨Z531,(R (R Z4774 u12 12) u76 76),(R Z7810 u104 104),Z531⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5237 u32 32),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u63 Z2413 63),(R Z5848 u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3645,(R Z6864 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z4869 u12 12) u76 76),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1704 65),(R Z5365 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2679,Z6184,Z2679,Z2679⟩,⟨Z3868,Z7014,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4227,Z7329,(R u36 Z160 36)⟩,⟨Z1000,(R Z5008 u117 117),Z1000,Z1000⟩,⟨(R u7 Z1984 7),(R Z5514 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6516 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4644 u109 109),Z7627,(R u7 Z341 7)⟩,⟨Z1215,(R Z5140 u109 109),Z1215,Z1215⟩,⟨Z2225,(R Z5748 u117 117),Z2225,Z2225⟩,⟨Z3427,Z6773,Z3427,Z3427⟩⟩,⟨⟨Z631,(R (R (R Z4793 u12 12) u76 76) u114 114),Z631,Z631⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5273 u117 117),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5980,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3715,(R Z6889 u21 21),Z3715,Z3715⟩⟩,⟨⟨Z811,(R (R (R Z4892 u12 12) u76 76) u114 114),Z811,Z811⟩,⟨Z1765,Z5387,Z1765,Z1765⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R Z6245 u21 21),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,⟨(R (R Z3978 u12 12) u76 76),(R Z7077 u104 104),(R (R Z3978 u12 12) u76 76),(R (R Z3978 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4021 u12 12) u76 76),(R Z7165 u104 104),(R u65 Z19 65)⟩,⟨Z891,(R Z4929 u109 109),Z891,Z891⟩,⟨(R u36 Z1832 36),(R Z5427 u117 117),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6332 u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z269,Z4306,(R Z7489 u21 21),Z269⟩,⟨(R Z1075 u117 117),(R (R Z5043 u114 114) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u36 Z2042 36),(R (R Z5600 u32 32) u109 109),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6628,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4738 u12 12) u32 32) u76 76),(R Z7701 u95 95),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5181 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2271,(R Z5784 u117 117),Z2271,Z2271⟩,⟨Z3527,Z6816,Z3527,Z3527⟩⟩,⟨⟨Z689,(R (R (R Z4820 u12 12) u76 76) u114 114),Z689,Z689⟩,⟨(R (R Z1497 u94 94) u95 95),Z5310,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2581 u54 54),Z6045,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3782,Z6926,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4067,Z7224,(R u1 Z36 1)⟩,⟨(R Z941 u51 51),Z4950,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1897,Z5466,Z1897,Z1897⟩,⟨(R u121 Z2949 121),(R Z6404 u21 21),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4447 u32 32) u114 114),Z7544,(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),Z5073,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2151,(R (R Z5621 u32 32) u117 117),Z2151,Z2151⟩,⟨Z3323,Z6700,Z3323,Z3323⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4759 u12 12) u76 76),(R (R Z7787 u95 95) u104 104),(R Z487 u76 76)⟩,⟨(R u28 Z1290 28),Z5213,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2321 u61 61),(R (R Z5819 u109 109) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3589,(R Z6850 u95 95),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5337,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u115 Z2657 115),Z6112,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3835,(R Z6974 u21 21),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R Z7278 u104 104),(R u65 Z69 65)⟩,⟨(R u28 Z979 28),Z4976,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1955,(R Z5490 u117 117),Z1955,Z1955⟩,⟨Z2965,(R Z6469 u21 21),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z329 71),(R Z4575 u117 117),(R Z7603 u95 95),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z5105,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,(R Z5650 u32 32),Z2189,Z2189⟩,⟨Z3378,(R Z6743 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4778 u12 12) u76 76) u114 114),(R Z7825 u104 104),(R Z541 u76 76)⟩,⟨(R u28 Z1347 28),(R (R Z5241 u32 32) u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2434,(R Z5860 u114 114),Z2434,Z2434⟩,⟨Z3653,(R Z6869 u104 104),Z3653,Z3653⟩⟩,⟨⟨Z787,(R (R Z4874 u12 12) u76 76),Z787,Z787⟩,⟨(R u36 Z1723 36),Z5370,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2683 36),Z6208,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3876,Z7024,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4240 u117 117),(R Z7364 u95 95),(R (R Z189 u76 76) u100 100)⟩,⟨Z1008,Z5014,Z1008,Z1008⟩,⟨(R u7 Z1992 7),(R Z5519 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R Z6572 u95 95),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4660 u117 117),(R (R Z7654 u21 21) u95 95),(R u71 Z361 71)⟩,⟨Z1221,Z5146,Z1221,Z1221⟩,⟨Z2238,(R Z5757 u117 117),Z2238,Z2238⟩,⟨Z3443,Z6798,Z3443,Z3443⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4799 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1403 28),Z5278,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6000,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3733,Z6894,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z840 65),Z4904,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u115 Z1805 115),(R (R Z5393 u109 109) u117 117),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6264,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨(R (R Z3986 u12 12) u76 76),Z7089,(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4025 u12 12) u76 76) u114 114),(R Z7179 u95 95),(R u65 Z23 65)⟩,⟨Z902,Z4934,Z902,Z902⟩,⟨(R u36 Z1836 36),(R (R Z5435 u32 32) u109 109),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2917,Z6344,Z2917,Z2917⟩⟩,⟨⟨Z289,Z4328,Z7495,Z289⟩,⟨Z1093,(R Z5052 u117 117),Z1093,Z1093⟩,⟨(R u57 Z2086 57),(R Z5605 u32 32),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),Z6644,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z450,(R (R Z4744 u12 12) u76 76),Z7714,Z450⟩,⟨(R u57 Z1251 57),Z5194,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5792 u109 109) u117 117),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3545,(R (R Z6824 u21 21) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4827 u12 12) u32 32) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u62 Z1510 62),Z5318,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u115 Z2642 115),Z6057,(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3805,(R Z6934 u21 21),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4080,(R Z7257 u95 95),(R u1 Z40 1)⟩,⟨(R u115 Z950 115),Z4956,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5471,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2953 121),Z6428,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4516,(R (R Z7569 u21 21) u95 95),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),Z5078,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2162 u46 46),(R (R (R Z5626 u32 32) u109 109) u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3335,Z6713,Z3335,Z3335⟩⟩,⟨⟨Z491,(R (R (R Z4764 u12 12) u76 76) u117 117),(R Z7791 u95 95),Z491⟩,⟨(R u28 Z1300 28),(R Z5218 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u126 Z2391 126),(R (R Z5825 u109 109) u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3596,(R Z6854 u95 95),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4859 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R Z5343 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2661 115),Z6128,(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3854,(R Z6978 u21 21),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4191,Z7287,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z984 28),(R Z4982 u32 32),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1971 u104 104),(R Z5496 u114 114),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6480 u21 21),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4595,Z7609,(R u71 Z333 71)⟩,⟨Z1195,Z5112,Z1195,Z1195⟩,⟨Z2209,Z5718,Z2209,Z2209⟩,⟨Z3386,(R Z6755 u95 95),Z3386,Z3386⟩⟩,⟨⟨Z603,(R (R Z4784 u12 12) u76 76),(R Z7843 u104 104),Z603⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨(R (R Z2451 u109 109) u127 127),Z5942,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3672,Z6878,Z3672,Z3672⟩⟩,⟨⟨Z800,(R (R (R Z4880 u12 12) u76 76) u109 109),Z800,Z800⟩,⟨Z1732,Z5375,Z1732,Z1732⟩,⟨(R u115 Z2699 115),(R Z6216 u104 104),(R u115 Z2699 115),(R u115 Z2699 115)⟩,⟨Z3880,Z7031,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4261 u32 32),Z7379,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1017 u92 92),Z5019,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1997 7),Z5549,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),(R (R Z6582 u95 95) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4684 u114 114),(R Z7661 u21 21),(R u71 Z366 71)⟩,⟨Z1225,(R Z5153 u117 117),Z1225,Z1225⟩,⟨Z2242,(R (R Z5762 u109 109) u114 114),Z2242,Z2242⟩,⟨Z3451,Z6803,Z3451,Z3451⟩⟩,⟨⟨Z654,(R (R Z4804 u12 12) u76 76),Z654,Z654⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R Z5286 u109 109) u114 114),(R (R u28 (R Z1419 u12 12) 28) u32 32),(R (R u28 (R Z1419 u12 12) 28) u32 32)⟩,⟨(R Z2503 u128 128),(R Z6012 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3739,Z6898,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z849 65),Z4910,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1820 36),(R Z5399 u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2829,Z6280,Z2829,Z2829⟩,⟨(R (R Z3994 u12 12) u76 76),(R Z7112 u21 21),(R (R Z3994 u12 12) u76 76),(R (R Z3994 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38161 ok38161)
