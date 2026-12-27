import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s28594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009265149542484) (lf 57349) (lf 57349)) (node (lf 10847144907794660253702) (lf 7896071256936496496698) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291233317385788735498) (lf 1130512369932877872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007219)) (node (node (lf 1400971) (lf 8264952078723155656732) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 9150593979034708475980) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 8191120055436793167880) (lf 48933972254741) (lf 48933972254741)) (lf 3211529)) (node (node (lf 1220629) (lf 810740299017388072) (lf 1220629) (lf 1220629)) (node (lf 104465551376534) (lf 9150666047623862812768) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101304989) (lf 7969876236634862157862) (lf 15101304989) (lf 15101304989)) (lf 3227975)) (node (node (lf 120956816408724) (lf 963864884297777196) (lf 120956816408724) (lf 120956816408724)) (node (lf 5033746499) (lf 1130496975025029142) (lf 5033746499) (lf 5033746499)) (lf 925799) (lf 3441023))) (node (node (node (lf 1335435) (lf 136348770959450) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 1080966172667232314) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301387) (lf 1130522266879852612) (lf 121510062301387) (lf 121510062301387)) (lf 958517)) (node (node (lf 7526974222789667537028) (lf 864776897476165660) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 1008922871475208276) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 8781650052977196253192) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 7822230220957683957892) (lf 7822338313941447966760) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576050203) (lf 138003608412254) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 8191291225207982391364) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 12819095707) (lf 1035922479409578028) (lf 12819095707) (lf 12819095707)) (node (lf 6778626117) (lf 1130512368456482842) (lf 6778626117) (lf 6778626117)) (lf 58830516477995) (lf 963862688562855976))) (node (node (node (lf 9463472261) (lf 136348770959460) (lf 9463472261) (lf 9463472261)) (node (lf 96768366002312) (lf 8265096213702441074752) (lf 96768366002312) (lf 96768366002312)) (node (lf 5302214727) (lf 1103512765488545886) (lf 5302214727) (lf 5302214727)) (lf 991321)) (node (node (lf 1140957193) (lf 85768618590236) (lf 1140957193) (lf 1140957193)) (node (lf 864788446778294416) (lf 1008923971389489238) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9076770979996205891734) (lf 7305649324896429572116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162407)) (node (node (lf 10067542152) (lf 9150593959243499175976) (lf 10067542152) (lf 10067542152)) (node (lf 4094124077) (lf 1130534357481406472) (lf 4094124077) (lf 4094124077)) (lf 123709958062288) (lf 3391845)) (node (node (lf 11208532131) (lf 918833287144243252) (lf 11208532131) (lf 11208532131)) (node (lf 117661100425350) (lf 138004682096672) (lf 117661100425350) (lf 117661100425350)) (lf 7449960495) (lf 1116987274916986924))) (node (node (node (lf 1237127) (lf 756690506016423964) (lf 1237127) (lf 1237127)) (node (lf 837764100167843978) (lf 1008911876761583680) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131956429430988) (lf 6125012661583527231496) (lf 131956429430988) (lf 131956429430988)) (lf 210014640652382)) (node (node (lf 936845489248239752) (lf 1116978477548781596) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4094074931) (lf 7114358874) (lf 4094074931) (lf 4094074931)) (node (lf 136904298930391) (lf 7969786158045244817434) (lf 136904298930391) (lf 136904298930391)) (lf 3424565)) (node (node (lf 102814874558611) (lf 9150395803058917769260) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565935583390) (lf 1130485979774369812) (lf 105565935583390) (lf 105565935583390)) (lf 127008828350631) (lf 3424627)) (node (node (lf 95119098552483) (lf 1116991671688183860) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973254153) (lf 1130514568285077542) (lf 5973254153) (lf 5973254153)) (lf 1085498367919390896) (lf 102263641948218)))) (node (node (node (node (lf 548883) (lf 1035945568885194763) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 8855301948771138011194) (lf 15503532199) (lf 15503532199)) (node (lf 13624688778) (lf 1130525564072607792) (lf 13624688778) (lf 13624688778)) (lf 2023603)) (node (node (lf 42334217805837) (lf 9150395794262824747036) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 8855473095452583051340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486509076) (lf 7453367386077380771848) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3178765)) (node (node (lf 10537312403) (lf 837761896379007016) (lf 10537312403) (lf 10537312403)) (node (lf 135252682260630) (lf 136347495776356) (lf 135252682260630) (lf 135252682260630)) (node (lf 1826911) (lf 7453340383171314171946) (lf 1826911) (lf 1826911)) (lf 3195211)) (node (node (lf 1302559) (lf 1035922479141044268) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 1130512368188047382) (lf 13624713411) (lf 13624713411)) (lf 8121098341) (lf 126452897726475))) (node (node (node (lf 1597603) (lf 1117015860944044039) (lf 1597603) (lf 1597603)) (node (lf 2751766537) (lf 102261695742010) (lf 2751766537) (lf 2751766537)) (node (lf 114912724033677) (lf 1130517868967493702) (lf 114912724033677) (lf 114912724033677)) (lf 2023543)) (node (node (lf 139271) (lf 8486421093999130017820) (lf 139271) (lf 139271)) (node (lf 91882494582086001678942224) (lf 1035944469373681748) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 855760899175350284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195163)) (node (node (lf 1252047977422446598) (lf 954855487093506088) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 11584834534455803985946) (lf 1130488177992351752) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287299617) (lf 8781587036667273412678) (lf 53332287299617) (lf 53332287299617)) (lf 3359067)) (node (node (lf 14966841503) (lf 9150666019036560490540) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 1130525562596212762) (lf 117111747289283) (lf 117111747289283)) (lf 1630361895557480490) (lf 92366090600455))) (node (node (node (lf 10000375941) (lf 1117019159478976523) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 8855392024062220468288) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 7305541231908302716936) (lf 7449731143) (lf 7449731143)) (lf 16712106200)) (node (node (lf 2214731785) (lf 1116978477548650524) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 1080981565830103126) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 8191291198819703324692) (lf 53332287348821) (lf 53332287348821)) (lf 3309863)) (node (node (lf 14496743560) (lf 8855473075661373751336) (lf 14496743560) (lf 14496743560)) (node (lf 4362575901) (lf 137998104789004) (lf 4362575901) (lf 4362575901)) (lf 7181492323) (lf 3539301)) (node (node (lf 11476983971) (lf 954862083760619572) (lf 11476983971) (lf 11476983971)) (node (lf 5436399685) (lf 1130507971080994852) (lf 5436399685) (lf 5436399685)) (lf 1958118) (lf 1035926879402246196))) (node (node (node (lf 2751537157) (lf 6641602571436743295004) (lf 2751537157) (lf 2751537157)) (node (lf 26941055131661) (lf 1080969471202197568) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 7453178234893030866952) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 1812127763) (lf 7084324435803647606824) (lf 1812127763) (lf 1812127763)) (node (lf 4094074901) (lf 1080990361923141722) (lf 4094074901) (lf 4094074901)) (node (lf 15101272277) (lf 936856480001851424) (lf 15101272277) (lf 15101272277)) (lf 3227961)) (node (node (lf 837755303000948874) (lf 837764095804915756) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362592289) (lf 1130494775867523092) (lf 4362592289) (lf 4362592289)) (lf 135805189808295) (lf 3187075)) (node (node (lf 95119098552453) (lf 9150593965840568942644) (lf 95119098552453) (lf 95119098552453)) (node (lf 663561) (lf 1130534359494672422) (lf 663561) (lf 663561)) (lf 958563) (lf 1116994971498381370)))) (node (node (node (node (lf 1138821) (lf 123154631229530) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 918836585679126586) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 1130514569895690302) (lf 42336231399437) (lf 42336231399437)) (lf 1859795)) (node (node (lf 95118293082253) (lf 837755298638151708) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 8265105231896812109908) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 7453376393276635529224) (lf 121510330671253) (lf 121510330671253)) (lf 3211535)) (node (node (lf 10537312389) (lf 7822284270745919422504) (lf 10537312389) (lf 10537312389)) (node (lf 8120606761) (lf 1117024657037197418) (lf 8120606761) (lf 8120606761)) (node (lf 6376087639) (lf 7969876242132420296752) (lf 6376087639) (lf 6376087639)) (lf 3440973)) (node (node (lf 6375612447) (lf 1008900881242652716) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1130534358420930582) (lf 14161600707) (lf 14161600707)) (lf 8120999977) (lf 85771235917852))) (node (node (node (lf 1409359877) (lf 126450683117579) (lf 1409359877) (lf 1409359877)) (node (lf 335881) (lf 8855473085556978401338) (lf 335881) (lf 335881)) (node (lf 8707800064226900869260) (lf 1130517869235929162) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986798679)) (node (node (lf 647215) (lf 8265096193911231774748) (lf 647215) (lf 647215)) (node (lf 132503030833321) (lf 1035944469642133588) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881943) (lf 7674737324360576057356) (lf 122610110881943) (lf 122610110881943)) (lf 3391773)) (node (node (lf 1302679) (lf 963862686348263464) (lf 1302679) (lf 1302679)) (node (lf 102816351084699) (lf 1130496974085505032) (lf 102816351084699) (lf 102816351084699)) (lf 12986944728738332016672) (lf 3490139)) (node (node (lf 10625756950164884652048) (lf 7527136372163099492404) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 112163408068740) (lf 138000118136864) (lf 112163408068740) (lf 112163408068740)) (lf 131957301805228) (lf 1116985075893731368))) (node (node (node (lf 13221666949) (lf 136348770959466) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 963875880487796800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7583965261) (lf 5682272789415183171592) (lf 7583965261) (lf 7583965261)) (lf 2056413)) (node (node (lf 5436088337) (lf 9150593952646429409308) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 1080981565830152278) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 8191093041535610290198) (lf 66526963769431) (lf 66526963769431)) (lf 3375405)) (node (node (lf 50031738724379) (lf 9150666016837537234984) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1130500272888872972) (lf 1564735) (lf 1564735)) (lf 6778806341) (lf 3457387)) (node (node (lf 1351717) (lf 963869283015376948) (lf 1351717) (lf 1351717)) (node (lf 663623) (lf 1130517866685792292) (lf 663623) (lf 663623)) (lf 7583965233) (lf 864793387331960839))) (node (node (node (lf 756683911430455428) (lf 774704903854850076) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068316686594672508964) (lf 9150620994035402981440) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14430150867) (lf 6494001586253917896712) (lf 14430150867) (lf 14430150867)) (lf 3227907)) (node (node (lf 10403094675) (lf 8486276985408123666472) (lf 10403094675) (lf 10403094675)) (node (lf 134152566751396) (lf 1117024657037197402) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232909840411) (lf 972886377069330464) (lf 52232909840411) (lf 52232909840411)) (lf 3391803)) (node (node (lf 18143888236557) (lf 9150449846254446313516) (lf 18143888236557) (lf 18143888236557)) (node (lf 11806208975238779502624) (lf 1130512368053829652) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1108012517094375590) (lf 3416479)) (node (node (lf 774711505958748292) (lf 1116991671688265780) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829174317131) (lf 1130512369530224682) (lf 58829174317131) (lf 58829174317131)) (lf 811091) (lf 1035933474257109003)))) (node (node (node (node (lf 1138823) (lf 126453166162010) (lf 1138823) (lf 1138823)) (node (lf 2751782921) (lf 9150548933142830039098) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920104460) (lf 1130534361105285182) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2007157)) (node (node (lf 112710479093893) (lf 7822284264148849655836) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 116554944168020) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 7674755336560062316552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773)) (node (node (lf 14295408773) (lf 864783494143279144) (lf 14295408773) (lf 14295408773)) (node (lf 1405189058732654632) (lf 137999716098084) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 15034212566) (lf 8191291214212866113584) (lf 15034212566) (lf 15034212566)) (lf 3375445)) (node (node (lf 4228112407) (lf 1035922479141126188) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 1130496975293464602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 925737) (lf 1116978478555529244))) (node (node (node (lf 2483134469) (lf 131950724382820) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 9150666026733141884986) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465227) (lf 1130525566220091472) (lf 5436465227) (lf 5436465227)) (lf 16577781975)) (node (node (lf 1302667) (lf 9150539909450900865052) (lf 1302667) (lf 1302667)) (node (lf 106114751733905) (lf 9150666041026793046100) (lf 106114751733905) (lf 106114751733905)) (node (lf 122609976533143) (lf 855765297221861396) (lf 122609976533143) (lf 122609976533143)) (lf 3211553)) (node (node (lf 10134659209) (lf 92366091010088) (lf 10134659209) (lf 10134659209)) (node (lf 1126002723126591642) (lf 1130512367248523272) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 123709890961617) (lf 3408225)) (node (node (lf 2885984291) (lf 864790091213045812) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 138001997414432) (lf 1630279) (lf 1630279)) (lf 7584211047) (lf 94567328858156))) (node (node (node (lf 188423) (lf 7084306414808068325404) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 105560230543424) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353741) (lf 7453160220494521352200) (lf 132506252353741) (lf 132506252353741)) (lf 7986864223)) (node (node (lf 14026940557) (lf 1116978477548732444) (lf 14026940557) (lf 14026940557)) (node (lf 1466515) (lf 123152416637018) (lf 1466515) (lf 1466515)) (node (lf 8120901717) (lf 8191246163922941165590) (lf 8120901717) (lf 8120901717)) (lf 3522861)) (node (node (lf 85232590831888008332066826) (lf 810742496966901804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 1130514566540247052) (lf 12953575611) (lf 12953575611)) (lf 1892455) (lf 3457393)) (node (node (lf 55528894308389) (lf 98962758123572) (lf 55528894308389) (lf 55528894308389)) (node (lf 581641) (lf 1130500274633703462) (lf 581641) (lf 581641)) (lf 132507191877809) (lf 1008908577555300359))) (node (node (node (lf 352267) (lf 7084360458003596869660) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 9150539935839179931724) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 7674593206973476683784) (lf 14430134419) (lf 14430134419)) (lf 3416479)) (node (node (lf 12013723795) (lf 7822230227550390878248) (lf 12013723795) (lf 12013723795)) (node (lf 12819259559) (lf 1117015860944076896) (lf 12819259559) (lf 12819259559)) (node (lf 1558297154224209946) (lf 7010528450110397169700) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244351)) (node (node (lf 10478020867438799962132) (lf 9150503889449974857772) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12953567408) (lf 1130488178931875862) (lf 12953567408) (lf 12953567408)) (lf 8121016421) (lf 3539325)) (node (node (lf 1368103) (lf 1116991671688314932) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 1130525563669954602) (lf 58829979607107) (lf 58829979607107)) (lf 2023669) (lf 1035940071326973963))))) (node (node (node (node (node (lf 155653) (lf 117656804606038) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 864793389076840506) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112163810721930) (lf 1130514568956166192) (lf 112163810721930) (lf 112163810721930)) (lf 2056439)) (node (node (lf 1663115) (lf 810733701544968220) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 1035940071327170636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063486623812) (lf 7453277314084833198088) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227913)) (node (node (lf 46732801122323) (lf 9150395800859894513704) (lf 46732801122323) (lf 46732801122323)) (node (lf 135252682358950) (lf 1080990361923141732) (lf 135252682358950) (lf 135252682358950)) (node (lf 14832804045) (lf 8191246172719034187814) (lf 14832804045) (lf 14832804045)) (lf 3260743)) (node (node (lf 120956816408716) (lf 8265105209906579554348) (lf 120956816408716) (lf 120956816408716)) (node (lf 5570650179) (lf 1130500273559961622) (lf 5570650179) (lf 5570650179)) (lf 991335) (lf 3473791))) (node (node (node (lf 1597579) (lf 123154362826848) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 1116994970223067194) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 1130525565414785092) (lf 114912724082829) (lf 114912724082829)) (lf 2040053)) (node (node (lf 7527046280383705464964) (lf 8855301932278463594524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 1008922871877861460) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 7010429357724455305228) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 1237015) (lf 918826689671823400) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 138004682154094) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018385) (lf 8191327254005001420868) (lf 53332690018385) (lf 53332690018385)) (lf 3359063)) (node (node (lf 14966579355) (lf 9150620983040286703660) (lf 14966579355) (lf 14966579355)) (node (lf 6778691653) (lf 1130514567479771162) (lf 6778691653) (lf 6778691653)) (lf 1630363545429098570) (lf 92368305602600))) (node (node (node (lf 10000343173) (lf 126450951569419) (lf 10000343173) (lf 10000343173)) (node (lf 96768365985928) (lf 954868680830386240) (lf 96768365985928) (lf 96768365985928)) (node (lf 6375989323) (lf 1130534363252768862) (lf 6375989323) (lf 6375989323)) (lf 136905708437720)) (node (node (lf 2214731789) (lf 1035913683048022044) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 9150593984532266614870) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798002144061472918) (lf 8191093040436098662420) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211559)) (node (node (lf 118757323341960) (lf 1035920280117870632) (lf 118757323341960) (lf 118757323341960)) (node (lf 4094124061) (lf 1130484879725854732) (lf 4094124061) (lf 4094124061)) (lf 123709823844560) (lf 3424613)) (node (node (lf 11476967587) (lf 9150503893848021368884) (lf 11476967587) (lf 11476967587)) (node (lf 126457193447558) (lf 1130494776941264932) (lf 126457193447558) (lf 126457193447558)) (lf 16108085478) (lf 864790088797028359))) (node (node (node (lf 1368199) (lf 756690506419077148) (lf 1368199) (lf 1368199)) (node (lf 102266058326154) (lf 9150593972437638709312) (lf 102266058326154) (lf 102266058326154)) (node (lf 123159329734800) (lf 6272586614173472079880) (lf 123159329734800) (lf 123159329734800)) (lf 210014640652350)) (node (node (lf 1204243) (lf 9150666010240467468316) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 131948912345178) (lf 3557187621) (lf 3557187621)) (node (lf 15101272279) (lf 7969876230037792391194) (lf 15101272279) (lf 15101272279)) (lf 3522869)) (node (node (lf 6862900449933387776138) (lf 7084387488397454164012) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 1130488178797658132) (lf 1581121) (lf 1581121)) (lf 135805726941383) (lf 3506547)) (node (node (lf 99517145063587) (lf 1008905279289163828) (lf 99517145063587) (lf 99517145063587)) (node (lf 565257) (lf 1130517866820010022) (lf 565257) (lf 565257)) (lf 132507124760752) (lf 102261695397899)))) (node (node (node (node (lf 548899) (lf 1080981567642140758) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 9150449853951027707962) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1130534360165761072) (lf 1679437) (lf 1679437)) (lf 2056419)) (node (node (lf 80999653353768227677749252) (lf 7084387479601361141788) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 9150621000632472748108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530437) (lf 7674728314962298044424) (lf 119311307530437) (lf 119311307530437)) (lf 3195149)) (node (node (lf 12147925139) (lf 837761896781660200) (lf 12147925139) (lf 12147925139)) (node (lf 1107989973884518550) (lf 1117024657037197412) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332690034775) (lf 8781505956480817807402) (lf 53332690034775) (lf 53332690034775)) (lf 3244363)) (node (node (lf 2214846491) (lf 94565114265644) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 1130514567211335702) (lf 14161584323) (lf 14161584323)) (lf 925797) (lf 774704907143184412))) (node (node (node (lf 7158066364012550996100) (lf 1117015861950873696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670217) (lf 1080966172667314234) (lf 3288670217) (lf 3288670217)) (node (lf 130306155323533) (lf 1130522267014070342) (lf 130306155323533) (lf 130306155323533)) (lf 991351)) (node (node (lf 253969) (lf 918820093004709916) (lf 253969) (lf 253969)) (node (lf 91882494649641645491191824) (lf 116555346903124) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215052822) (lf 882782497342226444) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244315)) (node (node (lf 10256777031044682629126) (lf 9150539916047970631720) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11584825526706189451290) (lf 137997836353544) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585320401457315920) (lf 8191327255104513048646) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835)) (node (node (lf 999903581552459926) (lf 837768493448773684) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 1130534358689366042) (lf 117111747289221) (lf 117111747289221)) (lf 16175177933) (lf 92368305733672))) (node (node (node (lf 11074117765) (lf 1117019160754192486) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 9150539929242110165056) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 7453115184498247565320) (lf 7449862223) (lf 7449862223)) (lf 2056379)) (node (node (lf 3288473609) (lf 1008892085149630492) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 1117010363385938006) (lf 3959840787) (lf 3959840787)) (node (lf 5973401685) (lf 8781587009179482718228) (lf 5973401685) (lf 5973401685)) (lf 3162411)) (node (node (lf 14496727176) (lf 9150620980841263448104) (lf 14496727176) (lf 14496727176)) (node (lf 4094074925) (lf 1130493675819008012) (lf 4094074925) (lf 4094074925)) (lf 15504007363) (lf 3359083)) (node (node (lf 12013887651) (lf 954862084163272756) (lf 12013887651) (lf 12013887651)) (node (lf 5973270597) (lf 1130511269615927332) (lf 5973270597) (lf 5973270597)) (lf 1974385) (lf 1035926877187244043))) (node (node (node (lf 9740061023700435124228) (lf 6862963500321660567580) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 1116998268758032448) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 8781343808202534502408) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 3422773267) (lf 7895981175048344272936) (lf 3422773267) (lf 3422773267)) (node (lf 3557072917) (lf 1117019159478976602) (lf 3557072917) (lf 3557072917)) (node (lf 16711885013) (lf 972885277557686304) (lf 16711885013) (lf 16711885013)) (lf 3277113)) (node (node (lf 837756402512576650) (lf 9150422824656682041388) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356162593) (lf 1130496974890811412) (lf 35738356162593) (lf 35738356162593)) (lf 1108016365720846534) (lf 3219847)) (node (node (lf 99517145063557) (lf 1035926877187637300) (lf 99517145063557) (lf 99517145063557)) (node (lf 729097) (lf 1130500274902138922) (lf 729097) (lf 729097)) (lf 974947) (lf 105562176782400)))) (node (node (node (node (lf 1204357) (lf 9328951386) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 9150503897146556252218) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 1130517868430622782) (lf 44535388872717) (lf 44535388872717)) (lf 1859763)) (node (node (lf 112710479126669) (lf 837755299711893532) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 963886875201421396) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 7674737322161552801800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244303)) (node (node (lf 12147990677) (lf 7896071247040891846696) (lf 12147990677) (lf 12147990677)) (node (lf 8120705065) (lf 137998105485324) (lf 8120705065) (lf 8120705065)) (node (lf 6376087631) (lf 7969885249331675054128) (lf 6376087631) (lf 6376087631)) (lf 3457357)) (node (node (lf 2080595991) (lf 8486511174787770613804) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 137999044313114) (lf 15235342531) (lf 15235342531)) (lf 827433) (lf 1035913683047514123))) (node (node (node (lf 2483101701) (lf 126453166162020) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 9150620990736868098106) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707854109071898132620) (lf 1130522267282505802) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16712130791)) (node (node (lf 81605370723245044590002182) (lf 954848889621086236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 9150621005030519259220) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415303) (lf 8191264172823892541452) (lf 135804250415303) (lf 135804250415303)) (lf 3440925)) (node (node (lf 14429708439) (lf 9150548923247225389096) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078634) (lf 1130500272620437512) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1585320401054597152) (lf 3277151)) (node (node (lf 10625756967207516225552) (lf 7822284277342989189172) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 116561454579844) (lf 138000520839200) (lf 116561454579844) (lf 116561454579844)) (lf 1957999) (lf 837764098019508268))) (node (node (node (lf 13221798021) (lf 1117024658043895920) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 9150548936441364922432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 675614713043927048) (lf 62128917192781) (lf 62128917192781)) (lf 2007277)) (node (node (lf 5436219409) (lf 1035913683048103964) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 1117010363385987158) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 7969786155846221561878) (lf 8120901719) (lf 8120901719)) (lf 3391789)) (node (node (lf 50031738740763) (lf 6862999537914772619308) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592315) (lf 1130507969470382092) (lf 4362592315) (lf 4362592315)) (lf 6778806309) (lf 3506539)) (node (node (lf 55528894275619) (lf 963869283418030132) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436399625) (lf 1130525563267301412) (lf 5436399625) (lf 5436399625)) (lf 1657386792661942320) (lf 918836583665713159))) (node (node (node (lf 1138699) (lf 774704904928591900) (lf 1138699) (lf 1138699)) (node (lf 11068316684945203691532) (lf 1080969471202246720) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14295916739) (lf 7231871349203642138632) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 12013707411) (lf 774711501998358568) (lf 12013707411) (lf 12013707411)) (node (lf 134152566751380) (lf 1035951066443448416) (lf 134152566751380) (lf 134152566751380)) (node (lf 50033349713947) (lf 999907975236206624) (lf 50033349713947) (lf 50033349713947)) (lf 3440955)) (node (node (lf 15944730714125) (lf 918828888695078956) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953567408) (lf 1130514567077117972) (lf 12953567408) (lf 12953567408)) (lf 1108016365720617126) (lf 3441021)) (node (node (lf 810740302977712260) (lf 1035926877456089140) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 50032947060803) (lf 1130514568553513002) (lf 50032947060803) (lf 50032947060803)) (lf 811059) (lf 1080969471201902599)))) (node (node (node (node (lf 1204359) (lf 7114276871) (lf 1204359) (lf 1204359)) (node (lf 335911) (lf 1008908577555562554) (lf 335911) (lf 335911)) (node (lf 1495237412451287052) (lf 1130512371275055172) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 991349)) (node (node (lf 112711552835717) (lf 864776896402423836) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 116555346821204) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 8191264170624869285896) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195157)) (node (node (lf 14295670933) (lf 864783494545932328) (lf 14295670933) (lf 14295670933)) (node (lf 34638710399003) (lf 138000118751274) (lf 34638710399003) (lf 34638710399003)) (node (lf 15034212510) (lf 8191327243009885143088) (lf 15034212510) (lf 15034212510)) (lf 3391829)) (node (node (lf 6375596055) (lf 94565114347564) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1130500273828397082) (lf 1613893) (lf 1613893)) (lf 991273) (lf 1116978478823964700))) (node (node (node (lf 4630618117) (lf 136347495727111) (lf 4630618117) (lf 4630618117)) (node (lf 792726454291169416) (lf 9150503900445091135552) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465223) (lf 1130534362313244752) (lf 5436465223) (lf 5436465223)) (lf 2023655)) (node (node (lf 1302663) (lf 963856089278496796) (lf 1302663) (lf 1302663)) (node (lf 132504104607913) (lf 117654455795798) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798002144061571270) (lf 936830091722489876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244321)) (node (node (lf 14563860629) (lf 1116985074618417192) (lf 14563860629) (lf 14563860629)) (node (lf 9224227823600260169882) (lf 1130514566271811592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1013431976714764496) (lf 3490145)) (node (node (lf 2886000675) (lf 8486367063997741006900) (lf 2886000675) (lf 2886000675)) (node (lf 6912925767) (lf 138002265882656) (lf 6912925767) (lf 6912925767)) (lf 7584211023) (lf 1035922479140667403))) (node (node (node (lf 319495) (lf 7527028272577902870556) (lf 319495) (lf 319495)) (node (lf 102266125508770) (lf 1080969471202115648) (lf 102266125508770) (lf 102266125508770)) (node (lf 123709085556881) (lf 7969669054559328321544) (lf 123709085556881) (lf 123709085556881)) (lf 7986864191)) (node (node (lf 11879456905) (lf 1035913683316555804) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 1080987063388209242) (lf 12550824099) (lf 12550824099)) (node (lf 8120967257) (lf 855768595756744730) (lf 8120967257) (lf 8120967257)) (lf 3178801)) (node (node (lf 85232590957989897477251082) (lf 8264952087519248678956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405471) (lf 1130517865075179532) (lf 106115691405471) (lf 106115691405471)) (lf 56631493189671) (lf 3482023)) (node (node (lf 55528894341157) (lf 1035926877187555380) (lf 55528894341157) (lf 55528894341157)) (node (lf 663621) (lf 1130507971215212582) (lf 663621) (lf 663621)) (lf 132507057660081) (lf 1008908580441292858))) (node (node (node (lf 614411) (lf 7527082315773431414812) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 963882476483821644) (lf 95119232770189) (lf 95119232770189)) (node (lf 963886882651390098) (lf 7969741112153366380552) (lf 963886882651390098) (lf 963886882651390098)) (lf 3482023)) (node (node (lf 12013756563) (lf 810740297943646248) (lf 12013756563) (lf 12013756563)) (node (lf 12819259543) (lf 9150621011627589025888) (lf 12819259543) (lf 12819259543)) (node (lf 1558295504352788506) (lf 8191246171619522560036) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277119)) (node (node (lf 10478020867438799962124) (lf 954857685714108460) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1581232) (lf 137998775877654) (lf 1581232) (lf 1581232)) (lf 843877) (lf 3359103)) (node (node (lf 10846892702916925472774) (lf 9150666023434607001652) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99739700883462732043010058) (lf 1130534359763107882) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056437) (lf 1117004867103031372))))) (node (node (node (node (node (lf 286725) (lf 1008923970718318603) (lf 286725) (lf 286725)) (node (lf 11342766243) (lf 8265006138411358617658) (lf 11342766243) (lf 11342766243)) (node (lf 13691871370) (lf 1130517867491098672) (lf 13691871370) (lf 13691871370)) (lf 2023651)) (node (node (lf 1155085) (lf 810733701947621404) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 1080976068271964236) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486623764) (lf 8191147077034557440008) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3260681)) (node (node (lf 46732801187861) (lf 837761895707918376) (lf 46732801187861) (lf 46732801187861)) (node (lf 135252682358934) (lf 1117019159478976612) (lf 135252682358934) (lf 135252682358934)) (node (lf 14832803997) (lf 8191291208715307974694) (lf 14832803997) (lf 14832803997)) (lf 3293511)) (node (node (lf 990878240020267148) (lf 9150548925446248644652) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644392003) (lf 1130507970141470742) (lf 6644392003) (lf 6644392003)) (lf 8121016361) (lf 3506559))) (node (node (node (lf 1335443) (lf 1035951068658057312) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 9150593969139103825978) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 1130534361507938372) (lf 112713566560397) (lf 112713566560397)) (lf 2007253)) (node (node (lf 7527046286980976582794) (lf 9150449837458353291292) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 8855446078252865290324) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 6272586616372495335436) (lf 65426780905495) (lf 65426780905495)) (lf 3293463)) (node (node (lf 1252017190627065862) (lf 9150503887250951602216) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11584834534455804051498) (lf 1130480481410842632) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690018337) (lf 8781650085962545086532) (lf 53332690018337) (lf 53332690018337)) (lf 3424599)) (node (node (lf 12819095703) (lf 1080958476085968940) (lf 12819095703) (lf 12819095703)) (node (lf 5704818693) (lf 1130517866014703642) (lf 5704818693) (lf 5704818693)) (lf 1630363545429098538) (lf 92368037249064))) (node (node (node (lf 11074084997) (lf 1080990361923141643) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8486457142587358347328) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 5534653800828964536328) (lf 7449731147) (lf 7449731147)) (lf 16712122612)) (node (node (lf 3288473613) (lf 85769021243420) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564830864) (lf 1035945568885309526) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9076798001593970114710) (lf 8191102047635353419796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227943)) (node (node (lf 14496743572) (lf 1080956277062664232) (lf 14496743572) (lf 14496743572)) (node (lf 4362575925) (lf 1130485979237498892) (lf 4362575925) (lf 4362575925)) (lf 1859683) (lf 3457381)) (node (node (lf 12013838499) (lf 954862083089530932) (lf 12013838499) (lf 12013838499)) (node (lf 126458200121478) (lf 1130496975964553252) (lf 126458200121478) (lf 126458200121478)) (lf 16108085478) (lf 864790088797028363))) (node (node (node (lf 1630343) (lf 8855193845887406506012) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 1035933474257403968) (lf 1417261) (lf 1417261)) (node (lf 131955422757008) (lf 7231817306008113594376) (lf 131955422757008) (lf 131955422757008)) (lf 210014640521278)) (node (node (lf 1543675923) (lf 6641602578033813061672) (lf 1543675923) (lf 1543675923)) (node (lf 3557187605) (lf 136347495727194) (lf 3557187605) (lf 3557187605)) (node (lf 16711885015) (lf 8191264180520473935898) (lf 16711885015) (lf 16711885015)) (lf 3178809)) (node (node (lf 711654513434574986) (lf 837764094731173932) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592317) (lf 137998641659924) (lf 4362592317) (lf 4362592317)) (lf 135805726941351) (lf 3252619)) (node (node (lf 99517413499043) (lf 1008905279691817012) (lf 99517413499043) (lf 99517413499043)) (node (lf 729169) (lf 1130522264866586662) (lf 729169) (lf 729169)) (lf 132506990543024) (lf 102263910383674)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117010364392734806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 918836584605384762) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921925) (lf 1130511271360757822) (lf 44535388921925) (lf 44535388921925)) (lf 2056403)) (node (node (lf 81000833945388945089052676) (lf 7527109337371195686940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 1117004865827848268) (lf 3288719403) (lf 3288719403)) (node (lf 121510330785941) (lf 7969876220142187741192) (lf 121510330785941) (lf 121510330785941)) (lf 3244301)) (node (node (lf 14295408787) (lf 9150422822457658785832) (lf 14295408787) (lf 14295408787)) (node (lf 4362510377) (lf 1117019159479009382) (lf 4362510377) (lf 4362510377)) (node (lf 6510338139) (lf 8191264189316566958122) (lf 6510338139) (lf 6510338139)) (lf 3260747)) (node (node (lf 2214846487) (lf 1080958476085837868) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1130517865746268182) (lf 15235326147) (lf 15235326147)) (lf 7584129065) (lf 837755301926486044))) (node (node (node (lf 1089541) (lf 1117015862219309152) (lf 1089541) (lf 1089541)) (node (lf 401449) (lf 1116994970223149114) (lf 401449) (lf 401449)) (node (lf 8707854109071898132676) (lf 1130525565549002822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974951)) (node (node (lf 385035) (lf 9150503880653881835548) (lf 385035) (lf 385035)) (node (lf 91882494649641645491159056) (lf 1080980466318475348) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441748167) (lf 891789696731185164) (lf 119311441748167) (lf 119311441748167)) (lf 3277083)) (node (node (lf 1237139) (lf 963862685945610280) (lf 1237139) (lf 1237139)) (node (lf 105015911276699) (lf 1130493675550572552) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315872) (lf 8781650092559614853200) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440987)) (node (node (lf 53330676293661) (lf 837768493851426868) (lf 53330676293661) (lf 53330676293661)) (node (lf 116561924366530) (lf 137999715434528) (lf 116561924366530) (lf 116561924366530)) (lf 16175177901) (lf 1080956278874701864))) (node (node (node (lf 13221601413) (lf 131950724382826) (lf 13221601413) (lf 13221601413)) (node (lf 32438747488291) (lf 963875879414054976) (lf 32438747488291) (lf 32438747488291)) (node (lf 1712209) (lf 8190984947447971807240) (lf 1712209) (lf 1712209)) (lf 25502318652)) (node (node (lf 5435957257) (lf 1008892085552283676) (lf 5435957257) (lf 5435957257)) (node (lf 1482931) (lf 1035945569153761366) (lf 1482931) (lf 1482931)) (node (lf 66526426882133) (lf 8781650059574266019860) (lf 66526426882133) (lf 66526426882133)) (lf 3195179)) (node (node (lf 1269787) (lf 1080956277062713384) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 1130494775330652172) (lf 4094074909) (lf 4094074909)) (lf 15504007331) (lf 3391851)) (node (node (lf 15235113123) (lf 8855392017465150701620) (lf 15235113123) (lf 15235113123)) (node (lf 581701) (lf 1130512369127571492) (lf 581701) (lf 581701)) (lf 7584210993) (lf 1116991672695062580))) (node (node (node (lf 11342520453) (lf 7084324429206577840156) (lf 11342520453) (lf 11342520453)) (node (lf 33538124898317) (lf 1035933474525855808) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107603027) (lf 891787497707929608) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 5570256915) (lf 774711500924616744) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025196665124454420) (lf 131948912394330) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711950553) (lf 999906875724562464) (lf 16711950553) (lf 16711950553)) (lf 3309881)) (node (node (lf 1286173) (lf 864785693166534700) (lf 1286173) (lf 1286173)) (node (lf 4362575905) (lf 1130500273425743892) (lf 4362575905) (lf 4362575905)) (lf 1108016365720846502) (lf 3375485)) (node (node (lf 99517413499013) (lf 98963160858676) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1130507971483648042) (lf 1663051) (lf 1663051)) (lf 974931) (lf 105562445217856)))) (node (node (node (node (lf 1335429) (lf 126452897726554) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 9150539925943575281722) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104516) (lf 1130522266477199422) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1728691)) (node (node (lf 112711552868493) (lf 8855274910680699322396) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 963886875604074580) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 7969885227341442498568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260687)) (node (node (lf 14295474325) (lf 864783493472190504) (lf 14295474325) (lf 14295474325)) (node (lf 171528109326376) (lf 137998776573974) (lf 171528109326376) (lf 171528109326376)) (node (lf 105784551419033653416149022) (lf 7969903263730184568880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490125)) (node (node (lf 4228112411) (lf 1008900881645305900) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1130493676758532122) (lf 14161633475) (lf 14161633475)) (lf 991345) (lf 1035913685531148316))) (node (node (node (lf 4630585349) (lf 9329000548) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 1080966172667363386) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 1130525565817438282) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16712130775)) (node (node (lf 1187979) (lf 954848890023739420) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 1080980466318524500) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441649815) (lf 7010456383720266088468) (lf 119311441649815) (lf 119311441649815)) (lf 3522845)) (node (node (lf 1761431) (lf 1008898681950912552) (lf 1761431) (lf 1761431)) (node (lf 1126004372998078618) (lf 1130507969201946632) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 123710025212121) (lf 3318163)) (node (node (lf 1335331) (lf 864790090541957172) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 138001460477984) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856929895) (lf 864785690750451719))) (node (node (node (lf 7231862348606289805445) (lf 1117024658312331376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 1008911876090445888) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7584096337) (lf 6272568599774962565128) (lf 7584096337) (lf 7584096337)) (lf 1941725)) (node (node (lf 9731940489) (lf 85769021325340) (lf 9731940489) (lf 9731940489)) (node (lf 1532083) (lf 9150666042126304673878) (lf 1532083) (lf 1532083)) (node (lf 6510288981) (lf 7674728322658879438870) (lf 6510288981) (lf 6510288981)) (lf 3440941)) (node (node (lf 50031738707987) (lf 7084360466799689891884) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341807) (lf 1130511268005314572) (lf 4228341807) (lf 4228341807)) (lf 6778560549) (lf 3539307)) (node (node (lf 29140078370853) (lf 8855401024664405458996) (lf 29140078370853) (lf 29140078370853)) (node (lf 729159) (lf 1130534359360454692) (lf 729159) (lf 729159)) (lf 132507192107217) (lf 102260621656071))) (node (node (node (lf 106507) (lf 9150359765465805717532) (lf 106507) (lf 106507)) (node (lf 11068316686594672459788) (lf 1116998268758081600) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14295916691) (lf 7305658325498614562824) (lf 14295916691) (lf 14295916691)) (lf 3285391)) (node (node (lf 14161191059) (lf 9150359772062875484200) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 123152416669792) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224275530) (lf 972891874627551264) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473723)) (node (node (lf 33537051025429) (lf 8486421102795223040044) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953567408) (lf 1130525562193559572) (lf 12953567408) (lf 12953567408)) (lf 9076870067985174806694) (lf 3473789)) (node (node (lf 810742502000967812) (lf 9150620987438333214772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979623499) (lf 1130517867088445482) (lf 58829979623499) (lf 58829979623499)) (lf 679987) (lf 1116998269764829248)))) (node (node (node (node (lf 1335431) (lf 9329000538) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 1035930175722438714) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920055308) (lf 1130517868833275972) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 958565)) (node (node (lf 112711552966797) (lf 8265006121918684200988) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 1080980466318393428) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 7969930263337716285448) (lf 1761367) (lf 1761367)) (lf 3162391)) (node (node (lf 117108525670533) (lf 8855301938875533361192) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064422427) (lf 138000521404464) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160269340830) (lf 7674737355146901635140) (lf 123160269340830) (lf 123160269340830)) (lf 3424597)) (node (node (lf 6375858207) (lf 1080958476085919788) (lf 6375858207) (lf 6375858207)) (node (lf 5704818755) (lf 1130507970409906202) (lf 5704818755) (lf 5704818755)) (lf 61030076801099) (lf 774711503944515624))) (node (node (node (lf 2483200005) (lf 136348502524004) (lf 2483200005) (lf 2483200005)) (node (lf 96768366002340) (lf 7896161332227578953792) (lf 96768366002340) (lf 96768366002340)) (node (lf 6376005711) (lf 1130525566756962392) (lf 6376005711) (lf 6376005711)) (lf 2023639)) (node (node (lf 86871083401350) (lf 9150548916650155622428) (lf 86871083401350) (lf 86871083401350)) (node (lf 132503030800529) (lf 1117010363385856086) (lf 132503030800529) (lf 132503030800529)) (node (lf 8191327264458147414166) (lf 999880487445200916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178789)) (node (node (lf 14563860617) (lf 1008898682219397160) (lf 14563860617) (lf 14563860617)) (node (lf 4362575931) (lf 1130517864806744072) (lf 4362575931) (lf 4362575931)) (lf 123709958095064) (lf 3514795)) (node (node (lf 3422904355) (lf 864790091615698996) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 138002668584992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7449960551) (lf 94567328989228))) (node (node (node (lf 581639) (lf 756690505345335324) (lf 581639) (lf 581639)) (node (lf 94569476931722) (lf 1116998268757950528) (lf 94569476931722) (lf 94569476931722)) (node (lf 132505178579089) (lf 8191029983444245594120) (lf 132505178579089) (lf 132505178579089)) (lf 7986733119)) (node (node (lf 14026940553) (lf 9150620974244193681436) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 1117015860944044122) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509781) (lf 8191093043734633545754) (lf 123709622509781) (lf 123709622509781)) (lf 3244337)) (node (node (lf 85232590957989897410068490) (lf 810742497637990444) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575583) (lf 1130525561656688652) (lf 12953575583) (lf 12953575583)) (lf 61029808136231) (lf 3359091)) (node (node (lf 55528894275589) (lf 98963160776756) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436383241) (lf 1130511269750145062) (lf 5436383241) (lf 5436383241)) (lf 132507124990160) (lf 102263910334522))) (node (node (node (lf 1155211) (lf 7822230220953321111580) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 9150548943038434689100) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 8191102041038283653128) (lf 1744981) (lf 1744981)) (lf 3383707)) (node (node (lf 14161240211) (lf 8264952085320225423400) (lf 14161240211) (lf 14161240211)) (node (lf 12819161239) (lf 1080987063388291168) (lf 12819161239) (lf 12819161239)) (node (lf 15101305045) (lf 8191291207615796346916) (lf 15101305045) (lf 15101305045)) (lf 3522881)) (node (node (lf 10478020867438799912972) (lf 954857686116761644) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1597507) (lf 1130493676490096662) (lf 1597507) (lf 1597507)) (lf 6913040425) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 7527136375461634375738) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 1130507971886301232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007267) (lf 1035944469373550603))))) (node (node (node (node (node (lf 286739) (lf 117657073123414) (lf 286739) (lf 286739)) (node (lf 127004935774371) (lf 864793390150582330) (lf 127004935774371) (lf 127004935774371)) (node (lf 112163810721930) (lf 1130522265537675312) (lf 112163810721930) (lf 112163810721930)) (lf 2023635)) (node (node (lf 42334217707533) (lf 8855247889082935050268) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062946280693907596) (lf 1117004865827799116) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308434414017740820) (lf 7305793433487435923464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293449)) (node (node (lf 10182836931262867980292) (lf 8264979106917989695528) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135251876954262) (lf 131948912394340) (lf 135251876954262) (lf 135251876954262)) (node (lf 14832738461) (lf 8191327237512327004198) (lf 14832738461) (lf 14832738461)) (lf 3162443)) (node (node (lf 120956816359564) (lf 94564711612460) (lf 120956816359564) (lf 120956816359564)) (node (lf 13356277955) (lf 1130511268676403222) (lf 13356277955) (lf 13356277955)) (lf 843817) (lf 102263909990407))) (node (node (node (lf 1597587) (lf 1035951066443415563) (lf 1597587) (lf 1597587)) (node (lf 335909) (lf 1035930175722520634) (lf 335909) (lf 335909)) (node (lf 121509793849485) (lf 1130514570432561222) (lf 121509793849485) (lf 121509793849485)) (lf 2007221)) (node (node (lf 7527046286980775231620) (lf 8265060165114212745244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91880723694654925561987088) (lf 9150593983432754987092) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151174) (lf 7010456379322219577356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162395)) (node (node (lf 10256777031044682629126) (lf 954855486690852904) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11584834534455804051482) (lf 1130485978969063432) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332689952801) (lf 7969930297422576746566) (lf 53332689952801) (lf 53332689952801)) (lf 3490135)) (node (node (lf 14966579351) (lf 1116987273641803820) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 1130522264061280282) (lf 55531042086981) (lf 55531042086981)) (lf 1630363545428901930) (lf 92368305684520))) (node (node (node (lf 13221568645) (lf 1117019160485757030) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 954868681233039424) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 5682227753418909384712) (lf 6375989319) (lf 6375989319)) (lf 136905708437720)) (node (node (lf 5435957261) (lf 1080949679992815644) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 117654858530902) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8191237155624174780436) (lf 1777753) (lf 1777753)) (lf 3260711)) (node (node (lf 118757323341960) (lf 1116985074618499112) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362575917) (lf 1130488178260787212) (lf 4362575917) (lf 4362575917)) (lf 7181475939) (lf 3506533)) (node (node (lf 15235063971) (lf 8265096207105371308084) (lf 15235063971) (lf 15235063971)) (node (lf 1035945575395639430) (lf 1130500274499485732) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1966319) (lf 98965375451188))) (node (node (node (lf 1122313) (lf 9150341751067296202780) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 105560230625344) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429430928) (lf 7305604282303086018568) (lf 131956429430928) (lf 131956429430928)) (lf 210014103650366)) (node (node (lf 1812111379) (lf 6862963506918730334248) (lf 1812111379) (lf 1812111379)) (node (lf 4094074917) (lf 126450951569498) (lf 4094074917) (lf 4094074917)) (node (lf 136904298930389) (lf 8781650062872800903194) (lf 136904298930389) (lf 136904298930389)) (lf 3211577)) (node (node (lf 837756402579759242) (lf 837764095402262572) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362592305) (lf 1130493676355878932) (lf 4362592305) (lf 4362592305)) (lf 131407143297191) (lf 3449251)) (node (node (lf 99517413531813) (lf 8855446060660679245876) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352457) (lf 1130525563401519142) (lf 5973352457) (lf 5973352457)) (lf 974965) (lf 1116994971229945914)))) (node (node (node (node (lf 1106053) (lf 1117010364661170262) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 8486421110491804434490) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 1130512370872401982) (lf 44535388921869) (lf 44535388921869)) (lf 2056371)) (node (node (lf 81000834017446539126980612) (lf 7822257242551085383708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 9150666036628746534988) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 8191237149027105013768) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 117110136283283) (lf 7527136365566029725736) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705077) (lf 9150666050922397696102) (lf 8120705077) (lf 8120705077)) (node (lf 6510338135) (lf 8191291210914331230250) (lf 6510338135) (lf 6510338135)) (lf 3375437)) (node (node (lf 4228128799) (lf 1116987273641672748) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1130525562327777302) (lf 13624729795) (lf 13624729795)) (lf 991333) (lf 85771235835932))) (node (node (node (lf 872488965) (lf 126452897726564) (lf 872488965) (lf 872488965)) (node (lf 3288670217) (lf 1035930175990972474) (lf 3288670217) (lf 3288670217)) (node (lf 8117504253868195217548) (lf 1130534361642156102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974935)) (node (node (lf 385055) (lf 954848888949997596) (lf 385055) (lf 385055)) (node (lf 106114751766697) (lf 1117009263874310228) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610110881991) (lf 936825693675978764) (lf 122610110881991) (lf 122610110881991)) (lf 3375389)) (node (node (lf 14429642899) (lf 8486466136592473571368) (lf 14429642899) (lf 14429642899)) (node (lf 105015911211163) (lf 1130494775062216712) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401457250336) (lf 3473755)) (node (node (lf 10625612834976808796176) (lf 9150422829054728552500) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 954875284410613892) (lf 137999849668640) (lf 954875284410613892) (lf 954875284410613892)) (lf 15906480301) (lf 1116985075625295912))) (node (node (node (lf 11074183301) (lf 136348502524010) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 963875880085143616) (lf 58827831894059) (lf 58827831894059)) (node (lf 6510223437) (lf 5534689829625983565832) (lf 6510223437) (lf 6510223437)) (lf 2056429)) (node (node (lf 3288604689) (lf 8855446047466539712540) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 9150621006130030886998) (lf 12550840499) (lf 12550840499)) (node (lf 6510288983) (lf 7231862349700968775702) (lf 6510288983) (lf 6510288983)) (lf 3244331)) (node (node (lf 50029725442067) (lf 1116985074618548264) (lf 50029725442067) (lf 50029725442067)) (node (lf 4094009373) (lf 1130496974353940492) (lf 4094009373) (lf 4094009373)) (lf 126459072495778) (lf 3441003)) (node (node (lf 8338730055520019054755) (lf 9150539922645040398388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294601) (lf 1130514568150859812) (lf 4765294601) (lf 4765294601)) (lf 62129856716849) (lf 1116991672963498036))) (node (node (node (lf 11342585993) (lf 7895981168451274506268) (lf 11342585993) (lf 11342585993)) (node (lf 26941055082509) (lf 8855473088855513284672) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 6125057697579801018376) (lf 6107619411) (lf 6107619411)) (lf 3219847)) (node (node (lf 10134659219) (lf 774711501595705384) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 136347495776346) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454570708) (lf 936857579513495584) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3359035)) (node (node (lf 18143888236565) (lf 864785693569187884) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362477601) (lf 1130507970007253012) (lf 4362477601) (lf 4362477601)) (lf 1071983720075411622) (lf 3391869)) (node (node (lf 810742502202319010) (lf 1080962874132430900) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 50033081294923) (lf 1130511270018580522) (lf 50033081294923) (lf 50033081294923)) (lf 974899) (lf 1035933476472012864)))) (node (node (node (node (lf 1597573) (lf 126450683035659) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 8265105217603160948794) (lf 26940786663433) (lf 26940786663433)) (node (lf 12248998395249496195084) (lf 1130525565012131902) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 9224480056518695862450)) (node (node (lf 95118293049477) (lf 9150422815860589019164) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 9150548947436481200212) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 8191246156226359771144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455)) (node (node (lf 12147925125) (lf 8265006128515753967656) (lf 12147925125) (lf 12147925125)) (node (lf 171531867521064) (lf 137999045009434) (lf 171531867521064) (lf 171531867521064)) (node (lf 123710025162911) (lf 7969930285327948841008) (lf 123710025162911) (lf 123710025162911)) (lf 3178833)) (node (node (lf 6375596059) (lf 9150593961442522431532) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 1130494776270176282) (lf 15235375299) (lf 15235375299)) (lf 8121098281) (lf 85771235967004))) (node (node (node (lf 1409392645) (lf 131950455947364) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824393) (lf 1116994970223198266) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854109071898083468) (lf 1130534361910591562) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2040055)) (node (node (lf 1302673) (lf 8855392004271011168284) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 1117009263874359380) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631447) (lf 738671705165398036) (lf 122609976631447) (lf 122609976631447)) (lf 3178785)) (node (node (lf 14429708439) (lf 92365688356904) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998013082) (lf 1130511267736879112) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 123710025179345) (lf 3375457)) (node (node (lf 2617548835) (lf 8265006135112823734324) (lf 2617548835) (lf 2617548835)) (node (lf 116561924366468) (lf 138001863180320) (lf 116561924366468) (lf 116561924366468)) (lf 7584211051) (lf 94564040146951))) (node (node (node (lf 73735) (lf 6346436651858344083484) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 105559827890240) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298487312) (lf 7231799291609604079624) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 137455329968348)) (node (node (lf 11879456909) (lf 1080949679992897564) (lf 11879456909) (lf 11879456909)) (node (lf 1466531) (lf 123152013983834) (lf 1466531) (lf 1466531)) (node (lf 66526963769429) (lf 7969876227838769135638) (lf 66526963769429) (lf 66526963769429)) (lf 3457325)) (node (node (lf 85231410240267290920763402) (lf 7822230229749414133804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 1130512367516958732) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 13134604253569890156580) (lf 3285391)) (node (node (lf 55528357437477) (lf 9150548929844295155764) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973270537) (lf 1130496976098770982) (lf 5973270537) (lf 5973270537)) (lf 132507192107185) (lf 102263910252602))) (node (node (node (lf 221195) (lf 6862999529118679597084) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 9150666030031676768320) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 7453232278088559411208) (lf 14430134467) (lf 14430134467)) (lf 3318163)) (node (node (lf 10403111059) (lf 7527082322370501181480) (lf 10403111059) (lf 10403111059)) (node (lf 134152566636692) (lf 1080987063388242016) (lf 134152566636692) (lf 134152566636692)) (node (lf 1558297154224275482) (lf 8191102056431446442020) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522875)) (node (node (lf 18143888187405) (lf 918828889097732140) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581246) (lf 1130534358286712852) (lf 1581246) (lf 1581246)) (lf 7584145509) (lf 3506557)) (node (node (lf 810742502202318980) (lf 1080962874132480052) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 58829979639883) (lf 1130522265135022122) (lf 58829979639883) (lf 58829979639883)) (lf 13651122103079349665842) (lf 1116998270033264704)))) (node (node (node (node (lf 1597575) (lf 136348502523994) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 102261695660090) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 1103500669115629636) (lf 114912724082885) (lf 114912724082885)) (lf 958549)) (node (node (lf 6346382602072256233604) (lf 864776897073512476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 1117009263874228308) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 8191327221019652587528) (lf 52232775721031) (lf 52232775721031)) (lf 3211543)) (node (node (lf 117110136348821) (lf 9150449844055423057960) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115739) (lf 138001460928574) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967029918) (lf 7969930296323065118788) (lf 14967029918) (lf 14967029918)) (lf 3473749)) (node (node (lf 10671579287) (lf 1116987273641754668) (lf 10671579287) (lf 10671579287)) (node (lf 5704884293) (lf 1130511268944838682) (lf 5704884293) (lf 5704884293)) (lf 61030076604459) (lf 774711504212951080))) (node (node (node (lf 4630814725) (lf 136347495727115) (lf 4630814725) (lf 4630814725)) (node (lf 92919873962120) (lf 954868680159297600) (lf 92919873962120) (lf 92919873962120)) (node (lf 7449747535) (lf 1130534362850115672) (lf 7449747535) (lf 7449747535)) (lf 2039929)) (node (node (lf 1187857) (lf 1008892084881145884) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 1008923970986836054) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571222) (lf 7231862348601457147924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195173)) (node (node (lf 14563844233) (lf 1008898682622050344) (lf 14563844233) (lf 14563844233)) (node (lf 4094124085) (lf 1130525561388253192) (lf 4094124085) (lf 4094124085)) (lf 123709958095056) (lf 3375461)) (node (node (lf 6644129827) (lf 9150449850652492824628) (lf 6644129827) (lf 6644129827)) (node (lf 127008023044291) (lf 138003608223776) (lf 127008023044291) (lf 127008023044291)) (lf 7449960527) (lf 1116987274648551468))) (node (node (node (lf 1122439) (lf 8264898035527627112476) (lf 1122439) (lf 1122439)) (node (lf 102266125508746) (lf 1008911876358930496) (lf 102266125508746) (lf 102266125508746)) (node (lf 132506252353681) (lf 693629111553441800) (lf 132506252353681) (lf 132506252353681)) (lf 7449862207)) (node (node (lf 14027202705) (lf 1080949679992946716) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 126450683117658) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 8191120065332397817882) (lf 14564384981) (lf 14564384981)) (lf 3309873)) (node (node (lf 102815008792731) (lf 810742498040643628) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 1130534357749841932) (lf 12819325087) (lf 12819325087)) (lf 131407143526567) (lf 3391859)) (node (node (lf 88253503491431971867082756) (lf 1080962874132348980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 729157) (lf 1130512369261789222) (lf 729157) (lf 729157)) (lf 132507124990128) (lf 102261695397895))) (node (node (node (lf 1269899) (lf 810733700873879580) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 1117004865827717196) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734814781461) (lf 7453250292487068925960) (lf 46734814781461) (lf 46734814781461)) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 810740298614734888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454231) (lf 1117015860944126048) (lf 16577454231) (lf 16577454231)) (node (lf 15101305037) (lf 8191327236412815376420) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 86322065875085) (lf 9150539918246993887276) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1130494776001740822) (lf 5033730115) (lf 5033730115)) (lf 8121098343) (lf 3408255)) (node (node (lf 10847144904496058220550) (lf 7822284280641524072506) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291233317385855918090) (lf 1130511270421233712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2007251) (lf 1117009264881107028))))))
set_option maxRecDepth 524288 in
private def p28594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x239434b4dcf8c96373a12dc85717f6096c17e8be9052a06ec02d8bc11bca192c6fb80bf06c20d8c1bd81af01b61adc5a0866b04321b040fd4df790ae2fec0e9878d1beb260405e478d8ca2192c03e807f03061e5c125878c9be706bc0598df192ca1ada6f5c1390301096e5e08de51302192c307860317220164183836106c60dec12d81250d3a19ac35b8dc9035e02fc06180c916be2d0411b8dd9808201c26e4c16d1b822eac4c6817101ae2d7a6e0c64b1b7301fc0b3498d9bb205c403e8b5e9303183c301806100c60c1a3dcc0e901661ede34786910d2619ac33786730d6e1aa435081b102b2142c093479d8342371a33ec6a30eae1b1a33ac12500d61a743b4867e83a7074c107867503de089c5ea467583a6083c30786030bf60bc4179804f03e207045f48307043204e45a041d38c96074c33a867d06c119d63dc87b703ee215c5fd860d0c0602dc0d481a50342310c5c88bab01d219d461b8cf1130119f66dc81d30f3a19f43078603060e08244c4837b057615dc4c64981985e1314251898090af192c3dec08104bd074e3de81d310ae36e6030879d06f60ae405e8bc10ca201f403f8b5f03062eac0b8878a9307108c20247bd90ae37a20e9c8570c96074c1b0425b81c603a46e441d386c62e4442b879d03ee19f4325860f0c060c1c031820504b62fec4c18bab01d207740e9837d0f7a30dc4bbc08308111ef61fc87bd12ed074e34f866f0cda1a74335868901d201e402c81d3005a00340dc8bd5009e012c11a8b7716be2d0406081730115077602c812483a70d8c02c869d0d3e19ac33786e50cda36e40fa831503ba2f540e9800c9b730d8c16f831483bb07d418a81dd17a925de5d5864b07f20fcc4b4897702a221cc6dc80bc93070164325860f0bf601fc0b5801301c603c45bb82f303ea04945ea869d05d619ac372831491cf0bac01e81de91cb07ec437c6770d91215e328860d0c0602dc05c81a9034a06846218bab1782144428684f11bb230dc6788405098a21bc4c18183084614fa3cec60d0c0623b46f5879d035206846218bab0a2213c44758c3719e213123cec64b0f3a0d823cfc77f0e9b1dc43a6479d90ae192c3cf879d0c1e17ec1bd88e702d6004c01280f103e22ddc1798bd505d62392473c6511bde060a42bc79f0c96239c476885702ce37026f5c64b11ce1e7c3ce88ed0ca206946ef8bab02a2215c0c18deb06f606946f7c0d7017937b636480b30cee1a5a6f5c1a51bd3192c1b04ddf8c96377a6f3c64b04bd07de6f28bc083df07bc00a81f69bcb0624325818b031a2eac5c88de380fe377a6f0c1bb03f5377e07b816a9bbb0a9c6edc0b30db625963b4868e90e3034c15386db0cd61a3c05984390876374a33acbab178237646ea80770ca2192c278898b12ca093c43881590306060435486ad0092028c337867508161a4438683fb01660dfc0688c25085230ea6ecc16d02de05c45bb8b5f1baf012404f4dd5888e110c6e9cc2f19e230da3acc0630382083233dc67b0eb137463258071016e373e06d8dcd86f60d826e5c60b0c0608242b64dc99756371e3258dc580fe05aa6e0c151175519f66e0899f0cfa190461f48ef8c1e180c183467d8c16180c263867d0ada08242cd88ee9b8337042768dc38c0617ec3234dc1930e26442868dbf988636260d4851a8cfb0d444cc862d133616f4331877b0cfa1c6430d89870c1e17ec2c2857f11de26746de896d061e36244ae4dbd8c9e0aec6ddc5c90bbd36e62838d7a9b6f13ac6c24db580de05226d9c135060d36c631586649b5f044c3b7c6270edd36b631b8dab8c4619126d4c67d1b4f1db43264da59b4214aa6c9c6310776129a3b7c2cd05e514be326852f1b261dba6d1c52d1b431ce433cc6790ede19326cfcd950a5936766b5802a9b37012c0f84d99835214726cbc52b1b2b1c6c6c9c7710e71364608a81809b1f189423884df0a0a045424a4d8d889a17726c5c625059e046c1794d8985e6040408d897b08da1212694c5b9077634a26c3c63509ca361631186468ec31d842fb46b38d661c763b3871c9b07188c31986449b031c64394c77d0e511c8e3be87229aff192c19a833705b60972370c7670dc135f615f80bc8a9f0094013854e9af7024c0c14d798c1617f46a84d778c3e132c2358482838b07140e183389aeb0ce467ac08103860972678c083071e1022544c62705e12a165428a890aee16245454a89951e15e45444a85950e2a142bf8a8299df33bc67883d119e933be1f283d519dd32566ba8c9d07a232526bac3e507aa324a6b9c6c10ed21b6a19cc64b067135c638187570d4535be16782f09adb19343a187670ee535ae0e281c70c2d35a603283c29acf01941e0447b81ea11ea6b2c4ff0865358e3028611097d115e21c84569ac314342974d5f89fe10da324c6230c91357602f80db047201c2261c10b03ca00aa25ec4c30c0e12f26adc0b70a35356659d84f1167d100e04183890805355e03283870785355602f8d5381ba01c2201c41f0805354628386569a9f0fd46a6c4f51a9719343948d498efa1db23a0c7710e81351e1388d458c9a1b5c3ad87748bff18342ff85af1a8713fc32b4d418c2a181c10483069a7f1df43bd4d3d81fa059269dc47308ea00aa69cc33d064934de2858d3588de13d2699ca53099e298a698c2a504e134be22884551501) (q (ReplayFast.packedGroup 6 0x69403080bc9c4f1d943804e25836a098a711c1bb03f9388671081a51bf1260e03e89829c4302a44774e1f8702128c1de4e1d804a098a70dc4b90a3d3866017806a9bbf11142248b2d980633c460046bd80fe377a33bccf1185902a60548df710ae000435e8677169d29be07180e90f3a2e6233bcbeb018a01d4149864b06f62ec41b082fd031206a40d08b8117f219dc5cc46bd800202a46fb86510c9601e414c8a6f06f60d8417e8189035206840c18b2d04d2386c22580c504d21af45bd8b7906de386270dcbbf1752253470cc17110d91af602c829900f202cc34986730d42049435e80e917511af602c81250252001c07484a30d7a38565d08cf117452cb65a48b4516ba2cb45a3466b80b2032c11580b30d1e1a4c33586730cfe1a846ffc06b00060492155c2ab016537ee022807094df00040548a6f16a1241e074890694df0a6403c864b06f62ecc1b080c305fa06240d481a1170630245cd8677889605c43dc40a9815201f40e980010c9e0dfc6fd8189035206940d0837b0cee08d410485df1bfe2dec5378b829bff37fc225837b16ce016470a8bb317362fac59980e9053203244834e179c1202ca70acb6705263854537c36f14dd385602c8b93165603a406589069c271d943504dff86f630244a68a6f8b9a247653985bd14dd19de6ff807d03a607040258063041a247433b4e1186de2ee24a6c36f177d24761bd864f0c16180c2ef856b19e224741b78bb1177617342cf894c923b246c2db891c9c17018c0384e098d421d943494dff80fa074c0258063041e08b433bcb6717662e6c5f58b8318120a6402c80e90896049435086730d2602cc06486769bf70dfc03e8de580c602f233bc07116650aae34b82ab0cee1b7a6dfcdbf1752066c5bc4dbf8326065c5c74bcb8b3e2e2a5b3c07700f22e62054c07d00c602a41bf80bc92cb0c5409286e50d4f1da434e40a98c9e01f40e9828500c6000405b8189035206940d08bcb00f20a644b280a9041e37643534965978e2df45ca8bad17a6033c22587b900fa05b40b7809f00922d9a054c00100fa074c5e5829900f206840d281a9031202dc327828501522ecc5cd8b831812112c3658b330082028c04f816d0f72034460284230852300c5ff859f09e2155457047b980b21ee2365c05900660324069c06b0166259433f40a9800201f40e98bcb037206840d281a90312193c142826701520dec36540a980fa02a406780d30d7a2ef44c18bba8d970a6403c86cb17262dec5df80e900b2112c35e80b317761a4c678867317721a843dac4a302551b2e14c80791b7e1b6c335868f0d96094c1b787b50b7e02ca6dfc2991bfd2f2e0d081a5035206245f58b9917022fe45d8829300ee2cb607480590896033c483c0b311e71a4c33988f18d420492356c7570d591af614c8079088a167c4c582530d9a19bc34880b3019e2e4c2788bbe8d4f087c1128b3286ff192c05b8dcc84232f2c59683cf1799077e47985bd11e1074e32582108003193c32581d3000201f46fd81f703be0a14108c1c904c5077e10881f7178237946fd8bd505fa2e4402c86a7024a1a74335867f03be08dc5a08033019201aa0efc1d304ca00046fd8bd504f22fec0dc81f704220bf45c880591782379435381250d3a19ac35e81df0d3e19bc336807900fa241c61d803f06fe00cc6aa8b4086ff00341be8407186e0dfc1d88c2483bf00b402481df05d62dda01fc1b900f210a42118c25186e00fc1bf800c920f07dc17e8b9100b22f046f286a7024a1a8433986930422074c000827917f601e4328864b089a03446df836306c206a4621853f1baa149c059893f049e241a6dfc1f71782379417e8b9100b21a9c092869d0cd61adc06881b30a42149c6df46a781c603a43ce8baa842337ec0fb806317aa0004353820f044a37645a041f79bf62f545f4821103ee2fa4000807d0d4e38246058e0b1bea074c000827917f60a5403c805b0352310c6ea8e0f81661a4c33986c51bc1382e0e980011c12302c5e080c901a22d0461d80411c1606944774e0d855e01c2705c64b06c20abc6aa4e099bf62f545f481b7000201f40e9864f0c960a841428263004a1e745d580771c12381c0678bc09c13192c000807d04c600743538dd5017a06a46214e07851e016c472c8e5016537ee6fd81890002074c13d8bfb00f209f4605828d0352310c6ea81a5172201645e080cf01661a4c33986a103422eac702c0e90249380e0c981249c0300c40354dff86de0a9a6fec7690d8137ee00081d304fa37e63258dcc80032d7c5e080c300ea00040d481a50342310c5c88bab02e203a402c8de5024a1a7434f866b0cde1adc35481b10a1a0562000c1d317822d7c132864b06c20d8c000816d02e237045d540018186379403a81af0d6e1ae4335866f0d3a1a2c0458001000600dc017812516ee2d0409c8b909bef193c325828705161ede04081c304c51a9e0e9864b016e0d84159837a84b71aa43b5869083a7074c42b8bfb00f22f046f2825b016e02e40d481a50342310c5c88bab1baa263407486a7018603240688b5f168230ec02080a30816108c2148c37184a13c41bf815907f61ab43ab870c8d4f03a402c80790c961edc05982470492055c50f86a70a1a19ac35b81b08f6f03a402c87b69b9301e4146836f019e37ca12dcbc10c96096c6e48dcc91cb) (ReplayFast.packedGroup 6 0x1dfc4808771067e0b243788326859739d401e82cb0c96242c2fd860f12d21dfc3b886f10e56218c08082f303ee2402431c03d1272218c09a893108de144427b486396f21e745b047a98e4e1cf43c2471b8ee21c6a165ce750c960b2c1b18361007a24e432881a1035226b45d442cb831a192c01e890b0bf6183c4b4877f0ee21bc41658343067e218c480811305e50b2e325803d12161ea419382cb059225924b4c9390ca225a44a78db10a1226b62868511127e24c44d0c4e30a7925a62fd86030c8e139427689311cee24fa3f1c377123507de19f82c9064d00f60fb832900791bbe2048c108ddb193c05e85c701b21792340c64b04c519be1318bec807b07dc01e86810cde2e5a340c20917362e742fd860306ea19141b38a671cde29b2337c1f903ee17163078603060507de01e86811cd22e6a01ec03d0c1e180c325866f03ee1a6c0d08361060e0abc15d8209134a17146d489a083ef00f433785fb0c061bb415782bb10ae26945cc81f7041219144d0857f134d07de5cb82951c6e15642dc85c503ed1bb601e866f0c1e180c3258361034a0c1c325836103522ea40d28b79031202e45c98233046e39940e98b95165200045cc8b6708960a64365466f8cde0ca45ce835306521bb415782b10c1e180c377876d84120c0a377c5c5123a2eaa376c329173a19bc307860306a625bc15d89a5060608244d08577133519be325896905620abc503866f0ed91af62e3856c8cdf192c51a8361034a171c00088ef0b720824517403d8c1e180c325803d0dde1af4337869b03420d8418382bb041228d451785c51b5119be13288570dde192c01e87e30fbe2e643768b97052a06ec33746ed8bf6183c3258233172a0bc451489ac8d7b1bbc01e83290eda183c30186ed0d791db62fd860f0c06192c181823305e219144d6830f146d1bbe37783290ed928a60ed8a288edb00f4377864b173a2e6c1ba8367140d19be33782568ddf388430786030c960dec1b08e65034a0c1a340c64b0342373201ec60f0c06192c3408981007a1a6c0d0830706c208243778dbd1c411bbe03f864b03420d8415c80bc807b00f4377877d0eda0d0458b4e778c5e143c3324b17962e1932340c6811ceb0ca45ce4e739822111460c4de780fe379a6e7c081036a098201ec03d0d030d4434083530d7a17ec30786031b9e0dd41818a67041229b43228e6f8af229d26e7c60f0c061bb611983028d7b17ec3078603172a0bc418182090c8a1af44f689f30af227e235ec1db06ee299a340c35106531a6c083c60f0c060c1201ec341064e0ca416582c9048e1a0401e8dcf165209946ac86510bf6183c083818105e638c45a188848d33099c5ca41079726041c0c481a516f20164092869d0d461da43ab86e50d8e0c546f0836f172e08dc5cd41078c1e180c325836106f608dc09c8306807b09945ce8b350d7a2d4c34d8b85176a06346e88b6f00b2049434e86a30ed21d5c34c86c7020e378401e8bdb046a2f2235ec26b04d22f2411c8bfc8d031bb45ce8bb501921a0234dc19f0d791a0670c805704ca01ac33f86810ed21dac360869b1bc22f6c0838b5304d609a45e4823317f9041e03f864b1ba22dbc083816d02ce05a405b8013013d374603f864b1ba1386603f864b005e00c45a98b6f1ba303c40bf81688ddb015c03c864b1b9e1bb41b08189034a06a45bc8ba917260324092869d0d461da43ab867f0d2a02cc2238443087a38645d146ed80ae0d8c1bd8b9301920c5437686eb0e6a1d5c34386c700d637840198b9704662e526e7c64b03420d840d086bd0f3a17ec307860306f60aec1798307041227dc2e289f31b5316e400048eb8852028a10acda90ddd077e150860b0c0639a44758001015208540ef421f9732167c5d14215854223ac0548e691302085410f822b17862cbc0228dd09ab302dc6e748eb8542192c4758dcc929b356459448ed8bca171a475ce690542180c30681a5035217241bd88ef0ace1314737894d045a23b428888ea9ce303a47044e6f845a23a2734ce690542183c301864b060e06946e64e6d8c16180c735c5710b9139a61508e679cca38826decdbd0b89399610485c89cc70f645f84e51888e110c728422184422f0a722c0d51c611e76078879c9baf02dc05c8dd6968739147318b4302de2d1a731c17702e22d8a722cb65172605cc5a44e439c8a2de40c58b7a84df09bc7218b4e9c3338647244e6197e633c45f8429380b60a4c7074e5f8102192c13181b51c0d39762028e490816396e017808c9cb306ec2ae82029caf1d9436241df8ada077a137c26f04d22f1272ac7650d05380602d82171c01394e22284491ca32f846788bde9c130164095c0b31c1204aa727c49d0946147c5f34e4d8b6e0ab2725c77d0ddd39260418cf1080a2d5c2118c289c8f033c0658b2a923b29b42dc891c9c8b06340c98b929c87099c5a54ddb97c215746134d499bb60aa23aec5f70c9a35243ae4e418ef6199271fc61b1b621dee3268d490ef51b0e6148e1b187119be366866f0d8637823b9c7730c9938f6025809e8ce719cc0594e3b9bd638c2339c6930ce61b141004e3983c208f271bc07900b606ec71182530d861dac3664e35831605c4059808d1c671a3c3b486889c6301f4020809e9c5f192c2db8a2e9bd719446f54e2d8ca2010402181849c5711142248c269c53))) (q (q (ReplayFast.packedGroup 6 0x196418e832316f6032405986910ed61c24200838387060e143ae46f9817233c42048b8907120f3c5c342a782ce069c5bf821d02ce069c0d48b8516f60da415343578172192c0da81bb04c62e02153c05702ce069c0d48b8500062de45bf8b7b019201dc14d81890172192c6ff86c90d821b1439a87690eca1a5c36d86f901660d5c1908b8104c6097c014826508120a9c5c58b83088a10e473e4ea1888a11247404d739ae6080274fc59f17d93a6e14e8057019602cc34786930ed21d9436d86c5055a07f42e585b50ab2247274cc28f0b92171c2ac85cb03fa35ce6b982ac9d1b098c5d84e8983522ed23afc7710ebe17da73ac26504a1396e3b286a11c09391e32f8bda9c33015c109803300d53746190835696cb03a403b86b902ad19be05c864b036a06ec33743e78246000c0d583e718262d9460683cf07c2303c60a84af0a6e14621f3c3d307ce374460784af18292d960018b9d01d201dc09181ab0192062405b805716ca049c34e87690d121adc70c81b10a42118c20584291cb62d4a70cc0b7017205bc0b88b6f16a6012421480a096cb02ec24e85190a6e30542508b65181d374605d83d307ba303c6068b65870e0f0235cc6ab0d521d943b586a10d72049c478c1b1093a148428c480580663a3220fc02f083d1c0e0648217051e19d2343c5590b91107e0b8808a83f32fec71b8bd482cf048c47740038c1e180c34d81a1061607e40d1869b0172395474c8167083e000a0b3c6510c06183403c807500f62ec45a78bf31cc233c44c184a3098a14fc5fa85271009000e74c8e5503f2068c0d0869b0312015c0b38bed1762032438180b30d261a1c3b2800311e11c0e72a8bb10ca2180c325860d053e0a445fd8beb0b92171c2ec85670a7e2fd42628bf10a4e128c1aa8a168d0f07e472a8bb1019206845f68e99031202dc05c80570c961a3c34987690eca1a2433f86b70d4201ac0928e75041e038c1b1836b02d22fac0b682c116ca099404541678d0e07e40d0818900ae059c0018e19024a0a5c70b41678d0e3a640fc81a1031202ec05c80570c96059c0b48025004e038c20481250d3a1a8c3b487570cfe1a54381806b0166083c14b8299041a304460c85590ace387c607468780ce032472380c11d122eca0b3c06702ce1a1c0d081671d3a05b474c81f90312015c059868f0d262d943b487651d361adc3508269025237445d94e9d852e0a345fe416782da3a640fc814d1452068c0d0869b0312015c32886030c9618340b38e8916ca02cc14b8299049e2ed460c85c90b8e17642b3853f1826131460785270946285a5b2c1f90312015c34786930ed21d9435b86a1024a04a40728b651ba3143c0d84b65969237445b24e89829a28a406480cd177a2d244c18e891775059e0b6814d145206840c4805701823a6c132824901661a3c3b4867f00d6083c1bb81669d37030474c81f90342062405d805701161a3434587650ed61a8434881290166127425182970532303c60c856707893a6672a81f9034606840c48057182e2efc5fc80c900f20a5c74c80b30d1e1a4c3b487650d6e1a841b48e749d33068c05c8e951d2f30d4611ccf1081230b41c483cf18453a562208445185a310c749c5670b913a462cf8c3496d300bc0188b4d1ba22da220fc443089610f42238dd50b92159c6138c29080a107c747c3e318353a36114806a9d170a7c5fd4e898b3e242c5e04e879caa193c2e585df0ace2fc46008bb9181e0a5c0658e8586d60ab2108c0b900ce2f3c67884090712084249cc56704522f320fcc69b03462e3c0d08b8503f22dfc49c8e258b92159c1ec8b889bff02e43258de103f638945c046878192391c5d9467580ae1a1c39a86c903f6001c00286748d4b38945fc468780ae1a1c3528dfe9d07112c6ea41f98d360684307860303f20c2a740cbbb19e22ee273fc65f17f52eb65d88e37175939d60c480b900ae192c09281af01c639d26f8c527016637c40d94e7d971a242c5c84e7b9cd22d1273cc443088e2e2c6788b889ceb05b40b44e139c0a384c35547b78c962f1c3db8bea9cdf39bc5d54e37838638da737c32117f539a603e864b04f2097a719ce330165096e19080b304b6055a732cbeb06422ff272ac08103a538f606b82c09c6f192c040827704c1388619081569b7b39543464da9864209425b1c46f0a1613da0b3c07f0ca2192c16080b701ae059c6e380f1030d2c5e327864b04c60a223cec69b0c1e180c0a0879d06091bc63b886f094db015c064818d035e049451ace130d7525960d08360807b25945cd822d007925964b28b63007a083c51a805f0086036c0384a3594522ca2517c49d0a322ea2514c231007925a606b827d05812596080803d0ca22594186831112d20604514837b14ea22842758105148d28a63288101007a2594188896903020bac5ca8a2909ca13b428c8ba9135a2d0c462850d119926b603e89ac945319440c0885111c22d0c4d6c0d704fa38f24b4c1010ca217ec301860d092a191c55b8105030223824b2c1010c1e17ec179803d12ca166c4fc496593ba17ec301864709ca13b44e985190a222ea249cc65f172124c65d283d31741242e2ec85c690c713dc3bf872b8ee21caa3f1c5b30ad90b2e5ce869b170900f6325803d12160b2c1a883530fc50b2e325803d121617ec3078e7505962e4c3ce896905e6) (ReplayFast.packedGroup 6 0x1d9434786dd01663a1c742844116a623ae4c18c10805b02dc05c805707c601ac1ec8c1b005a23ac5ab4bc380d21a962e485671caa398a225c64f00d217942e4856701a6172c0018e5516ce062402b86a5050e260c2258bf917e22fcc0d4822f08820a9c6a4444b8c9e01a42f28e550d4a0a1c4c185c90ace034c2e5800316ce062402b828d184a06a42258bc306d62e845d184410555309603485c90ace000c72a8b670312015c1168c2d186a11046a44bc3851a193c03485e51caa1a9414389830b92159c2e5800316ce062402b864b06f2112c1b583210556280c50383f707b2309a352c0690b92077c1bc844b06d6082411788e8889701a41abc5c90ace0f64607416786d60c844b140d380d2193c069844b0886111c6ea85c90ace179461384031d1d034e2e5800300d239545b3818900ae059c05482a70456034a0b3c00300d239545b3818900ae08b40b380d3054f3a741488bec845302cc6a4868f0ed21b6c7428bed04ce2f220b3c60d00d217242b386030a120694262822d1caa399c1bd8167051a2e045f884a306de244a0b3c00300d239545b381890cd63892069c0b30d1e1da436d836f055901a6001818900ae0a9c1ab81a500d2171c2e5822901a62e5c5d78bdb17ce394403b80c901661a3c3b486db02ce2f641178e8482cf034c03485c70bb20fa45f140d3845201a42e48559054e000c05c80570c96059c0698ba9177e01dc064821d0d4a3094604836b1d3206d40dd8bc2984b171c2e4860b0c0617642b88c3919e210e461a46a5831202cc34987650d8a02e43258b151c461a925e1c26317f1034e11480690b92156400181890172015c325821d01a62e4c06486c11786098c01481b508122c5403d8ba297872d9c5cc81bb16291b0622184471c29034e10e822900d217242ac85c70312015c03b80d30d821edc58a8443088e3a023dbc0cb019a2ecc2ec8bbc8d8302e432581b503763a32069c077043a059c11480690b9215642e381890172015c30586030c9603242b883b919e21b040da80050376098c730844301a51b062e58b1503fa10f422186c118621da42ec86db1d0a300a337c3211435059e11480690b9215641ab81a5054e059c0c4805705962ed43378c1700ee03243db8b55843a2c523dbc443088e30446788c0e845301a42e38357034a0a9c0b3800301721944325822905360a3c14a82cb176a305c5f68bfd04be39a42ec82b103062d4c29f8c13043a1eda114c0690b8e0d5c0d282a7000602e4328864b172e2ebc5ed8be7052e0a445eb8bd904be39a471b85d90562060c5a68bc30a7e2f8c11487b782e2149c42f406986ae069403486f98df20a7414f8bda8df32fa414d8c1880d31be41ab81a5054e000c0c480b900ae192c0348be917562f0460c8c431baa01dc059868f0ed219fc3db8bfb04c6070c70c8bd48f6f000c5d580770312015c6ea80b30d221dac36686a9016e02e419081bb04a209944c6815b09e230dc6788409185e0e2420fc3cf184901a637c8357034a0a9c001806917ce305c5d4841f17f20c843db8445089219de33b8c348f6f107c5fc81bb00062ea403b81890172015c05986910ed61b3412b859f1d2d107e0018ba900ee062405d80b900ae192c1318029036a070c2048bd3186a084c2228b150ab215741e18c2c80d31be41ab81a5083e01a45aa8e471cba37fc10b82130f6d39760d2865f0cdd37fe225818900ae01dc059868f0ed21b6c0d28b150cbe02e43258bed17fa097c13285b905512d561ab81a50006197c5ce406986ae069420f83790896000c0c4807900d22e5c5ce8b93173606ec10b836b1d35107e22586f9000602e420f8a29172e2d5410f8cf108122e841c48b87879e2e7a5aac003031202ec05c80570c96098c7348e37005206d45a38b9500ea084c58a85590aba0f0c5d0441f88961be40c4805700ee02cc34787690cfe01a420f8baf1c322eb220fc44b0df2062402b8077016601a434787690d120d5c0d2865f00ee02e43258bed04be39a4132841f16a50e0e32f8bec80d3112c37c818900ae01dc05986930eca1b14348876b0e121a3c3b4868906ae069405c838319e21014204840b170e0e2422689831bfe2d540348b5702e239725aac07717ba2d3401a8171011901a603b80570aba388c03483cf1c6a2d526ffcbb91bdb0f3c5db4b8786ae0694225818900ae01dc05986910ed61c241c18cf10cbe304c1e98c0e870701dc225864b0cbe2c7c60884f10b3e287c2008323863a0c8c32c8382870b192c1c28bb4926b167c50f46f986ae069415380030c96032406580c1019a2e4c5da8bbf17822ecc5a48bbd1cd2260c5d8838597760c842cf84f1143d0d5e15381670006062405c80570c962de45bf8b8f00ee0d5c73c83851702098c01481c316fa084c37c8b91053a24d458a80cb018239ec5c14935817615642ae83c317111be60b3800316f20a9c5c780b90c960e145c08263005210245c584f116fe070c5be821304be39e41ab80770312015c32885c90b8e156437c8b15051e2e0c2ec82b116f62e3429f852712692c566f681fc870b059c1538b8f1cf22dfc1ab800316f201dc0c48057052a0e145c885c90b8e156410e81fd0d921cd434b80b30df3032c0668b830bb22e321c2c16716fe0a541538b8f1cf2000c5bc8077162a062402b864b0df22e2c278859f143e)) (q (ReplayFast.packedGroup 6 0x26346e48c0f176a33c40b7817118222dbc5a9859f00920ffc20580a09b93192c1908b71143e33c4612c65f1d2126365e08c19131a0c84132815d000e0942590cc2517d90846190859f09e213cc12a82571642196c1a78e2a81a72e3c2788b8a816330bc32f8c2c807f0f640348189042206a40d3803f16ea034c5e586b919e23a4c739832116ca1b2c0584b65972211145c546cb80ae2d9235cc1a703520f6400180691caa2d9c0c4805717722e2436580e90d712f2e72a8bf11d262d125bacb75052e0a646078e9318312dd672a8bed17e23a4c5f740d3807e08440d381a907b2000c0348e5516ce062402b80b30d221dac35486cd0d9633c47498b7301a6055c00380e904ae2f2c5c840d3842200fc5b986930eca1a8434787690d6e06a4284818902aa0c840698bb496e71a4c3b286a11ba91b2e5c48bf1181e03a4710403f8422069c3658e79007e02c67508bc0807f01a472a83d9168a02c40a7815102da00b40018b67031202dc05d805702de05c401f843f088a39245c58b7316b2309c4d68dd7179e099401981b904a21b3c3b286710d420034723837d16c312741e0403f82e202c40a781510c96374c4c68b5f08720fdc1f7826504fa30ec508825517aa00fc36787650ce12d16730844517f51b2e10881a7035201a472a86cb168a23c65f788f0968b08440d481a70d9605440b683d9005a000c0348e5516ce062405b80b900ae02cc34886930ed61d9435486cd0e121a8449c8b7119e22d145e08e8917760fe42cf83fd04aa102c0448265014a2d225a2c15102da069c016800300d239545b3818900ae05bc0b88e0516c22d144d68e5c96e305b45dc816f02e22dc45ab89ad1bae39445e64939800601a472a8b670312015c05986930eca1a846e446cb82da0f64016800300d239545b381890b923a4c5dc8b8917e2303c0b8829716ae26b449c86cb179908461ec802d000601a472a8b670312015c7338e8b1cf606ac73c8001053202cc34987650d4208443dcce05171d084610880691caa0f6473380031cf606ac73c8001053200b47458b67031213c45ba8cf117761ee45c54b7587b2000c0348e5516ce06245dc87b91711084600180691caa2d9c01683d91d16062402b8e671cf606ac73c8001053202cc348876b0d9a05b40a8821116ea30b2108c15102da000c0348e5516ce00b41ec8e8b0312015c7338e7b035639e4000829901661a4c3b286a10d221dac36684f11cfa33c45dd816f02e22dcc5ac89ad0422375a73ec14f03122e242888e469cf701a401683d91d163954733800316ce062402b81a51cde0c8414b80b31cfa1a443b586a90d9a39e40ab800704ae39ec6168c4319e23a4273dc3d91cf53a2e7408e83185a3a541514e818b8e3a4c2ec8c2d087a30a273ec16d00d239541ec8e67034a39bc14b832100062d9c0c4805701661a443b586cd1cf239f46168c4316eb2efc678816f02e230d45ba8b5d0b3e375c13282549cfb39bc73dc4f10cbe374a73cc3d9005a01a473ac5c71d2617641f48c289cdf303c60b8cf109e23042733ce6109e22fe2478cbed05323062069c0d311e2391a5bec2250d95201602b8b45135a20145be421184ca000c0348e5516ce094412a81b917aa167c1084c25984a2fea731c40b08092dae5d8816f16d539765c08b4516fa375c728c1b91ce9391e02b81269c5706fc0de875c9c4b01a472a80031c2b28a46ffc21f175510062cf84009bdb197c61b4dd5800601a472a8b990312015c0d38dc99c0a2e02612c65f17f12fbe14b8e8a97870f3c5f7491d893a21c607481268d0710245f945d19d122efa016c069005a17445fe868301511746034802d0ba2377c60586839d260f6460045d180d239540168beb052e000c5cd8321163a2d9c0c480570c9602cc348876b0d521b341ec8c0119e2300c7498c0b0b3e287c12b82550cb613cc00381bf037a055c2ddc34f0eb90fe614b83210012002c0ae83f904ad0aae32f8c08805b0aac03485c90ace00b41ec8bb8855700b403480a9176a16ec0348e55015200b4001864b17822e4c5d883790642281c2cf82aa8b7701a401680a906ce2ed2155c0b9177633c42048bb9071237b2151ccf1186900b61b7802d00d2171c054837905560a8c72a82a700062d9c0c480570c9e192c2e885bb17562fec73781671406281c143822b1bba21c41fb8c3b130630da2ddc00300d239545b3818900ae16ea2e8c00300d239545b3818900ae30642ddc5bb04563772151c5c70546173460c42a385460a942e380691caa000c32585d1140e246c73782091239174615282650b8e01a472a8003031202dc02b864b0d06280c2db8bab17f626341348b5f0ba230ec6e4898307ee30da341c5c7000601a472a85cd1cdd0aae034802d0b8e02a41bc8e550006192c155836f14b62824539824b17f62e645f6865f02aa05445fc81a714da2e02155c0691caa00b42e380a9054e0de4001818900ae0dbc5b3864b0556282453985bf1cde3062016c64f005a177a225ce2b185e110461b40d3982e069c5c2402d81a6000c0348e5516ce062402b864f0b92159c2f2844b04ca2f0c14682690d0606a41168b5d005a260c33f8c350ed23a5434780b28d0708b42258bc304d2099432780690bca17242b3802d08962f0c134828d0c9e01a42f285c90b96000c72a8b670312015c33f86830ed2) (ReplayFast.packedGroup 6 0x300c327864b0dd9089627883d91cc10876325808104c60074126402d80061944327802d0106101420485c7003e0e2411280bc805b00b414b821c8e0f020c00f84088ddb01f45ac828704d21eca346cc0317e60d44327864b01b22eec1bc868b96b20a1c1bfc26902cd0936327864b0102097c13180bd038624e2112c43701ae179210ec4f1032e01dc02b8c31019a10f405986930eca1b142e4855907a6309c7498be1043a388a016c4f1032e01dc11288eb005a3982112c64b17e602040e98263036a070c383406982a605440aa824d00d22e3c001864b044a305c1b0836314da2efa112c64b064208945fc801d0032098a034c37f0006171c034868381061014204845d0ce3007c05e437f8c9e01a404184050ca210241c48437003e000c05e82bf81ae1bb2034c06909e209340aa81510006192c0698c1106c20d8c5368bba80d313c4325832100d2007400c801f04c61a0a126c15102a6000c02b864b00c209341128c1706c20bf41b18be704320afc2e385c90b9617642ac867118110afe10c80030c960d8402b8c39019a0dfc15f8c3486ff30e403b843906fe2fe414a8e0e86ff30e421c83ed00ee0534328864f0c96020412f8e5f181239a41578b5d0866060c207885a844b01dc001864f0c960c845fc808103a6097c475826317ce30d40da81c305362f4c1098225131a30e2112c057019a10e4112424d80c2000c02b864b09e201a41268e6f06c20bf41b1837f16e6171c2e48cf10b9617642ac8be1043a300c338c0cb051e35ca1bfc64b00c201a41268e6f00060d84278815300ee19c434582bf810602f42e382bf06fd1a2e618843d16d519c6126806100d213c40a8815310be399c21e88eb18610936030806909e205540a8815300ee015c1dc844714de2dc42268b73070a3044060802f01061014204840b06fa0234346868b0eca1dac3388691001a09340594b738c16180c2e482fd0ae12dc60a9815109e2018403483b9088e29bc327807702a613c42238b6b010610143288409071210dc0308003017a035c1e9837f18252dae02b8c111862033417e8be1052a2c860dd821911c929be030800310be00fc5f98865810610142e3845d0179217e03080030ca2193c42f8083080a23ac2048bed071210dc05e80d706fd217e03b814d00061944327864b17e63044618808103a6097c1b080cd04c62f840da82191c0e300c73482b5055e060c21988650a7e217c229885a80d313c40a980770006193c325832100d2399c04081d304be098c0da81c311d61c1c4c6c5c7017a176449cc0d9051523ae32587b78102098c01484088e0f015c6188be1179e033421e829b042608962e48559162901a6190802d888e0ee4278807700ae00b4226803f17e62ec41128083080a0324017840b1c6a0a4403485c6807f182c301808103a639aa016c4f10ca2193c325802d010610142048029071210dc04283d304c60892016c3d31861000e001802d01960304066803f17362d1c5d2898312163892365c49d024d1ae62e38e931802176461445d19886128c5c845c196be260c61d4385982e304c5a984f111d508965fc8b4f17ea13c44c18bf280d32fac2ec8bf4807f00b406680c1019201a472a85fb0c062ec45a48bbd13062eec01f8bc10b3e08941a885d109e21914577858f15c1089601680c901822d240668bbd130601a472a8bb1007e2f043078603070a2efc0d38304807f00b406487b70b8d00b6034800307b200b45d08cf11d263892016c03f07b2000c0348e5516ce062402b864b044a06a40d38b751cf200b435c8cf10b821c1c354876b0d2202cc5b28e730642287c36585bf17811c1e0ac815b01d20c845c245c180d20f640d48b75000639545b3818900ae2d145b980b2805b39e411281a7035200fc1ec800300d239545b3818900ae170401683e719e22d9473980e90642384c0ae43e7985e2ee4225843f02e23922016c16d0b8239e403483d9044a06a45ba81a7007e00b40018e5516ce062405b805701661a443b586a90d9a1c244c6870719e22014074815d06420f9c5da4805970a2e2c1fc84008e0f303c1908b708b8339e403483d9044a06a45ba81a71caa2d1449c4225807e0f6400180691caa2d9c0c480571cf220145ba81a500020a645c08a6f044a384c0ac422580d239544028e7907b22dd40008299176200b47308e8b007e000c5b380b70172015c0b68b6b02e22d3c4d68049178a02840198225081601ac33f87690e0e17041ff48059cf201a401683d91d1600fc0018e5516ce062402b80b30d221dac354870916420694000880502b200240748b89170233c45be4805800601a472a8b670312015c05986910ed61c2401f802d1b9237546788805001203a45bec401171520166ea8cf1005a372400180691caa2d9c0c4805701661a4c3b286a10d221dac384803f100a2dec5dd8401024e1274710480599e205b400180691caa2d9c0c4805701661a4c3b286a10d221dac384868f0ed219fc01f802d02e22014723849d1c4210045ac89ad16fa2f3a710c0bb06fa0f026eac16d07b200b400180691caa2d9c0c48bb9171205c45ab89ad16fa2f326e4c16d000601a472a8b6703122ec45c08171169e26b45be8bc496431a443b587090d9a1aa45b381891b92056c0ac800916420c846078c1919e210046084dc9831202dc05c816d1642)))) (q (q (q (ReplayFast.packedGroup 6 0x192c13181b51696147c28d821d00d12d2e34987650d8a0a7c02b8c01042e07ea149c29f00ee065402b80b30d261d94362868f0ed219fc1dc829317c2376c601821703fa0014035429380ee000c149851b07ae0f4c590cbe50a6e2f8a149c38100ae02cc34987650e02000c590414f810201dc02b80b3005a000c3258e371cd2097c1318265003a06d40a78b150526309a58ac6510a3e146c05e84af01be150a149c6910ed619b434787690d1201dc02b8bcd16ae00cc149414f80ee015c05986910ed619b434787690d122d2c0198b1517c22d341c0814e962b015c2ae821316292d2e348876b0cda1a3c3b4868900ee015c5e78b4b070200bc0a7c14f011523ae14f8077032a015c05986930eca1c040018bf317ae2dac5f88e1b11d62e025b5c00300ae0e04590c55d14df0ef44c6c49d0a3d1b7e01683f306a2000c307860317f602040e986df1273112c483ce1b06151b7e5fd808103a60d4437c819500ee000c36f8c2f1c362e44475c51f01d2127470446df80060f5c1e98c3f18761b7629b851a83f31a3c3b4867f17f602040e98be91c3207e21f9c6a500060654069829107e6167470d868317ae2fac5c08697842e19d22cec211007e2fc2108c3b908820842148c29105362f621f9c00301a6065403b805701661a4c3b287010d8a0fcc34b86870b391a5e28f849d032a01dc70d86831ce22e02341c64f0b8e08742f2459d80ae192c5ef8bf1180202041318217036a07f21f9c0030a3e127402b83f307021a1c1de442597ea14dc5fb43f38772084601f8bf281a7147c28d86510c16180c2e385c90bb215c4034c4af0a8500b603486ed00d200b40648bbe805b00b40348c43186a111403b814d00ae084460b82bf17f20a641f98be705fa36fc48380d287e700b40348c43057e2fe414c838580ee015c5df818b16410afe03b80570c9602040e98be704c60a740da81c317a6084c0fd86c90e6a1a5c42f80b2842300b40348c43088a01dc02b8195053e02cc348876b0d521b3415f8e5517f2167c190821104ae001c0ab42bf805a01a4621844500ee065402b829f01661a443b586cd17ce0afc5fc859f064206ec12b42bf80d22f9c0168c43088a01dc0ca8057053e02cc15f8c09042e0e142e783f31871101e2ce875c87e7000c10e438581020a7c05986930eca1b143258d4904ca09840da81fa857f0204348876b0cda1a3c3b4868900d201dc02b864b1cd2097c1318b5d04ca06d401782938dbe022c1f9814f829e0032034c02d000601a415f8293084a1a0c06480c1019a0e1420380a88d070afc016806905261094432829901063a0c0cb807700ae02cc34787690d121a0c0548bfd1cde0f4c34683848d0700b47418077032e0afc0348293084a219414c805701661a4c3b286a10d1e1da435b80030ce2263460982fd0b8338145c64425832e01dc21286830cbe3a0c14b805701661a3c3b4868919e230bc60583d301061704346c2691cc61b7a341c65f11d5109606080cd0cbe1702149c06900060a4c06480cb019a1b74203c67117790a4e15f802d080e219414c806919e23a0c0cb807700ae02cc349876512720a4c36282990106000c28683d3084a100c34184050812007c05e868d08b616f42dc8afc852721945ef8293180124e60168e8300ee065c15f840710ca0a6402b80b30d261d94362868f0ed21adc0348cf1000619c449c898d99e2000c325850d07a6303c1b0836303662ee249cc425185119c60418670884b0a6402b8e5917c5101e0168069057e065c03b83210cbe101a20fc38901ae10da203c407018203342e0440797d206ec14b8cf101063a0c02b80b30d221dac366825111d6302c20f826907122d7c212840691d733c4617808300060f4c61d867181be19c420442bf857e23ac03448e58b6e16e4717815111b521960008c18857f01a4041840907120afa36ec6dd1306301220fc41f185d1b7e017808e80d300b42788c370dbe2fcc14c8e83032e01dc02b806901661f6e0648bba80d300b42788c370dbe2fcc14c819700ae1a4c3b286a10d8a37b40348c108dbf00b42788c371d06065c03b86df019603046018e6916b10a4e10b82928dbf015c325808103a6098c5f0801d005206d40e1829d179e084c58a85590786376a034c0690dbe2f82034c05704323782016c02d00d21bb60418c228d9f020c204801f10c901a6376802d186a01a403b80030b8e1764604821d17f2217c146822f019617242ac805707b230b47498be70376388c58a86c507ee1d9436782568ddb00b461c86ed17f21f6c42fc18b177d1f6e2e48559005a30d421c80cd00ee015c1e98c2d1d262f9c14a81bb16a91bb62e380030c9e192c040825f04c6007405e82b70bc91b7e17e8e0501a51b7606580c116a11a3602b86c5079e2f745ff81bb042e07f215fc4f117863982156c1bb042e2392016c4f1032e01dc00180570c9600b415f85c70b92172c2ec8559043a1a0c6088bf318060d84065828d045e0d8c15686dd0dbe1d9439a86c50d2e388c0598be1088e3a4c61342bf80061944327868d01061014204801f071202f415f84368d1b171c034802d09e2000c328864b182230c41b0868d044a14fc5dd85270fb51a3632785e4844b26046be402d89e201a4001802d0b8e176410e82250d06093600185c70bb20874346824d017a018c0328e6c849b) (ReplayFast.packedGroup 6 0x1a4c3b286c507f2000c325836106c60f841c282bf17f10fe602b821903f637840db8bac87c301dc02b829d1be10a8e0cb885e85370a546f042939762034e29381b281630fa40588c1301be00b4001890b10ca034c607806519e206c660880bd01d7020474f881c81a721945ed860b0c060ee42ae8575102a206405e40b187d2000c307860301d602c406981b104bf241c0fcc0030a36112c61484030a6e306c1f08c2a8363000c28d83b90892112c61d84030d5502c60768e831886112422282a3016103b673685c719e2176461c8443186103ae0ca83e900ee000c02b80eb01a61be405986930eca1c0435080ed04ae2dc407583e9032a01dc02b800301a61be405986930eca1c0435080ed04ae1a3c3b486b70cfe146c290860f0c06241c5dc81b11c3205b40b88bcd135a2d5a076c0030a3630ec14983fc81d706541f480770536190c0ca807700ae0fa414d86f9016600b432580eb077233c407681f90642309450f41f980ca000c32f8c3917f2037c51840ed832a01dc02b80b30d221dac38486cd0d5200b43258c3b03f2374c06f832103760fe41fd87d702b60944205808902da09940528b5e81d71be401680030c16180c3258575016203ac2ae881515ce2874190865f0b6e2fe412f8ae881d71a443b586cd0d52065401680770c96310c59181f9064206ec0ad815d04a2287432e80ed01d60d3c2ad875c8537000c73685c700ca176412f8be317ea0a6c0dd86de8b4306ec50f815b02ba09442d0865d01da03ac2dd4a31810202f2508c083080910f621e84390ced097e325808104be23b615b80bc8cdf10041fd8bed081e39a45a9464397ce197c5f44069889a194429f802d0c96310c5e081f90a4e19ba016c003005a02fc06480c1006b2d2403e8df4805b000c325802d1b9a00b45088e5507b200d46078bfd19e23a4c1538e730c8500b650883e907b200b4001851b0a3e019c47682fd00d214dc0a440698ca201a461448ed85420f6450883e90d72000c016851b0fc200d473988ec942300b4001851f0c1e180c6d94939800637e248ec543095e2fc45c482991ce123b65ba864291cb180c3068e93181e0bf444ac4e309811c0e28d851f0ca2183c301854309620c1a321c3d9005a000c28f849d006a01dc02b8c0f1c362e14074819302550f9e32788ec87bb05340c58e4305fa2ed21bec4e30a85095e001851b04ae0df41c089770379095e22480030a3e127428d8057077a0f5c2ae8b20829f172c2dc864b1c5e28c201ac02d0006183c3018351006a02fc06480c1169201f41ec8de5120e2ee2053c6a90d9a1c240534035805a000c0a7832104ae0fb40418cf1080a146c01a864307ba1f841f3891d162616fc6e943e78c9e113421f88ed1ba50f76041802d08120e246788c1b0006146c00f8245029a1944327864b07ce1c0c60083dd1c92021413482871772060c0b8886a87cf020c2028cf107da0534328860b0c06192c6e98575087e3924614808508b20f9c0c188e51129190e01a802d04ae10ec04184090712000c321851a8d5714dc1eb83cf184100d6016800304ae146c0418409071210142058cf1029e0a5c0ca807700ae02cc34787690d121aac60d80350fc230041ee8e4904d2023a3f0c08308120e2400f84050c9e19c405e80d71abd1aae1e9864387ae0f3c61085371839095e0a78321032a00b403b800300ae095c28f851b093a148432187e1184e019470d8b8b01d2049c34e86a10ed21d9435b86ab02ae2eec0d9817106d62d64601807d16291f86016814f04ae190c001851b0642192c222843907de0fdc50887e10fca24e448e8c3b1633116c05e491d8d720a8448e49398c961f943f0800306a2183c3018b190e0624e258cc3510006183c301890716270d443258c0117720de4507c36b140d247632785c711d711642f247038c16180c2e48b150ae1190e001851b088206f212bc14f052e065401680770006015c05986910d261dac3b286a90d9a1c2435083d904ae029c6138e1b123a2e2a12bc3d9029e0a5c03b819500ae02cc34987650d421a3c3b486db06a200b4001851f093a0ff42e182570e06309c70d8b8a8b873a4c2e385c91cea30041178e8687fb000c28f849d00ae21c44754257805a000c28d85210a3e12740a7829700ee065402b80b30d261d9435086910ed61b3434787690e2e0c8428485fb0c06192c5b881bb04ae0fd438188eb07fa170c2e58457162614dc22c8643141e160c5094b138d862e321fec05707f923ae6178e1b17211c0e0ca80771ce11b7e02b85c907fb15645aa41bd87ae0f4c61985371861029e1908297032a01dc32584f307f2167c1fe82570fca09542058007037206fc0de82650cb6055c0b6834f01121d745898b190096029a149c53707ae30fa0a7c02d0526053a212cdbd011d0a4e04184090052192c131821d87da0874730414f832a00b400183f30dbe053c224844b088a2d140328e1b0102074c5b28e5317761c0c58a8c02829f1b7c14f8195005a01dc001805701661a4c3b286a1029e39541498bf11c3624745c042939caa0876001851b07ae0f4c212414f8dbe0a7c0ca802d11d6053c149802d032a0a7c03b805701661a4c3b286a1043a2dc6001805717be386c5bf891d923a147a10ec29f00ae08740594b6b8b6a08021e1c55907852d2e02b81291705087604080030ca2)) (q (ReplayFast.packedGroup 6 0x2e0205fc009175602c632f8ba880d3242c00480030ca2192c1f48ba5007f01fc6e0816b003603c405e80d7030d00d600480030c962e745f6807f1c3a05aa016c199033a2e3c34d8ba88013002406080c9017e000c01a400b819a03245de400981620024034802d0c96002c069803f01d60c8450f85bf06f22f041b58a0281d700240698e8307d239cc4328c1719e211240fc40d38016002400180d30b8a018c74986cf01d6303c2208c1081d7171c00186cf005a192c190824d143e1f5c1f880bd08ba2832069c06907cd002e00483e90006183c301800b1d0602942248445168a02040e9825f0ced0296307860317f602040e98302807f377c605400b801201a4001868317da002c73083ed08860fcc5fc400b888e084410e8bf8801301a449c803f07d201a401680770006015c06985c51caa0a9c05986910ed61aa43668709053e08ac155815b182621946078cf1182203ac2cf840107fe0024005840b02b2094c0b6826504d22d4c06c80a482b70a9c06980770c960c8450f87d702ba056c149800701ce03a40b6825104ca09a41338e490532201432f859f0646386c61342ab84560a7c1f480d300ee015c01f80690b8a395415380b30d221dac384868f0ed21a2401682ab182621941fc8c110106260c3468b52855708ac14f83e901a601dc02b803f00d2171472a82a701661a4c3b287010d221dac38486cd0d5200b4001864b0642287c3eb815d02b6002400380e702da0944132826904ce0a4c14c865f0b7a29bc201429996ee2d7c5ea804f05310a4e3258a1f0c9e17841498c3a84570a7c069807700ae00fc03485c51caa0a9c059868f0ed21b6c0168bfb17da0a9c1ba83670456393452c429f81a601dc02b803f00d2171472a82a701661a443b586cd0d521a941ab806300d200b403b80030c960c843eb815d000e094413483e7017a036474983d916ad0a6606c809e84c309841328d4884af015c15640d3832a062c5da403f807e02c60348938807f01a403b805717fa065401f8c0b053e02cc34987650d4202c46008bfd1816065415540b180d22ff40ca807700ae00fc605829f01661a4c3b287010d221dac38483e9180a000c0588e5501a60f5c20186dd180d02c66058257053100fe1f4803f07b21ae201fc06917fa065458e802d00ee000c02b864b05222f6405986910d261dac3b286a90d9a1a8401f8c01165a1a0c1c18beb1cca1684604403f80d22ff40ca802d00ee0ee401f8e6502ba0f5c07380e901610aae15583838006147c25c849d16950a665fe82ab18150a4e2db8a20836330242518b8281a72ff432f8c0a81632e0c603813b16d901a60168003054202c40318e5500d2034c1498bcb0d723a0c14c8865088a06c406f80bd0b7e207214cce83005a000c3258323064207e43eb8b148527034c1dc8441088e06c4338890b089506c661c8c310fc2146a069c43b087e10e421e8dd30a363a4c3f08c2680d302c406980690162395403182a1005a01dc0a6800300ae194432583d903620d841b182fd0d7200041c1829901661a4c3b286a10526037c33880bd00fa20740c1859f0f1e2eec0b88b588707000c5fa8bb11702037c07480bd14da01f40b88b4e8527015c2e041b187b201a40588e5500c60a8401680770006015c35c8b7501661a4c3b286a103620ff414983828363304c43280df0ce206c2149c64b05250e0e1c18bfa87bb192c00183610b8e089415d855a85270c843eb865f017a037c61d4069816201a4069c19507b901a622680b11caa01dc001865100d20d4417e83d301a616ec00082930a3e146c24e891c852701dc02b8bf905260a6470b45bb80063a4c616851f11ca146a069c3d300d202c4001864b05fa0d841b18351089a395401686510a12034c29f88651d26171c5dc82250a4e20422adc2310f4501a60588063005a01dc001805707a62dd4059868f0d261da43b286db0d4201a42e183fd10ca305c6078cf1162a03ac60843fd9caa018c01680030c960c8c28f851b07fa1f842ad8321143e1f5c2cf8b15184d156e24e805717e212e44388b808647192c6168bf9188633c41908935186901a603b805701620f4c5ba80b30d221dac3848e55005a192c2ad8069163e2fb44328c0f19e20c8c608455b9cea02c2201c02d00ee310c5fc86ed07f230d2034c5090cbe01a2149c0570f71034e03b805705260a64059868f0d261da43b286b70d423814069429380ae0a4c5c08e5b0d750fe61c0840081a7034c5bd43238b3e19bc1918a1e86ab06540cb8c1681db113432885270a7e03b2151cbb5052e2ec2076c64b14362b64127835517d902c6001860f0c0602c418382a3057e0f847368e1b01d90f860008e830892111436186710896386c61a42bf889a10ec381843c854702c40018981005a0afc1518be301be19c448580bd17c20004040881d0b3e2f5a151c2bf0162000c4c086030c1e0c1c016860b07f200041f0818b05462ef428f84b901be2ee42ba80bd0aba20621f0c0b1005a0fe41f0800087f3192c00183f906c10afe32580b100060d840168651089a1c0c29f82bf175e2f9c2938ad9102208942e38adb0b6e000215fc2a30c96000c1b08351005a0afc43283f98b8e089415d82190f450e1602b838487c301dc02b829d01661a3c34987690eca19fc3628385843201ac00281fa857f0a7403b80570166) (ReplayFast.packedGroup 6 0xc7c18d84f30cb6101a016cc430ca214fc0168c3a806337fc01e402d8c960c8432f8a1b0a4e2f0200dcc1301a22ed2005c0031656034459e400998260f446074003803624e401f801b00060bf4721800a8007006c49c800b015e0024001860f0c0600c4183869b172606445d48e1b174239b44c681b6801700b4005403199e20024001860f0c0619c4183869b1261002e00d80091452000c32580311caa0d841b182fd014a002c3ed803300fe37040b5815b02da038c485819d0b3e0002052c0311caa029405680670f3902b6325801b00060d840048a2903a62e64146824f04922e6c2e38225056a1eca052c01b0006192c1b080a506f600fe001803e814b006c01882fd1caa00245d181d316ce2de40528b9b0cd611047498ba0814b000c00d864b06c20d8c004805712162e4c5d2843901661a3c34987690eca1adc35081b3025214842938a2e8063183c3018031006a00ce0648009172500c63078603006200cc01ac69b060d00ce056800917462e5c1478295053a2e6c5cc8bab1c6e39a442b890b172a2d1c1328ba5006638642078424806300c449c801a8063006c0048a290006015c3078603060e1a6c5d18b9700f600c405982bf07ee0f741f040318d1e1a4c3b487650cfe1b141c2401b8012000c325801b173a01fc0b580270dde002400d82cb173a192c03f800302d6038c01a815b145201ec0188bdb1caa2fb4034859f10ca02fc0528057016202ca05fc4411d26303a058c05711e500c6004801b059600c4052c18d176900c601a801b17fa00241658b9d0c9601fc001816b01e22dbc0ad8e010cfe1da434e868f051e01ec07180570166049c221849d0a3e305a00dc01b005b33c4004800312ee009c1c48dc7173e0f3c5d0401b801228a410f801b1caa074c34d80d3043e006c72a81d30c9601fc001816b01e2038c013803502b61a6c5f780b100ae019c0168c2717162fcc03c803101663a0c0528c348063018c02b86930eca1a84018402d843e006c72a81d30c9601fc001816b01e2038c013803502b61a6c0048a29017e2fbc058805700ce01ec01680b30896110c2228c43014b147c2578142805b00245148e55019a018c02b86930eca1a84016859f17e200c65b08126805b1a3c3b4867f00ae2ddc018822f00d5006e058821f006a1be4016869b042600d410f80b10df200b40ad869b00360874596401b843e1be401a80b1005a006c12280cb088a0292065cde704ca01ec325807f000605ac0718dc102da056c34d805701661a3c34987690eca1a2433f86a101d6032c0958b6901162d34035827b044104ae03d805701661a4c3b286c50d1e1da436d8265001228a410b8b6b0551032e02b81251705006e325807f000605ac071802700361a6c0fe8210805b00240018bab03a62e6c5d18ba1172e01ec22280cb033200b470d8b788197085c0658081001228a402b864b01661a4c3b286c50ce607ec2da81b504c102c610f8035001228a40588e5503a61a6c0ad80d303a6000c5f783b9089604ac0d881bd0a3506c6325807f000605ac071869b17de0024514805700f6033405986930eca1a84365851e8257074c325807f000605ac071869b0772112c0048a2900ae04ac03d80b30d261d9435080cd0362167c2e881268363015c3da8bf8819b03345c8412b80ae2fcc5c58c3500f2128c09540bf98062fac2cf8c0a8163087c01a86f904561a6c1098035043e1be411580030c061a6c1dc860d0162087c37c8035045601fc34d815b0c96000c0b580e30772112c02b824d01661a4c3b286a1017e087c01a86f904561a6c126864b00fe000c0b580e302b60ee422581f903610936306860307721314305857500f630dc5c58c351bb6128c40441f9842e015c0fc855d0ce506c66018b83036201ec704422b8772112c0048bab17462e5c115818f172508ae2ae807b00122e6c10b80cb00ae19ca10fc0350012000c32583d90456018c1f38e93174201fc6e0816b017a03c410f422b806a0f64115807f00063704325816b003603c4001864f0b8e02f42f2821f8ca2087a115c2910012000c5cd8ba317422e5c06582170456147c25c8b79033219d2115c00900061a0c5cc807b1736032c0168ba90d82095a10fc0d9030d08765f086971715084e0cc818f16f5056e06480cb176502fe5bf8e4f024d02c628f88950a3501a674e82a717d500d60048a290006192c03480b1173a219403f816b004e00d42cf86ee806b00d4058c0690006194432780b11caa00fc0ad81d3089a020c2028409083e3792058c0090006192c05f80b1010633c42048ba1004e05aa058c0bf00d2000c01f80b08423015c5c88bfb17d230bc0cc81bb01d61a8c3ab86c70786080a0fec64b00fe000c0b580e30d360024514805700f611142cf8b81024a1a8c3ab8695016603245d840b18012000c5d08bab03a601940408b15016102fe0048003017e020c20480270712371c5c340bf800602fc28f849d0a360ee403486f90c0618340db869b112906de1dc844b0012015c5d58b971746074c2ae83811c6e0ef45ca8705036e084c39a86c903f902fe0348003007e02fa0fcc64b00fe000c0b580e30d3600240168b910ba238240648bc0807f1944325803e83a7002470a419d970229b45d8415b801228a40018ba5175619c410f40eb80ae04945c840d383322e445c580cd8b3e))) (q (q (ReplayFast.packedGroup 6 0x1a474980bf181e01741f385c70b960f3460680471aaa083c11a8228800f00141bc85c51caa000c327864b000e2cec6018bbb17e606741b58321140e06c40048c370b6e177c504400980823954031864f1d260f9c2e3803f1aa608d41424007800a0de42e28e5500c6183c301864f000e002401680dd00660c84053803900e208d42ef828508ca032c0668e308197194432784350412355a01cc5c5000a39540348379000e002401680330642029c225803901ba193c0658235050a38c4301860f019b37ac18240cb800e0c8405380d280730c840ca8e5516ce182c30180d3041e08d42b580cb00720332069c0dd1c15033632782870c96302c5e0826f02cd023e0e081f0806703740ca83791caa01a45b380630c9e2fac5fd8bb1088a033c1b58033008201c410782350bbe17343f9822880672ec458d86510c96060c0e98b4e805b00242e2800506f2001c0ca8e5500d2193c01680330642029c0478235050a033407580d301aa038a075c439088a30ea071c6510c9e01f40518e31085a06041c381150765034e2e28e55000a0de4004803306421944327864b0866034c3ea87df07ea1f4a069c5c51caa00141bc8007011e08d42fd86030c8a083c0048033064206540348b670412034a066c5fb0c9e0a143018645041e2d9c305844b0ad6032c06980d51c6219440c086030c1a37ac09f84c10199034e32786510866034c01cc14f0071023e2e2800506f2001c72a800900660c84053802d00c601c432880b702d500ce32785e10c962fac5fd8b1b17622fd41b585cf14e6296c0198a08805b04ac016832118122efc1b581fa801317140028379000e065472a806916ce018c749800901ba171c2e485cb011e0c8405382091aa500e601c80e3176603145a440e3819e030c5a840cb8c9601743e88e11180100fe06e86510c06183403e8e31014606046f58459027e00fa01cc0b30d1e1da434480cb17662f1c5a88171007209ac04540cb84de3522053c6510c9e192c02180411c5a011c5a184351122224c1fa888c811f2fac5d8859d17e2033c02e80b30d1e1da436d8e85041e088c6fd8bc4803704c40d54009800a0f9a003ce550006192c5988b331656066419081b706d63a4c5038a0307ce2ce41fa89fd08520f3459b40058b8a018c001860b0c06006c0028007166a08dc04780071822171472a8bed000a21942cf8003166a036c11b8bb500c637640754007800a006c2e280630006182c3018007167608dc004808f814e15ac10680151aa900260038003167617140028008807f130428c40078b8a39545b3801b000a001c11b8063007e029c06d8237011d029e06d86510c9e01c400880170082011c58a83c1086a145c231408f80c6182c301856b01c6083201fc5c51caa2d9c00d8005000e002632785dd01b608dc1bb82c4800f065472a88f100c6000c3258b41166211142cf83210fca287c3ef80a70ed61a44059800b015a069c08340058b8a242c74980090b8a3a4c485800518620f4461340058b8a006c2e38e93121639545b3803f046e036c1bb82c104220c840ab8005000e085c5de40079216036c11b80631bb20642002c321052e0994076819501661a443b586a90d9a09546d48007000a06e40ae83f5011e084c065821787a22ee2109cbd104fa2d6a0abce930c96016402e87871712069c6f240cb86420a5c07681950b96032c059868f0d221da43b587170d521b3412a8da9000e05740ab83f5035a115a108ce55043e2fd20c8c0d101862d6a076c441087230a2065c297032a064201fc003167a0f4459c401b8b8a39545b3806300060d540658b3518222fb45da8c17046e036c22184f100362194478859f103600fc60783f90e121dac34880b3018637645a9401b982e110c0018b35176a39544858e931826006c60780ed0a4e017405986950eae1ccc28a84a3093e2e1409e8c148197171472a80cb186a2fcc1908ded00062cec61a8bbb0ca2180c325860d12163a4c29f8c310a4e286c2888a17097604f426240cb8b8a3954065837704222efc5fc832106d207ea108ce7f0642197c0fd83691781032e1aa85c51caa2d9c2fd86030c96242c06580db1d2608441098217046e0ddc16082650c8a088410e80d117622efc19084f11446280c18989048443192c5de8c3917ea13c419083691405087605986910ed61b34354821d07a230b210ec4f1043a087e1e88bf0843b0c846d4800702b9085e14b82a317f22fd427880ec8427110474042118ca214fc325805d17e230b46148bb90642149c3ec40cb80062cc419080ca83fb13cc3ae41fb8c96280c50384f103f3167c62141d382e2226c4458033114106f602d8202836f000c3258b4116622cac2cf8321141d0666327828700062cc40cc8b328363192c5018651186a14442868a01134228120cecbf31806193c325868a8333000c3258b2b06fe2c920c8c0b30d2a1d5c37d8dd082d7146c1be851e82b7035471d412b8ca214fc5f58bb117f22fd41b584f10a4e2952075cc13182219443278b530866060c20781711155038e00a807081a7193c2ee8c3b16be103c542402d89e2197c01640cd8a861462065c6510a7e000c325894d167e2cf45958527143502c62378d4e815f036c05e40ad81be02f2052c4a314f5023e719808e807f000c59a83b900ca39bc0388043008238b45a188c48067) (ReplayFast.packedGroup 6 0x121631e84c489070b3421e44578c7a0c12225c47102cd11260fd8445844216a2221c47102d510fe10b86d0887b18f409a83048877189c32b4439898e14ea214c5b70b4d109610b870e883f18f409a84df097d104e2c78830881f143427c43f780ee01ec23483f68813022c203c46d080b1cb4201c71d0519100615d837a87ff079c1de411d823a058a1fec2171b4d0fee226852a87f3135c1468101030d0fde27d881687e7117c29f43f1822a05aa1f0c0330de90f5e03b807b09fa0f5a1eec2b506f50f5e40b808b0ff90f3e164832a878f210c41883c580f601e41e0417b835a05ea1e1c45f01790f062a385a8824f076c3e5408b88da13ea035ca1112ee0e246af405980b2128c0358d71024d00e601b80590186022c01c86a70d11022e0bb808a87230104050429787260e4430b425b80f20a5c12d43bd859a2a221d7c5d919310e3e008800a871b176c32b438b86c20e1616a833887070d6c05e40ad835202b21bfc04500150dae15583b2842b08541924357870e359a1aac1b70cfa080217bc2f703710cee1648324866f104c04643358a0605aa199c387075d0ca601483b0864735ac0f843218c46195a18fc1a901790c6e24783b2861335ac0fa430184aa083217bc6c704260c5217acd6d053903e601280f902ba07d2179c1b90cfa06da178c22903f10bb635381b68597035400542c5870e0ec215fc0d90852028a156c38707650aae1c6838b0c2d0a06140865685531dec33042a7845e14aa151c3010c120c2202dc05b0ce50a7e08b84c280d7110c70f4039831a00e202bc05700d50a7630e855682b301dc0ac408b80ea022a02ec05d077907fe02d81fe8403016c100412780b2049a094c05902510a6e03d83fa811b01d404642998c420bb2149c61f09110a4630f8486851b187c242427d8c3e120a137c3471a61099e3b3876084c71d9c39242618ece1d0a12fc7710da509763b886b084af1d9437441d38ed2074a12ac6ff0df9094e37f86f684a31bfc371424f8dfe1b62126c6ff0d6908be39e873a84571cf439842298e7a1c9a112c73d0e41088e39e871484431d6c3a8421f8eb61c4a10ec75b0e89085e3be874a84271d5c375400d8ed60032108c76b0d7d08363bc864c84071ddc32641fb8eea19320fcc7630bed0036336800c83a719a400641b980b60a6a0dbc0e900b2380a0d8c5051b21028e03e80a2835f189c17a41ab80c608320cec08104c50666040825c8323192c19a416b8c4a1252050c07d0141027e03e809e82d3189424d41678c4a125a0b2c6250925058e312849882bb189c179415b8c4e0bda0abc64b0675053e32583368257192c199412580fe34f2083c07f02c903b603f816281d701fc0b440e580ca0f12000c3ed0001038e040868081a718cc6c240cd8c4e35ba065c38f1acd000e0018b3e817f000c59d40b380062cda053c003166501c60018b3080d3000c595404780062c9a01fc003164900f60018b28806b000c59a40338eb61b5a018ca35035d001e03283c68003183c3018035000a0d4432885fb0c1e180c3258307034a0d840038001010238dc73488570d020bc40c182af002a04e401f8b43027a191c018803d1126231444288e109e20cfc71f40318c1e17ec178803107ea21ec456831110b500c643f885d06222322000c007000a180c3078307006200043288183027200cc5a187968067036c03440318c06183c183898102b600140d280db0082192c706836080030014301860f060e06944c086510c16193c0c180331c3639b42ba80010062167c5eb8bb1169e2fc40b8855d0f2a230c05683f5086622a2019c6510306001c301860f060e193c0198b93175200c45a3890b08662e9429f8527081e011c45340338ca200140c180070c96180c3078307034a0d840388033014e2efa019c651030600cc053c4f10f1e011e09c8b4280672fe4019804716b901c6002800701b6180c307830700d306946fa40078c960014301860f060e06941b08981000e020442b82b30179001e002864b0c06183c18381a506c22604003806900fa37ba034c00316562ca4328864f03062c940b88797015a2cf4219840f1155001e0018b3116522cac0c58651000e167c03e8b4103062c94023c5c702e20ad43c6878a800f000c5978b31052a167c0038b40807f19443278d55086500e60728124800b0ca4002403383f22fe2016c6411a65002e02f8070801301146ae400780f6016c001864b12162cf4005843901661a4c3b286c50d0e080c0da81bb04c62cc2002c5c51caa00145d180311d262e842208381000e2e6c7498ba100ba2e7472a8b99052e000c5948b671726063c067836b0012083c11a86991bb9002672a8b67173a2e4c0c78e93174201745cc82971736033c05986930eca1c0434787690d6e0dac1bc80031652018c30786030012070410683050ab206cc09e83bd099e2e9a004cb9b1caa2e643278b95050a099c11188e8800f00142e28e5500623a4c5d0890b07a22e92002c5c51caa2d9c03180030c9e00140038b3518222ff45f6800910ca167c01680dd006601c40218045008238b4142826f168621ca019c8651caa2fb45fe8003166a193c11a85df17920a142e68267134900b60038c110b8a39545f68b67000a0024432859f176a2ff41bc864f0bc2304c2e7836f14e500265fe8bb5019e062c0018b351caa)) (q (ReplayFast.packedGroup 6 0x5e4359829282f306b40bc407b820a01ea3a5c2b506e901ee0d6853300f605e20e4c1c903391d165588a950e871154694473d87460a7236dc58b11c514a62a384488a4b0c3c46c4523861e2382240c30f14cd096e263825b0a4614a429384811979096e12d8d210a4a33a21fec3fd0851096e2408cc90a4a32ea0cac19504b503e607780f88b97137c2e5419b83360162369c3d90da5144e2db8512866f031c19b4037806e1b6a363c5070d8d1cee32580eb004e36e44bb81a1000903f60d180fc85970104165473587620592399c5490b511cc6310833f03f51c9e1a5872583b609ca390c2d506051c5e012801303e51c5630985708e27185418341bd859e06420ddc1bb03791096212833d06862262387c3a70b4d1c261a6834f12c11c0e27e816a8e03037c2a040b18a2202c237fc58b0b02165458246d58daa325237ec33904ee35d236ac3d90da91bee2cc8595128d00c60748171018600c21c8c0d507211be62a6802a81fb03f46e240578192015a018c18d06d200c40ee46d78a021b5a37bc04d013d1bbe00b8d668ddb141c0c346eb8a06058a374c46d04f91b8e6d085328dbf14e432b46dd87c60fa468e46db82ee030c04646d98da6321c1ed8c928da70f4436945cb8c7a172a36bc5ad0cad02fe0c681b28003000405f46d587d20fac69346d3879a322a367c5830b1e20ba366c6271aa115ce3cc81ad0fe915be2b986050add1b2e2fa85ef094d1b2631586608d8f16bc04e84368d8b1064361c10102811b062358d928d7f019402f83d107d2325a35cc06500c211c426046b78b8e15ca153c665054e1e1235acd9704f91ac615a81f08c63018c03082cd060d0bc631882f11b251aae3088615039d1aa60ce82d50321063e0c783691be50566073817302b106f614a81bc8d4b07240cc445b88b614fa351c4e30a751a860fd82210b451a7632586568d3718f430b469988e60ec234bc5010a7d144e28685130be217b434ac5a30f3e1982289c50d0a261a4a23fc5f108fe0a7220ec1fb043e1072349c50d09e91a462d7809d050d1a3e03e8081055e079c141468d90821a2e2bd884a8d0f143c28888108d07113c295468189da3612270c4e1098519ce27f86728cff141c219467d8b66198a339c5ab0ce519de03e8081056a19b20c2c101030919d627e84dd088519ce041807d08b210ca338c46d051919be01780568cdb16b4143466b84421bd2334c2210b4919763bd8662842b0d0410a465b83f619ec2e945f38b2216243d6416f82de17ca326c58f102505be0b78cb902e632a22f9c5f319b5191e004837a8c8b119c21946438a1a13da301c07d00fe14040c145fb88da17de20187728aaf155c13e45f3996a05dc653416f82de05c465145d1839206aa2e7c04d0145173649383a11241172e09a847102ca355c2604215849608520e5c1cb039a185a2e2c617039a0ce22e1cd3709a2142c2e0c72b0e7214b22dfc11702b5149e29385230a5233b2293cd230a4e33aa2ddc0d704f2028a2dac62d0cc5169e2a3829c8b4328c405e807f06711676029802a8ab7152c31d8616895f12bc07245158b4a0d44122812a8a2708ac3c2872f044216dc2d184fb8bd61982279c35905aa04aa24dc5130b7e198224cc507013a061a248c04300151096447834913fd106623584c905190fc623583f0882f11ac264850f1b3e0a32209ce770a5a0fde117878487e3132473b828d0e3a1e021ebc4ed0a0214f21e2c11302b90ede28283f084bb046c0ae412789fa0592078c0f101d901ee12e873880ef03c4083407580ea205c209884900ee13b44134077898e104c424807700f61434207872d0e561c7413187390a5613ac27287fd101211b46bb862f0792129a03cc221085101d603b807b00ea01e4413812707ae1ff428187f90832205a093c3b708262124212849080f31e240398499024e1eec03c83470fe2150c29e837b015a0dda093c8310932104c424862300f601d420b86570b5e16b43fc884510860e841e2407989320edc20988491062187403c87fd074613ca03cc07500f2059430a83f70e5e00cc28a812704e5126627e83d70ff912463fe81650c0e361220bc4131b8621221dbc417084a1ff424c8491076e1eec2d784131092188c6e18656884b205c03b807b0936022a1dbc49902020e6c20b83b70ffa10943e5834b0c3e155c148846d102d109624c8417076e1ff4212834f02261e4a279c55709f510961cd84131092109426584f2884b126408083c78c3e155c14943b780a20e6c080878900e60ea41db8831084a1f2c087802b05a20f1c28ac07500f209cc0e88a88878f0f1c368442580ea01e40ed82730daa1b8413082990be60a721e2c4510789105e3fc839b00f601d420d870f078f085c1e343b7869e0d2c3c9811f0f950eb61d68017076d0f1620b8425078912e63aa824f04dd126624c87fd00ee01ec25c85148aaf089410144b989321ff424dc49b0e5a1c7420984fb10910f5e20988490972209c1eb84ff0e5a1fe438e839f09f512e603b807b09721456045881689f735dc279c809098718d46c244b9902e1cb438e84d508da09f424dc3a31061126603b807b00ea205c24c850309fa1fe44138419889e103c397821f083112660b586070826361442444978a1a14b224ac2cf0671124e167815c891f16cc33044899b4e085c2d34487826a) (ReplayFast.packedGroup 6 0xb86471834d0fa1099e3f285ff04ce0b843f084ff069a04143ed846d0ee61c7414684c70a790b8657788e108da0d3408287731b4e1c74394828d09ea131c28884bb15a5099e576875b162211b4133828d0e321ca4045814d061e06441ac8a7284cf131c26684bb15a105d603c87750f4605d44e689cf0b1227220bac5ff05c205d44448589110505d62ff817504ce10a42db862b0ea60884115878301161dac33142678b1227620bac9e108da10a43a787530e3a08ac04584f502ea1444146826713ad0b864ef888713de11b42a385a90e9e1d4c38e822b011613d40ba8511051a2754133c4c7097501e635786210f0e18d4310852500f20d3446888cb119e22fc214862b0a8e11b43a782e104cd149629287450ff2144c3fe48098e9e201638e82e905191ff62c488c08ff3144c46447458c420d3408287d108921dcc26b84038be2100a292c7450a4a235a3a2c621069a04143e8852909ae1d1457147878f0e1f9655a8ab70b122aaa3c3c78715fe1f7e57a858915f91e1e3c387df11c21f862c488d48fbf18841a681050f26135c2fd87db8b122b823c9c74315dd1e1e576875b16221016291846d09ae1012357c7750d5e1e1c4f189e90b12279a3c3c7870f26162428989d88fa7022c0ba828c8f27144c4f0478793be27bc222c4450a451dd64fc89ed0b1227da3b4c62111ae1da44514771861e29a23b5c3510ecb05340c8475789aa1d1620385228e87352c29146b3858e06422dcc62d0b721982357c9c5139a144c4e346358f960d3435988b08a4b18842a385290b520d343a98525118d0cc61af8304856725dc013801702420e241cb807b0b8e188c3258cf1048a0fb432b84ff08420acc39b83310d5e18d457a858b15f918d63fc8dab0c6a1dac3a287d30a1e1d5c3a188da8eaf04140d68cbc8e6f18cc2b54331866218843b280790c4214a43e583fd15c62c0c46b850d0b7a041466643318f261d5c30f83310e6e0d243d1476b960e2ad457687e50eb7237c0828ab4856725dc00f837b056628c41ad83768e6f21fc28988868d6722bc28988b68d5f27dc4f989dd13ca16e428684551a59170e18689468a4b08ac291c46d0d250f2613e84a7079214aa204c4790c2d0cc64da89bd137226dc4dd850d074616f4692427988da09e404542b793ba27944fc846d09ae1a4c13ccd8104f905e602983b280f701ec13c897705620adc01380170242020c0bc8e290016050213cc07b0662020c4bb801f04f10cc622e85e484f302f41af817884b706b46d1417984b21aa20a1c30d061e253a03dc977004e005c0908389072a02543258cf1048a0fb40a68331020e02dc0cf807b04f209dc15887f10e6e170c0bc8421071a002c2fc84c509de050a0bcc621048a148c0bc875b0ee905e62918621004e005c090824504b60d142948179127a0c4457c4179868a05e4292425b8f1a096c20487708a47009c00b81210a461df22aac30f148d148e3b185550a4605e43ca4555914229845338a591236143408281d9198505e612d8105035a1acc0bc8cb70aaa1aba2e1c389072e0e5467883ed0b861de239bc977072e0e5431183210c2e108431985318b92177203dc14d012a192c3ef87db00f618843f8824507da14c439b83450a52179422687870ed62b5c57c88cb011611b426c810508091dae1a284d50ed51cde29886210fe209141f6878d0e6e290c3ad85288e6f135420488a50b1e227a204c621069a0414294840914ad14c63f0832080f71f6c0a680950c961fc44bb8027002e04841c483ed0bca113421083210ff201ec54d88b515462adc0d6850d081e136c29887290e6d01ee3fc87950ec6135403d85228ff322845308a67148e296408287e58a1a0e8c66347db8fe225dc0138107033e0cc40a68389072e0e5404a864b19e209141f687e50bca108419085c38f2e1f6c3fc86170b8622242c788828b8718f42e147f98f2e17e426284ef0b862204441887d09aa0e8c60f45c3869214a44ec89e313e227440d685c28fe70c4c47e47578eb61d5a3edc7db13651f963f8897707120fb44e589dd110a26f44f2808b0e561ce43f247f188b201aa3f2c1ad0fc210dc2268d608fbf108c2f246af8d5e1ca4045830f15c91f6e4da89b9011611162a384450e5d025604182b512ee007c1c487db012a1f7c3f0c4210bc91f7e3258657086e180422e8383032102563258083012a109c05e865706b618040c847db865e0de21e7c33f079d1f661a2830186020dc23dcc7b9155d1f5e1a98a2c8f4714a43d184888827143c2648353035a104a3eac3a31aed1f4e45d8ad115822b3408285b908aa332a3e8c52907fa2c2a3e5c52907fa2ab23ddc52907fa2b223dcc30f14851ed631081050bed1ece1878a4e8f5b0c3c52847a38b6e27ba3bec77d148d1e761878b0a8f2f186c30f89ce80f314a40fd807915ed1e363c6834d068a22723cacaff061e29823c9c9e3110227944db861d0a8e0d24224478d8f1a2be43c7c30f14bd1e3631085288f17131c6c24789835a1b8a3c3c30f155d1df61878ab68ef327b43bbc58f13f11dd6294892706222aba3b8c8a5062221623b5c07b0a491da61a285288ecf0c4448d4765869a0d14451858b113d1d8e1a6834511411d861d185a68eb71d6c1a6834511311d6e43e834913651d5e4e489cb0eab18742944751910a0d244de46b3820a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb44ee89ed105e369c394852313ca12ec3bb435b82da0714508407b95c2101457a403d80f605b450881c506b600f2244c14d029d0d6e1a6861f07da0d6c2d9881109110d6e383864b010617742ef84211afa0e344bb835b0c0200a40cc812a807b00f40b68a11038a01ec1a681050c3e192c1f684c309fe116429d84c7097617ec01a87730b66098438e8437110d17ee30f85fb15c9130e1a681050c3e0fb426180350ee616cc2de871d0bfa076c1d1881a8bfb33c41f6888712ee0e5c39b89930eae2622261c61f19e20fb42898977072e1dcc6d3871d042e217c2fe85b30b4617c414684c70986034c3db45fd8e6e2b7c3ab8af28a27187c57c874315c900f603d83ed0a2616cc4bb8027069a05b430f803d0911144e03d8a1102da0fb42ee845912ee009c289803d848a0b5401e45138c3e0d346d382170c7e04140b6878d080a144a2e1c5c314d5116e187891884d725dc00b84ff0fe2116c04f407b82da33c432583ed0ea628440e286a30a8e17f4384842100f609aa2fec61f07da00d42d985dd08421a7442d85f90bfa15aa3a9c58f0d4501ee1a789590ea601ec11584c7115e13fc43f47338e660ce2458c75d029a0b1c19c46a382da28440e286a3069e2572351ca110c3e0fb435148af92b2148c4ad46a39b4e1ca44ec846d0a4613d44f1851109fe116435189d0915709141e0441b869a106a40dc1051036169a408c24509e51d1e408874691530b5427983590c6e1a9418148a78a1e198221bc1db086d228e2bd89f48d970f3436548a19b06172244fc4db154122761ac889b85760dd21e4c22f04520894317846b0a1e0f2244cc2d5112b18ec18345578c3e155a449c61f112307ec10e8760911f0d44720443f89e60d6441344378a8e169c1cd84370bba179404285b30542168c21f827484d709ac2d1488d9b5a2c22444c1db0ec1221e1d1829309aa177422c8996910335f41bd443988b210e242dc85b10f921fe22c853a90fb16f44fa487b857a02f2413c6a50e41106e044882684d716cc2ee4223874e187c10187730a52088c130841b04d61c3a413c61f074e209a438c1fb0442217a432c4cd09ae2afa418c2990bea20c242fc5490b7a168a384c3210e1119f63bf867d0bb921761a7834912a9216e311869c90b30984387484985aa0d640c8484586b2210e31d872090631364146482f92be0d3c30f895f13da27041d38089104f080c111841a8143012c050481d8b1e272240dc7470e9209441128815902a0a6240cc311122d205e187842682f7093412a81ad06920ce4095814d06a205ec1b8808505420a1a40ac5f50521204e2d98d8c9023089414948098c7604d4262477d8efa272a3b3c30f0ecd201618689248ffb0c4448747f9862623da3f2c30f14c91ede57984c915891e1e23585f68e2f192c16a855a8853143c6d14427861a25020e2c0790f0e109c143828905621c5c3db8385034225dc0e28428870b041c1c247b782560b6c3db81f28fc3116429f478780f21f7c3c344f9829a13e23efc2d50fb70d7c095478780f21e1c19c86010d391f4e315862d16091a86186886680d3143472040478c960ad41428287084e0a044bb8601004e00f619c812b0342041a01ac5470d4100c601e803500d200fc01880468fa3166c2c189428f9709842d347638c5e14447204143828629d23a8c7630ea11e1e3c381068f77143c55d47b7802e25da08ec503075604723d1c61b0c3a27c203cc0790f6d1e1e01389768eeb1e4c57f46af868a0cfc50546a9862623e231ac30f06222452292c3f9136d10a600b81f280f301e43a284288a270f041878a5688531dd4357809d0e0e09141f685250852027428386a90c6a144c2c48aa08c6b09145568aa507821d4c1158635081d1aa654e8589153110a604e87070a4a02741f687870d520f0421483f915ed1e1e2ca858f15c51dd6357809d0e0e1dd4325850707da0c842928ab9153e144c55347758d5e0914325850706420fb43ba86a90b52151c2148b0a8eeb192c283832115ca1da62c58af08d5f1abc3b4859515691da604e87070a4a0fb43b483f90fbd1da6570858915d91abe32585070ed21abc1908ab68d5f11b4325809d0a0e0fb4190884f0a4a1abc57f476b88ee00aa3b4c50706422bba3adc29304fa0bac23f474f88da1abe291872d0e3a13543574745803e01e2399c14d01151abe146810109311aa604e850707da1d4c115808b0c6b05340c145258a0e020c22d85248c3311642ee444593e211144f445ff841215ba00fc09d0a0e020c4bb801f07121b1c22e8525817a057c0c143f988da141c291872d0e3a0fe215bc3a3056d12ee27f832080f301e43db4403844a1d1a1fec63b06050b8623684d70a46201439642b3860a03de0cf80f7020d01ee236874f0ea61c7411587d280f30acc03d8cf107da171c03c4267869a0d14452417591120d244df4079848a01e427f82590c9617fc32b86190c0217e42fe817504ce0b841fe87cb069a22e42c488b287fb17e430c84bb08060ff426c87fd08da20242144403869a0414292844908061dca25dc5f90c321f441a688c90b6e310428888bd09c612ea170c24505c218d43e5834d116d18d612286350ed2235c46385470b521d4c115808b029a0d643544635869a0414294852515c611b4146871f04421ccc2b58b028a4b131c26684bb0f75) (ReplayFast.packedGroup 6 0x6603f80190c451a4e35184d509b61a4a383c01d01791a8e38384d90d451c1e54884d3154d1aa603f8021086d1a8e2658ac28d27133c54b45138a0a0454275851302d51a46167811f823e057232cc95f068e26f231ac3f50795188e0c8814f01020b722ffc161086d17f64c78b6313090b7616d82dd005516d64bb84348a93363c55e45158a9216f428a85b48bf718cc6db4489848a12222fcc115030d17ae2878a4c8b8718ec3b6455586b21c822a8c6371b6d14ee6b38570881f06a46bf43cb9b4e1ca40fd82210a1a103c349814d0be217b42d48e41048a0f2a247c2d5091d14a62db85a30bd6198a139c35909e618f441341858c421dcc0fd86e100660a6413980850309139627280d2887f18ec21f452586b20dda291cb110b162c22289c6071b6d13e62ca858f160d130e1a2834b12dd12ee2d6869c893714343dd401f803e2842247c827025512061a2834b12e1111631d854d0c2d012602480d7013d10e6288850d158510de0cc83388847141408a8162880b17d411143cb86a2053a00fc01f072f18942d585030d3909ae3b982238dc2098414c829d073604040b1404789be2b2a01ec5551395007e111803d008e28442d589cb0c422a6c1f6801f12fa0d2c1cb826b1546080c1158427081d0e5e01e80470ef9007e01e8047156e00f402389cb1422007c2aa4047808e088e4bb8395072e02520bcc5bd10be1e7c2da41578b5a177204ac6230c960b5431b8616808f055c508801f12ee00a40cc84f2803f16ac00f8095008d055e01e822302ae163c5254157844610141e58157068a108c50884ff0b56188401e83ed03f605e410e843712fd108e187815682f316ac0bc4405807a055c1f682230a8e108c51f8a4b148214342028a45088a16cc21c44458b461e7c3644439807a33c418885ff1221108e3108cf107da0d141878a9f154e14342028203156608ac69b8693152e11a4404435b85620a2a111c03d0f72055e111803d138e271428689cf0c5626cc3cb83ed139228441ad8957068e3904294820306a2091416a822b09f2055a1adc03d0b5a0d6c15886a8880b217c3cf80d0856f140415b43c188da0b962358abc856f041c19c407b90ba21a41a3887880f30d141a6834b10d900f601e85ab142100f601e80790c9610e201ec07b00f2188c01e83ed056e0b942118a1085cb187c46688c5110a120443942b780f2188c34e83c1142108962278d20838b15ec4f94079807a01ec03c83cb038a0f2c34b858f11a9071634b88e080f301ec03c83ed044a0adc17281c515fd0b96172858f15e90b9631585230a1a135c115872b0f0a1ce433088130a550ade15b89ec844b187c4c589dd15c22bbc56c834b03b618ac26b8405040607ec112821d05ca1d6c23f82e18aa21d720e2c61f05c2269c1a5879280f31c1c0418a1107820d6c03c81c50d3a180419c815f11d910861d3855680f701ec3258a11088a1084190444591421772211c64b1aa10f0628381c484d70f2c34b826a80f701ec111c3cb142213fc29f417980f20714363809d071205e414441218f0a03462de862d0cc1022e236855680f700f467883ed024201ec0688423088a088c045872f044220441e042238c3e263c464834b044600d453f85b30b7a35e42838aeb0d3a17e42b54445933e0d2c289442387da163c30f842305c226441a58da70e52022e0458427829a2122211c61f130e0d2c6d382170622217c49b8adf07f30d64124c209108503461f680d113c2204422240d19422163c31583ed110627644f185230a1a0fe411584230f0a123c2ee407b824200f430f8cf107da01ec0688249084e25c4531848186961d0a213c58f084d1126172875c85c3187c17044278c3e0b8452f424988da187c1a2830f0a26151c01a87551b4e091439484f50116196445840d181a229740c7c58f14ad034667883ed068a187c1878513006a0d942d985bd0bfe2baa03dc42700f625544dc89bf0f8a1f0c4db862b0a46143426b872f04561cac11087850e720f0424d8db10a5a14ac12480d1031d01ee30f807b12c227a41a3874280f711b430f862b00f6278c4ad8547068e11246d3875d048a1ca41638732884f187c4ec89e1136a25641a380350af216442d989db0bfe23ea20dc347040501ee30f85230a1a08ac3c2807b0405048609082b514220d6e0e280790d21048601e812114220d6c20d88d114c61d1434882b1084d106e1f681c500f202743488289056207442e183650a461cb4130876086cb2974186893a86b70d6c0e280790d220ac4187881886b70fb40e28079013a1a441fc82b10c690b86170874282430fb450881c5024227843a789e882430fb40e28079013a1a44158812107f21fcc2924121936a0c4c47d407b86ca36c201ec35b007a0484454841b069a04140b683ed00f609ac508407b8c3e01ec3ba84058c3e10140ed87730dc21c74418407b80f62c2220dc16d0c3e0fb44ee895f105e0d3c1358da713ca1ca429143cb88b22842090c16d007a1d441ad864b0986106c4bb8029004e005c0fa812112ee0e2431f810519e20fb421c888d0902187c0ed8773198232fc370871d053217d41e5828c890304144c58757132910e625d8a108837041430f83ed0902269c5848aef083611b43b98793151a1c7457f828d09fe10e2240c58f090110164c584051329130e0b687510c3e)) (q (ReplayFast.packedGroup 6 0x27b208fc525023d08ae0e18d9a839b0d2c352411f85aa047c6c7811f039a04846d7863d0c360cbc1b684d712f62a644e4834b083618ac28681350456390427d835106150db630d830f12ba2764286876c865f186c4b689b914ae0d2c315850d065e390208fc1cd0c36048408f84a9091213444e8411f823e0734090836d0c3636bc24484a98f720c3c5278a570bd61a92244c61b12ba26e44e8850f0ed90db643284d11525073616a81211b5a267c1b689f1069618840e68625107a210432585d315ca143431a867903f61a94543877f04422b2c28a84710bea2c121b6c2cf06d9048616a85fd1b1e12a409084890c3a2b044ca834b15b21cbe28886a48e0f162c58044898b1e122237cc61108e614ea244c5fd1b1e1222365c54b0df112260908dad0bfa2b74254899703b6141456184390c5e1224263811502d605a4303839b0b4e1cfc69f832f0cc912266d6812115ba12a4561846f132e10e431781db09121994068835110622bea244c77f0f021d0413184890b4d1a9623782030ec608ac1a8876509ed17f62c781cc8beb047438b8555888a00aa254c58f095115261d48162895304846d6836d13d1120601481f0880b1ea4254436d823e0732135c5f509ed088e122874d0f7507f66c789d2830b38fc6d88785045e0db429641218b1e07346c78223039a14146d683c50c3a061427988490d4a05342aa86070c76143409081fd045617f427b81db069617c42fa826a83fb1e14101834b134e03444d141218a1a27e44eb89f502422d8a0c2c223039a14146d683c50c3a07f424087731b4e1ca428684fb048a06140a685fd09ee076c23485f10809061630e86790efe06441a887630cca26142f7818483fb18744fc8961137e275c2a38745083608ac0fe8d368797162c4fd4223839a36b42a482231b5a2bbc55e85470a1e13cc12286a50aaa18ec57585bd07960342111c1cd1b5a088c2a4c49d0a91088e0e685051b5a0f144f0898f15de10fc55e81db0a8e143c31781150e0e1dfc3c082230e82098c2d3839b02d2131c365470795de1994068835110622baa111c61d0efe1e04111875e89130f34253430b8d4a0c2a21fca5d068e263a213c1e303d600aa197c351091d073616a8dad065e2abc30f899f15f207345358ae5078a109c4f841cd955e187c584899f10820d1c20d86791b4e08ac3bf82170a2a2c145728635091213ec3218a870b6616dc352814d0a0e2c2c0c884370c760d7c2d58015005207342ba82ad0e0e024c2da432f9b5a10fc4cb877513d2076c1a58aff11260cba21fc32f0e861d1c16a8dad134e263c424814d0c861cbc11582210f0a145421f89a2906318ec24747478e860cbc3ba8dad0c3a1d1c4fc8aef084f0d2c6d38729084e190a3a3cdad0a8e13cc352874710920534279824513c2190c39782210b4a211443e474783b618741a588908e870cbc3ba8dad0c3a1d0c4b089a70f82263c24086351b4e25e439485070c86053416a81910e8e10da3a1c2d51b5a187419787750e8a369c39486790efe20c45778643029a06443a183511cee2b4a418c61d1b5a0cbc3ba87451b4e085c39486790efe1454421883114fe2a2c244864309f618ec2d9814d0d4a15b40e68436906336b419787750e8a18746d381fb043a1ca4418814d0c8622244f048318d5220c421b48438c3a18d438f81db13c120c60c885070e8f35ec3a347f18c7a36ca3a2c4810e891d1e1af87068e1f0e9c3a3870e8f3f11dc2ad432f8c3a36b4553897f065e1dd44e7834b10921fc41398a9687971e7c2d2432f9b5a2adc2a3897f154e18745258347153e0f2c20d883103fa08ac54b82d50c7a13ec09a86a5065e0c2a418c97f068e2adc30e86791b4e1dfc10b82d5067210dc28a82450d4a073455987bb0c761f8a3c7c78f13c520be18789c88ccf0e9c38f86670525209e0ed89848e3f187438f47f1829a1fc454f4797843a169a201c4030b4d19ee1a885ff8c5e11bc28888630cc9174e01285fe84bf151c3bf87830e82097c3a6867b0b4e09d42d187970ba5206e04c86ec844711a411148138a123902408c4c707b614aa359c9b9068e25720fecda70e5219e43bf862f1cee2d8c0fe8351029a1aca333c10103a206ba2f6c04f011d13ee286812b06720d440a68e410bda13da244c50d0c3e19e4244877f09f5122628686791b4e1dfc39482170cce190c2d28351091120261cd829c8fe70d443334797810a0e6c1f687968fe3352c5b147c58322053c16d8198830b076c0c247c3822a13ac0b545eb8a1a17aa3ddc5470b491ee61a2834b12d9171632585c5086d1ede1d1808a8f2f1134217466983f6151c334479387460d2c045471f90b21dca13cc3f5074e1ba413c871f029a088445583388f1b0e9c384477d898e0a323bbc51b097d1dd616783c48cb70a941a3865a8e5b11dc30b41bd8a1a11b416784d70ea61cb43c086431b6205341a881bc8ea71c743a9476d8c560d1c6d1875d86d239023a9c75305191d5e1a385b7054a196a399cd4b0e651d5639484f68ea704040ae4751873e113c26a8d970dd11d3e1cf8556824308ac0904745868e26fa3a1c2d50c7a0ce43528db28e6f11b41fa84d5073e113c13e8415043e1c7a399c46d09ed190e23686428e4312044df834712c1103e05c840e8c8b01f404180b50c891c2623585568d47017c311c0610291) (ReplayFast.packedGroup 6 0x10d216ecd2b07b2327a169c4fb05a505860968306803301fc04080b90716006207fc2dd005604240b0847901fd1d0e31d82090a75035606a80a28e7f0d4c720473d82620d8221fc62b087d15962b286168e5f04fc120472d8c7615c2388c06f04811ba623a8dc489870d840d0818288730b646e2412f8872130c56e40ff825e03fa366c2d50fe11ae631e872c8d53067414446a5889e1a6e2878da48d2f08545694691900a270a33fc7fd136119660e087f089130b342ad4179849609c2053c4d9091101c61fa8178807f029c038803e866f01fc040833884d3020c32c41df816e118a038c85703be09a4038403b80760cda33ec24b1a8d199e0d08dc48cb30e24015433b867e0cea320c977000918d605b851e887f18bc21f462d83561fc2172c2cd0d35048609082e5153d057e23185e48037057c1af801a8bfb18ec27d8616842f085c2d245f592660c3452945eb8622244a2e2ca4b06a62852204c0b706c10b4e31e840885a30b44169802a8b4306a41b044fb85ae13ea042c06301090afe02682be8a2b069c0a444fb85b200aa26bc44f0a65130e2878abc83fb28dc2de8a32839b07f40e644b98c7a11e416c861684bf097c52544a9813a19fa20dc13505450df630a830284e70d4c69c425f92560c344e74223846208b410d8c7081e703cc07a861683fb205c40c8a62839b27a447e8313136d021603080bb06c20a8a01ec525010a131c08f85010b760214263803d039a088c12f869103fa0c3c2698a5084bf021426382230c92130a111c58f0445073631282d50d52047c28081cc8447047c04284c7007a189416a86a90a02097c0e6c4710c7a171435c815f0a2900f6042803d0c7a0734111896f06fa36bc139437d898e36144d34223810a07341be84d9148e36bc111437d810a131c0e6803d0c7a0df46c28b1086fb047c04284c7007a18f40e68daf09520df416a86a90c3a140420d884f13f2076c0fd803304de09143ef851488371e2c042437d898e361453a41cd810a0df426c8daf03990df601e808506fa13ec31e878a86fb0df40428daf0a8e00f431e84c70c3a1e2c39081fb043a135c20d89fb03b61cf220dc61d023e14042a1844d0ead0df6042803d0c7a131c6c284b8807b021416a861d1b5e106c25485eb06fa00f426687ad0b41106e042864104bd073620d85890399106e2c48a4884bf17ac6d782d50e42106c12f45eb810a131c32445d387da35922ddc4590a8507f626981fc8b6313642698a948913134c51e441b8c3a1cbc244436d8c7215b2042c0851b1e0db420d45a193ba1cbc4e9441b823e140420d853c8a2b2c642a144ed8a02195a261c58b162112a62618658887f18b456744039346076c4fa437d95de1cbc5694143828627e20ecc1db03b223d21b6c11f09d20212197c45f0b410c862bd8b0e84f318ac33e40858b1e0212139c30f12bd088e18789ca839b0c3c4e64093884e2a22042c2d50c3a047c280864b0d5207340428223012609e44d3884f151a2bbc1d3846d0dd21c74139832f06420db2197c9a70b6210ec3b9834b13f109e604981cd010a088c197827912f20e8c20181d103b62a244e1432f812602140e68223023e0cbc35485010c96207c21f837d0643117c190815f01790df62d8843b06f910fe1b681cc86fb263c53f89e10696076c38f432f86fa09e44bc832f14750f5e2d8865686fb187421f898f14fe1dcc38f871d03b6199c4f04093839a0214111811f12fe2adc53c8a9f07ea0df422683a1082a1c4413083d70b4d02160e682230eea021455b89a715de1e4c4fc40858eea021408f809306da11643b483a30b16100c207c9a903b627ea1bec50106f9024e08f84a90ffe047c3548697081e123c6be806b06f2024c18f4085897202144d38a75065e2bba042c4b909da047c22c85ab0c961b3403580850e421eda201c4030dd102160428721131e27840ed83a30b4e1d24127827505421792276c4b909da13ee2c589a889db135c1a387b70ed1135e2c58a768973047c1b684a988b2123e2c58ab886db047c280854309c6047a111c4e1023d07361118dad0a4a0732190c11f0a0210dc19c8183002a16ec1bd41cd86420734090861d06da09e413989a686db25e453e836d1475073621f81cc8643187454b897f14960d1c3978a9e8447047c28083210446116429f841b8a3e103e0af840e8447187411189a715a62bbc397834b0835088e3b482230913162c56a442b8eaa369a111c62f0c3a0f1439782230b6e26a41a589fa88370f144fc425f823e140452e843f131e2af457882a50c5e16dc6d789e103b6097c33183510256091425c87ba87af07440ed8a89139d01ae2d5845900d63592190c11f0642057c28f83d68643047c280864b0642060c21584ed0a850db61a3872e865f0d1c3db42238a220c2c330814d0efe088c19c430b8c5e144423788630cc109ce55b8a75151a0d1c21041cd957a1e3453f412188da11bc54b411f85aa048408f8dad15f2073455f83c513c60c3c1398a5e839b048408f8ad71b5a2be44c8861b0a221a941a583c513c5047e16a8121023e07341858d8f158d0c2e090811f13360c2c4f6834b15c236b4584861b0a161a92185c691039b36b4090811f16122aac0e6863d15c206f44f6830f091e0d6453341cd9b5a048408f8b091556186c4cd8ac70a1e0b5457081bd039a))) (q (q (ReplayFast.packedGroup 6 0x1ca01ac33d0b66210430e803480cf16bc6a840599b5a1a346c18159018a016403384950fd20b3410487450ade1cb4120823f0f8216cc2a282a103a221440bc824b042e1b420acc059018a36b4033815902de0ac4420868b02e30824120416f80b20314033801100421fbc10481f5047d05666d6814f90aa162c42040c7810201fc063814e81d30f6436e40c59b5a016411887b080bb182438a40599b5a0164420805d018a21542bb884b0c76082435b40c580b20174040807f10a20314074814f0fd20d4c0ac82cd0e8a1f04125816f0412212c2e485bd1a1505be03e807f054636bc3cd813902dd056603f8081029e1fa403e8011004205640fa82390cd9056603e808102b20ac4141415981021f043c5824b19f103a61b180c78172016c1b040c58fee0164200805d816a0e3a02cc0590fdd016e16a833680b318ec02e805b024615640b88083018a1adc063856b0c22131410480e900b2326c251880b0f421634403405980fe05642cf8ca100b231aa0acc08100fe066c63140e98f5620d42c6884c818f171c062c05d00b6048c0c9835102e2031430884c51b56020c4108851101e128425284a319360fd43fd8673105a0f4415340c58ae208246d580738ffa210202dc05b00bb01740b880b90046004428d851f01d218e403980c50a6e0ecc36940c59082031c062407388e21374260405d8172008c008805d096e12c428d80e91082208403980c70e6a0312063c6730fe90316400884102e2008c00883b50ff60e9c1ea8c8c80e713fc27e876d10a1017605c851e80b7020c040807f00b6318c63f8c8109e206ea02dc08300fa01fc0ac81bb00b6312c62384f11899016e0c98171010601fc02e8c691936111c0cb8559010601cc17e856f0b8e31dc10d829500b6031406383af190501760dd805d07ea18ec6d58850837718ec6d5882080bb05c41c084410326156402e82dd05361c2c72b83cd05fa06ec63942dd80fe0f3463284f1191d01760b881930ab20c6c0c9855902e2008c008807f07620ecc02e870510de102a02ec503070211042ac808300fa01741ea82fd0ade171c33985ab0d0e10cc16e8c7d0bb213ac10d82410f61102e17e81bb18c213c463e431b87021104011801105361c2c72b83d507660bf40dd8c7b09d620820acc55902e2020c03e8023002201fc6288c4518ba31642788447032e0e04205829b0e161c3471386ad00ba056424f83cd189e316c18d8c568817020c62c807d188a008c008840b08220ec462b41939b06200a074c0b90a36138428f4059832603a402c4803908218ec3fe82090ae2184c18147fd8b261ec224ac08100fe12520cdc0e9033632023b6c8011082020c01180110ff60ed41d383f5191105c63f78d8300fe319c03e8c490eda180c3cd817118d91fd62c588548fdf1fbc6d6857b10811db605c851b00fe319c041876d10411fbe6d6884a8be311a42f888090b451f9e2c78a4e8fbf351413a47cf8b26240a3e4c58f11fd17d62c789d08bd717d418785ea8f87147c29e47bb955e135457c47b789b2227a195c2c904960caa3c1c39512ed03ce079802a82f30d040bc4329802a0ca2169c2d30055062e0c9818b18a51dee23886658c7a04d426044058c5e101433241078a02041a06ac655050d010602080d4883f11c420f45e98cea13f426e85e780a205922d1c50502c50df6303837c8a53179c11085a30a5217a43bd45e78f0607ec2f386628f5b082411e47a38a0605a22c4c61f0cf116162bc879283af07540eb89f08af316142bc89450afe250a2bcc5790b1225222c2c5850b22165c58147938f26251c2c589508f2716642c98b0a8f1721043e081db0f9d1dd601183b08edb325c2788c908ed30bf41b9475581b60dea362c1ef011e19a6166804f02b9198606f82370015196609a81488c6718b427d87f080a7014c0fa455d8aba25e44b98dab0c6615ec4ba42d185a200ac085815c8c5b152c1df85708ae70b3432c862c8abb163c4b944898c4e122226dc209054511e61ae837286eb0d441ba43cf8c3a19a210cc0dd00be0c7a032c065098e1a8a032c6c5093a086426d86611b5a0f3c27784790432136c33086c5093a02ec28e8dad0eaa0194030805f19e61dd42b9447989b61b146d68768879f127405d851d1b5a1d5435f860700ca018c2ae8d2b1a0e1ffc1e78785045e11e41db87988d8b136c362466189b61984362c6370c7a203235fcdad0fe9136e10c84db061e18ec3ab44db8c76160c3f74219843218f436280bb0a3a1d54314876d06a21afc15342198eaa136c10c4775822a05023b6c06300c20a8a3afc15116c51b1631e875e8cc3143c3aa4219843236b43e6455d80ca018c6838d2b0d8a0f3e31486610aba0f3a362c06100be1dfc38d86c48ebf1d7c3aa42198c7a02ec28e87551b5a203410c876987760f3e31d88468433143c1b1806500c6018402f8cd9192e340c10c82a3062e0d441ac86e51cee1f9c3538dfd0efe06dc0dc86f1079d1d7e287850d10050a4e08282928eaf160c3e447558eaa209403280630e9a1cb23aacdad105615e4411474d80c601843a4c6130c0a0c1a318c63b0c610dd6150837484cf1dbc0f9417584ce05d203dc5050f8501e603c807a8d0318843d144318c6e1a02217c4310caa10ba3a3c61d0cf11d160f38a888e0713a43814479835a14b21c5c07d0106) (ReplayFast.packedGroup 6 0x2d400482cb0252017c2a0855f07ce034c13382df059a36bc1698617024a04ac31a86470812124c07a8395027e10bc0528cef017e0f3401a40bf99ae347c29380be8813011400584090da502960528cd284cf01140e0823503e5034e0048235008a002c06e854107ce06ac2af81c1025207cc263863b01ba02d402f82cd05a6185c06982668a83011411a800b035602d402f86b684cf34ec34986350a8104ae11a8045038204e413340cf865604ac6e240bf819e0dbc05f822d0d76095c18a45ff926e218449689090a5305442ff40b9817212541b0440d8b6e14a2052cd131a22346c68a8d1719c2103405246b98c3a187c55742d38d720b4a369c63b0da30b34182439581060e541684489808a07ca1cac39509111a463488a3a8d6f18ec0e0856b03e6152c168418d88be17820c5c18b18be063462846b5856e14fa196cd6306d901660d0832d00b11ab602f806f017903ce02f804301e5119e19f886a81eb185c0ae80f50375037e06f84668d5313fc22c85e50866035c35046098c12184c2b646a188661bdc216469d8d422292178c4cf08de142c178468f88e20ebc26f86690cd60e1c0b2426b86a609aa346c0110ee91a2e286826a82df145c0b7466f8b1e2462135c15104d516260f081e900550306060866e8a6711c409341778b121ce430f839f089e13541e3853302ee1072343c94714d60c344f8467f8cfe0c3c3fc467795f6034457f42939b2a0a4a339ca690f3a27ba0fbc35303ed072e30486010c1e18540e5466d88de1444253466b821a046401543c989960f22205c62f114d09ee31c840a845709ec11545498a06152201fcdf7007d071e0e380528cd3137c3bd462d8c7218b22f4c4710bd119360cf8de28c8718843ec40f98b5a1aa2009c01301f10b9631382e4888b0b5c22246038b1e1f422fbc04f1b3917ce27f85428b23181c38944f592521644555444d8a5613d40acc44d07da0562153c50f054d07160e289ec8b9b054432141c58ef2360c0e245c18416073a2dec61f0bed169627483b688570544215459f86a61d8a2cec5af0d39165e1a487728b1b13fc3f04577927e0c4c57f414382861d9c480831313790b4622082d08acb0d3c04487de8aab140c0b2451b85920cfc14c44f186b20b5421e44d78ae60ef2260c76f077a045c04744bf89aa0e8c3ad44b787460f1a259c3531ced0c9e267850b1b4909ae6d8877f0de21cac1358326896312c4436833d10d512c61a38341111512a61a7834312d512962528923073e1732252c3a30b99128e07a876a847308e41514427826a18f41048d41060e130430786010c260efc2fe806d029106be27e811b02d618542398475084e06ba192c5a50cd60c92250c2cd0912155224fc639041236cc20d81350d9a185425f8409063d124628685c109ed01ce10d807286431bfc190858f0b062c0a190c6ff16161bfc1904025804a004c0f844658b56350a1adc5ad03d20d6a22dc47108e61d0a198c13105aa0cc2223c3ab0dd5110633483bc887304d427183b50412082c1de843908ee0efc2604439828e0f52205c54b077e15aa0a3c04f008a051a1eac02b0216099a1dac2cd0fe10a2e2d7828a86570b5421c431d80c60c720b9c2c9069a076c195824b0e4a05cc14c43af89be110a1c7c2af06f50e2e0158d3b0752168a06cc0d9013d0e062d784a8866f184c3028302814b13c4052431d838206ea18dc46509fe119a180c5610ad2185a16ec55f0ac90a6e14a854284ef070c13b81988397072c0ce42958caa1792136c0b70dde002a11cc23706e5089e0d4851e815f017c0574217852e359a0ddc2ab0b3906ae0e082350355066e2d585de812302440c341978fae29aa0c9c4b3095a185a0b7c1370c7a12fa0acc5070859053e24881448253189c0e081f281f7063409440ed88b623fa063cacf0b2224ba040c389076501fe1a4878880e7089c1188c6e80b303ec076403587b6349a00cc0190b1e006401a87c700b20c3c3f6405980e600d40408011004219dc15d81f50f5a0162039c0350f8e006418887a6806b006403f87a7006a0c4c3f640358022008401a807280ff0204200807f092a1f741668daf0f2205443f687dd01720d8421e83530bfe201a062c1ad09ad016600c80590b0620ca040c0190b1e165441c407f8c9a0062039c1f10779016e19e830080b3163c00c4035803219dc34780350f4e165c41c40358be6006601a80b90a36006402c8023083e359a00cc073006a214441688010c3e02e4041807d00460044040807f1042146c286846d018e171c02d87fb1a9e0fd46868ce51966053c13687e90f8219dc00c405b900211b4286861f0b5603143cd805b0fd205441a18732818f2004410846d105a143405c851b0c3e016c3f480c702a21e6c0a787fb018a16ac2d788550f8221042db824b06820f3a0a7c0830102353c1fa831d1a19031628384d50189031e041808100fe337c673859f19c90316041807d08660e2c226839b0d6901ce02c80231b0635a201ac059004600d42708d66806b053c01a87c100e6031c33987fb10a21fa4125882107ea1fa43fb80b9010602041b083531a1101ce3e086730ff60204428807d00fe180c3cd808900e61fa41258ca502a22082039c07f109100d60a786730ff6214433b80730fee008c008882107ea00d400c87e880e7053c2d685df0562)) (q (ReplayFast.packedGroup 6 0x117c14a853c8617166c337426b8032066c2ee86550a8502a609a827b065a12f405486588247166c2c784d9124d00b6091802c834b19542ef418f876214ca091c2090c76006409a82e100da08fc053c04f028100b6053801304d600b40d285f50246131c266830b1039048e00980a704d606942fa82090246163c4ec40a7802609ac016830f031e131c18580a6831f004c135830f0fce0824091818e8617082431d816100320c2a135c2bb02e2006423c86ac830b15b42b7854b1acd00b61dc801304d606941a885f5094e061401644a78b1e278a0c2c50f09a2061212dc34904b50ee6187802d8b1e18fc0168209149e048c52b411d822a0472197c06d047d09ae1048019054604c4049838b00de05c20d2c2090c76058400c81a48027163c00941a58c4e0b342918303034a0c1a091c46f0c76048c288861304d50c76237851102ad0c2e2138703024e046417c8743070e1cb2135c62b0c761cb42b683b90b66129c3d486c8817711ac05d40138c7e0c8413580130c7e029400c84e3065d09ae31f83210b2a09ac2928a2b0c762b2418e88d70c7e029410484d315c6054409182d9061509ae2ca8a690c762b2418e88d70c7e029410484d315c61444091826b05aa28aa202c2b906e50b662d9860884d70d2413541238a2211bc181830706a2048c202416185b2058227dca6509b736bc272431d8c7e029400c831d08170ddc1bd835d08c90c762ca8daf0ee227ba0fcc4750639004e27d80131b5e16544f781f9062225120fcc63f064216544f780130c36158431589ef07f228ac16482090c76157c56481f9155a141408a8181029a2b8c326867b09b507e623583c90f0a07e420585450fc515862ca87708abf082431d8019026a0b84088806d02810f860bc83e10675149e3d989d08027165429380130af2251418982b314d1004e2ca85270c7e157c4f780130641157e31f830f14d215061ac824906410ace31d82d506b20acc4244013819a07ac1ff862705aa192c00c863b04120c1c009806105f20a5c39645278b2a18fc00c80a5064218ec104852714d20c3c4f78627059a148c1da8303060e04b40d2c1a505f237a439682970e85149e31f80a50642235c51583430c36149c31f80a50642082431d801900da1504309816105f1150631f80a50642082431d86bc8a4f08245838171047e0a8415781d10cfa2672291c1eb0b7d13ee2ca8af6817b0b343b780bd151113e653284e5861e27aa0d7c4e9035d12de2d588ea8947137429944a186861a2a24fc4590be510ae284858c882310ac04e845a853b012c0f942218a8e1bcc37a82610066088414e8727082216a2244c115030e0604020864d0281119615c809288b714140c3442b8a0a05ac0b48473085510e608a850509d2061c2a182bf017d047608e829e88570ec4026c04d030d109e308845a85a706840c040fd8a0a169408a84e90a7a03f40c0400f801e0b4a1cac00f07291026007868e87ab003c2fb43c3801e16221ddc00f0cd50b4600782d08717003c43d41af801e06ba1c2c00f08710e0e00783d4865f003c213431f801e128a17cc00f0d950b96007849e85c3003c31942c1801e12820ddc00f03750a7e007838a8517003c2fe40ff801e03fa134c00f04d1099e0078382846b003c58c4223801e0cba0e0c00f09f506ae00788808337003c1e14193801e0c7a056c00f015902f6007829e8127003c05e402b801e00aa042c00f1a7501ce31382cd042d0196313846480c708241da4061801e024a02fc5ab1abd00761d48554801f36b40cd819300ca01cc3d782af00c6017c11f800f003a20f40fa86a3098e064c03280730f5e0abc3df80850f320d3c030805f0282040408d84b70ffd066e0c981ab00e6066a0d5c5950b1e019415d88368337163c3d2419386f60192039c59b00e616644294073841e01ca0abc34308550216030805f010901ce032806300be003c00e82230d6201ca094c09d051502ee1708556812b0e141b0408582260502032c129012a0194351808501760184031859113021d34172880d092604042638daf1b161e643ff83490267187c3c340bb8c621b3a032c05f0c46018403180950252131c042889905aa0c1c314863d00ca04cc1878847101a13a41dd87ff0176055c38c87230cda207a0abc46b0ef904ce3ab87cc8177018402f86c2812b02ec0318061054616443a6809506c104ae2d6843a82531afc2c787ea81f30d041a1887481e70ae41bd40dd8c0603742c38593160903764a3857b1295036e08d876e817f14140b440a98ac215a42b380bf1ace036c06e80f90086002c33082070152006407986530bbd03e600c80bf0ace359c07c823701b603743568133028a138c0cd846281f302fc6b380db01ba002c00880f90266379207cc0bf1ace036c06e814509c6118c2d5800b00220b2c2b3803500be02f42ef85690662005406980f90581036e2b385e300be036c11b800b002202f4021820b059600d409485610256064c0ab83770581064e17c835d03262c5c160412b826a0512094c6530bb904962c58a38817f082405f40f589f2148a069c35d06ed02fe6b384e5014902a60548640814b1e4c2c786fb0b362512022c0a9000900d602281c1046a04a400581ab006a18ec05a805f09121dbc16681390da60b446ac8296806b07040228235001606ac31d80dd016e) (ReplayFast.packedGroup 6 0x175c06180f301ca189c2f6810706c60b7c002802f00b2086c01140438c4e00241bd80c907ba17b408380f3009e129c29f84af0085041e22c85db0dbe284400040f380120f741bd85ed05de013c313810701e606260658d670ac6000414b40f380120dec1ee80c9009e17b431380f30085041e2b781f10052359a079c5db0bb21b7c2b780cb000103266d684ee80b331d41e88c7880870164074400b82b6010c200800a81870ddc0a484ef0e760684083843a818316c456984cb156d016624083b280af1dbc16686c502760c1a011c31505ee1b9462a82ed18c5002600283bd1b5a189c02b81eb03ce06cc1bd8377001208cc0c582ef0046052417f85c706420dbc6e5854b036d008e6d6832106c60ddc0c5813b01e6027c29082df041e0c64109868504ae1aec1b7802305f60e1c133809300b2062406180c901820f8c655436f9ace0bee2e3856e8367191c0d941b7842e15c20d9cdad09de015c0a481b30ed209020d9cdad00ae0ae4277801906ee38a40a440579b5a0292005c755001500be1c18231005e015a0c5c15d05f60502064c0c90365015e18c82130d0a015c060837e8187062c18c86e50d4e0dbc0db80c3036506de62281b7188d0e0e1f483d919610dfe65783d319590dbe62981b718bd0d7e079809e86b7092c4bf4339889e2a3a04bc115012d0cb62ad82f905150c2e26f84710aa90c1619c87db00ed00c601482b1078616b401840978a02061c04b84990b4a13a434c80be84d31b1c134838085c3021412c86aa85bb18bc33641bd868206f202fc45900bd0b0630d86b8851311cc2a440e38c9e038c14442bf8c720e12155c38303e50a5631e82e0850f0e64303857084fb026402a427b8a8e0c92136c7b90d65081e1038259039d067e1368869068221da0bfc19f02fe0502078c09706b5016602c81a101e2057213cc0bf0b9e116a0c9c19313560d044ae426d869e0d0c4a94147828e07d2074c0e90db1097626f84710a0600741dd83ae845700fc1bc41bd869e0d2c43b40a1850a0a1c30086d7014106be26984d91525064e19f834b12cd061609c859082470eec38140af88be38a2056c13106be0a8a022c35d0089004e22e8092800b163c0098123015a02bc0028019035e064c2c184e481fb13f4312811509d203f405f854309760afc0c340658c960192009c583037a0014057858f0326004c0918ac509b62aa423584d911a60d240c2874f150506f62c181bd000a02bc2c784fa837b160c0de41f987ea21c20dec005015e163c0c981230026234c554834909b2069c541839f01162b7a0d3c4e3093d064e2c18a64830b17241354145869a1ed2095c54f0971048e2c1812b0b1e00140918a27015e362c27c412b8b1e00140918a2715e602bc55487e513d606f456f41238b1e00140578a6515e60d4c3f289eb1b5e234c2508ade81c312c413d8343069e258a059c029002e07c2057c013000a100430140ad800a180a054c1450292010c6aa4005800a034c0098005003206aa039c0850c2d011609882a280630964142402d86be024a002c0af059a097400280af015218ec0168d990a3a069c368402d805a02a40028031015e0b34313863b00e60114105863f09de048c00c82d1055611dc69583cd1a45011600c872d0a9a09b2018c5190c7e13bc09184771879001605782cd0c4e02a431d80190166001427e811b09d20114381815b02d218340fc4005816602bc054802d000a14d41de86350a3e0dfc28a4005800a02a405780b3002600b409185090b660c2c022820b1b5e1b243bf8313059a006428b80e10a6e02b439d83e702ba18d41de813f0276064c4b48030815b14242d986c90efe0c2c189862702560b742348783015a16ac35440ad8e36186c25280ac81c31c6c313861b093e0eb42528c2105ba11a4056c67904fa1092022c2cd0c76089c18140058166004c05782cd0c4e02a431d8019030a14cc2b580cb042e01143278005015a1772059c0af059a189c31d8013003202cc27e811b09d21c0c0ad8169093e183423a8329037502ce01680130c5602bc166862701520c2c31d801902460a546d780b30b66038411586550ca213fc29c815d077a045c085813b03a20b04182846906a2198c13c83130f021d0425285ff0ea6169c27a422b802600b42c6853f06260eb42ea85d9094a08ac5db836f17fd08ae31386de81c30b341988493019a024c09f810b08be0cb435a86fd04560382059c0af01520a5400982cd0c4e00b4185863b04d6061425383ad07e614cc2b584bd016514ce105801904db152c16840b3842e09b405945178c4e124c06684bb022e07c214ac013015e0b3431d8019052a024c0988307029200d41de44d18a0613340b5816507520eea266c50308e602141dd83ab02d1126e2a686110a960eec0b543f380320fcc04944778b36163c24d893c865b024c08383f2853b0a1414e8286861f04c40cd427b869212c2054c0a904f602bc1668d89087909ee00c80af04f60ed41058567090e11dc168427b84f602bc00c830f04160b42187c3b5015f00b41858313061e1f22054c4e301520cb400980190a2e066c2a186550bca02bc32c432d865a004a054c4e3015112f618984a4894f195429c85dc84d716ac30c40a9802602a428b826a831f17a40c743b98bce05aa196c019052a024c09b816f097a159c2c842958e02)))) (q (q (q (ReplayFast.packedGroup 6 0xb2a184c6151a821cf42e1427d822a01b41d5827c860f08141be873d0b210c06275807b09a20814169837d007a0d820d0ca75034228da09ec13d05450b2e4b88721131e265c4c287631b4e0d441a9872912d62d8c16a87648473185444785c283e3082444a40f38a7a150c07981350cb2086411c40f381e6147c022813103e105062828115030207ac1658141023e19320dec1eb037a028c1ac8404853f0454088850503020a7c1028045023e371217fc3b505fb003c26042a785ae0a9a17dc50309d216ea17bc23d047e01bc161411d822a0a2431d8209084e1d0c0b0854d023907ce1c684328023004417b81f2829f04d40a7865885ef082c14a4129803a140c31d812885eb081471c42ef8bd213f414a820b0811061627f863b09d20074094c49b0a76082c26840ff83d20152078c555030a05a2013c2b102520784078863d05de0cc407f8013004e09a2177c09d0a0e130c21e80678c1e180403342b58fe20ad411f42ed8a06172a02ac06d00a900863ac83068023008400881f282df0824271813508361b346a0816f06c10b7e6da8092836308241698115082204f444a832b03610b6e3078de90b850b4e282811502620b4c15140918a0a045404842cf8c1e180427641cb8262072c183420782620502091c4e9003a140c104863b02c2189424d83c302460b3c32582d5040e133430b42cf86c204c4162c209112a052415ac06d0381048e10485c306fa0b5c0914055813604641d5805480170ecc005881a8307141c37681830212199a088c11110350aae30e81db1a8d014e1948052854f08143f84287874e0a42011c0230cd1099e2378156833f22740cf425785761eb20c5c1e1031500c60108030840f15341034233801e15ca0f1c54d03c50076239801c8177187c05d40e181c20c22103c2db040d08860ed8220845719fc348421b8c5e0a9a10bc3590e95084e31a8700809b044402641f1846e05220f5c5050bf106f62828488833f067c0de834d08cd078e16b85c0837711c426f863d026a1dda07cc13f01f106de6ab8664822f08ec3b48140821713cc42485d101ee0a8a079c53d044e0dca077c00f09ad038600786270645020626f844a80ef042c08b802a80e3289450a84c9143101860428702801f189c00780710c961254167863b041222543b783bd01de078c0dd8061072a0a5c0794071801e00041668209112a1cf41fe404f810222941a18a0a807f139c324400f9b5a003c16783c500ee003e6d7800107fe0b3401f83bd02ba120c0078dd706c100fe06d832100020ffc070800500e21dbc08083bd03d60b0401f86930ee6369c38e8729036e013c0f8403f8b5600fa027c04f03cd07c645c88bd083223420f3ca97153e1d7c55341b7942a286420c8a2482570f0414840719b5e01c2066c431064101c6038807789260b3c3a280cd03c601da038cdad000200141de83ff03a203840958071074215ec54541a189662b4a095c071013f187404f4071832e01c2089c61d05e903260898b08817315ec57d409f9ada02d2040c349067a225a01fc4ff007e020415e80c8807f027c06b80c8801f078c3138483076a04d41198035007e0504095863d059a00043138523090604d405c85a1001e0c7c0158393098906361838139047d036606c842c80e32c245438b0500e22b92064c5c90319018e03180c912e101de21b81a100ed032603180c8836713f409383b9058906860cc87da831f2294529831d14b9062e2a6820682d705ac22186070df1020622c8d5f01021a820c4c0130d41056e0408d64822728b4125899e821f2adc1ad8a14820f07ec1e38557043a11fa07cc041030d03ce2a5828681d31edc3dd40e589962aba064c34910e9020e041808f155d02de3b987cb016d030e2d380f4816f2adc546878d15a502d62bd85a71619023e1cf83a3150d020e1d083a314f101f650c86971309018e1a783471149017657d850f159d016630e821480af02dc161404f878216f2000c0010c8e0ef2000cdaf000100261ee80a48003000400484e30cb1008e26e84a3070e063a000c0091b0e008c004800107ba01643078a8902ba013c02b4001814a008c307815d1512013c1ff835f0456182c119800119e21cb419040598c1e0574544804f03ce0d7c15d803f1135008e02e83dd077a01740f280230b5e0ffc004863d059a110431380db06d60164031857280b301f402c864480c70b34313879f055501760048441077a015c00483bd076a08cc1bd4059810602d418d842e80af023c1da402f81f212a444b402380120ef402c805d0ae6002402b8461077a1dbc220805900460b3431383b5060212b40174023859a18f4313829708e2043c1ea8d690d1a0c0444a84b50045017616680090c7a189c14b8d6900c6002202cc05708c2036c02c405780120dec15d82b50c7a0ef402b865880b30eb4074402f8daa0ccc011c02307d60f7c1f28c8a80130024017864702b5002608980088047008c1ed83e3193900be0048113005d002606d800880a3140c21a4043846e0172011cd1f07d23232005c0510765002600480230c8e002a011c3bd001200bc2008022805f062c1bb402385de0024313837b06ee008c0a4802f0c920372017c2ff05fa00bc2ec8042805f15b4305802e8087062436a402f842e15ba011c00906f626b41ee8cf5019210c4085813b0086) (ReplayFast.packedGroup 6 0xa600380170232043417c80510082082431d800300520ac417a83090e8606742b8872f04820e1c1c880d502c900a62fd8003000a001c00b8119021a0be4028800f02ea010430e81fb043a00a401840518c76189432582d5031601ca018c5fb000a18742308519025e00c41d082250e0d010e097813b0fe60a8a018ca7d150222b45098a7f0a16099a00bc007002e16b402885030512010c37585b508ea026c0158031060d010e00380510a0618942ce8042806300c40154043802e001c021809080f301e402a8da71a7e034202ac1c50f2a23845698a7515de015451b40918736001c6d68003001e001404881d102ea027a048c2b105ea16b40ce828480f3237457d8a71159e28cc5758055835a133c2378151092101460038017008602046d68003001e0014025c1750035010e15885ad0c7608240b0823d02e20f0c037828902bd005e00380170512007c19084eb0f460cd426883ab007b078410282e1060d007e28186250c7608240b083c30b3a015418482f900560a2c0f181cb05b5005e03d80070006003c002861d0c76082402685fb02c205d40fd821d005200f400f800502ea189430e81630ca20cb416c8016807b08240f4832e805317ec0018209000e18941cd83290186074411f806d07220ec404280e30e2e0e1c2ad8043033a0a0a00fc47306120f0c1704017825e059c26382a90c5e22f4561825b14a5001e00b8003001e01e4002861d00520bb40258dad0b56146404a8101023207ec10e8007003e01441d4803d0b56046404880518a06036402840918b56140c1d483bb040a08fc056806f0311001e03c861d1b4e34fc3b986e1025e024400382990a3617bc0fe82a8812b00140258dad002e000c01482ed025e14642d58503001e01e430e8da7040634fc11786770132007c04a80a30f4610b426383fa8147192c30e8dad03f608742d585030c4a0e6c1d580b5010a0744102823f047a39140f94095825e18746d38d3f0cee080c11781fb043a1bac19a839b098e02d42968553012a028c4f0409980f21874101822f1b4e34fc0fd821d025e068404885a7073620443d140958c3a076c4cb8985131e268c17182f0812301e430e8da7062a34fc0ed800680970014001804b002d01ee2a883208097154419080298c4a003c02685fb084e00a402582890dd6071c3a14041854e19a41df83ba802f15440018005001e010400b802900f6107c2e58d5b08c619542984029821a0464312800f009a0be42138743005207d40254017800a000c007801700f6020623884df036e020203dc079003718742bd801b15f5005e00786250c7608240268161084e012c029805d0ca211140708199002e1d0c3a4833702620252025c12f0a32003c03c861d1b4e34fc31d820902c2083c11f823d00da01bc15082f90e861c5c04980eb062a001c09881db0556334467b82f319b90106001800500960c840868119001e013417c804103ea015e01487428083003c31280410c960b54196848d07ad012e001800f0096014c190820900ae0b5444c80f71ae90176213816280af082431d80810c4a0c240b1865101c2005c03682410e86015c1b0833680970c8400280030c4a003c31d820902c2012c328804d00820b54213823f00da0cb2026c4df05c9012e0078625075e010432583d6808301e430e8da70e5234fc097851908c20c5400381db19fa34bc4718b0115aa28e43af8af0800f27a44df89d7096626ba001c007071e001c00181150931000e003800303c207a4042807b0122010419085ad0562057a020c1150a0a189410482d305b60a040c340038a26001c0028003064216b415882850a0a189425d811508220724169823b06c204f2001cd8f025e146408a85050c4a08240d880030476195c13f8186800f04540208289000e07ac04c81c10802144c14f812d03e20c82020c00703d6010402581bc8083001c2828115030207ac020817f0802144c08b82b90b9e108c2a086e880372bac5458acf089e0c9a003c0050036001c05c8551001e1c846c7812f00ba013205cc5511b1e047405c405d83a2045414485511b1e18740fd87471b4e087439c87290be200f421180bf084e131c19085ab089900f60e8800f0736071c3a180b4800f006c2a88005001e1c846c7827d06021464097804d00ba02e40038085007a0c1a003c1150512363c00383b7098e18746d18da50146076c1e88cfa814726fc4eb83690ec501766c7811c809b15446c7857b023a2baa00dc551000a003c39081151b1e1874051804d03a204bc0fd8da7043a1ca42f880d70c2a006c5318ac315ba1d8c27b835106a605340c88a248037003c06b84750e5200142a887210e8e1dfc39c8d8f025e146408a850500ba006c0c0814d09ee278452e8abd1cee0d441b380cf048a0aaa02ec00f01ae154408a8d8f0612014c02e40d7822a014c2d140a39b1e0b2a026c551000a003c39081151b1e05b430e8519009a04bc051846903f6369c54089e914c620a45618add00661ca43b181db1a6a13dc1b38cc304e209d41f780e7010e0652051c11f001e1c840268307010a01b411f820900da090c3a387391b1e045419082bd0146017605f84c70af60172051c115091609e2026c1150a0a0edc2d180f9030e013405180d704850176545805d0d050c564b88985131e167c4b543019b1e003c002861d0602)) (q (ReplayFast.packedGroup 6 0x36ea037c05700b3033400d405780aa006c10480570b5a0ac4036817105ea067403780930262225447780a080af006c0b784310006003c0028057024a10c42c589fb00f22b5202bc431091d015602b801b0862000c007800500aa228c00280030036015c02a80590862003c03d849d026a0a9c2718147034e0eb404180230c3a07ec10f8da71c9615ec1f2807514e228cc4d1840315d62a2c20a841d03ee0b241398ccf02aa054c1f78087048e382203dc57b159e28cc03cc62f09960b2405d40598862017202ac431001e05bc036808300aa273c4eb84cb0e11015602c861d00aa294c50c82c906a601f202ac46b099610842ae8a8d1426015451d406d841212dc1c58131054606a42c6405586a6015202cca4b12fe28540878ab706a60b242a38325067616cc110826b14f1015e00d8431064200be0028003003605bc2c5802e80ab0b2402c402f8862123c007861d00962b5420780298996041a00dc01b005236b402a800500ae00bc10b8320805f003c017405780aa003c002802b113a0c8202ac00f000a0fe46c1802f80560f740078125067e0f2a015c02b12c20d044d7402b86960cfc4b54029800a006c001800f005236b401582a700aa015c1ee802e80af0a9c02a8dad00b9015615d800f07ba095c0b8806d03e900ae0028003005236b400d802b00ba0f74007802f8af601e2015c2bb001e18ec1ee8209005e095a014c0291b0e0c842c580050006006c0148d87026a082402282df098e00ac247405388d60512015c00f13f6012c0114029805236b4190402980060014007861d1b061a4c24787730e3a1f541d1802313ad006e002800f1b5a00ac00d8073003d006e002800f000600ac0148dad00361c8415884ef0d26015c00fc57b003d00ae2bd8055074600140298dad00e6003c57d802b13e901e630e8afb08060e8c26a810680e704d410482950c5a01b405382b480ab001400180291b5a014c09a805500ba01861588209052a07a411e40559b5a015402ec57b156501566d68209113207c43a4836d156e28542e2810f058e16cc13d405380aa0e8c0294057841e156431d820902e20584036806f05f215c404982ad026202b46808d1119ae0a8c147835512ca338a02ac00300a636b400780050d261874011820313d20f244eb4053800636b40028a4b000a2a9c54b86930c3a010200dc3a3003501462358449026500a66d68029000600142c5804b87462ae2024c0cb06ae10d2021c4cf008100a66d68028808318bc287875d085100a600780050052005e2c580168053162c014402b89aa008a014c0051602000c55c84d5001e27ec011c61d078e0bac083401f94e20d144fa401b94960d144e7401794ee0d144fd40078c920c82001c00309fa13a40798003000e0bec00180070862003c00280fd02ea13a427e8023002e16b4158801b041214f428485df0b66187421f82a880370ac417a824100da006c0304017800613a427e8023002e081400f8473010a0eec03682070f85007e0028003000e005c104802309d203f427e8431001e05d430e812700a6007c11b829b0a7a14240cd8219034610fc1548e410f8a07f41a9818e803f007c1c58242803f04c40a44017804613a400780170036007c0938053047d007e27484fd0b2204c43e1401b804613a427e81390a7a089c1514017801e13a427e870302d211cc029832f0761001e0018007002e10c40918320802f000c00380cd09fa13a424d8209002e0464028830903661cb200bc4fd09d208240b54007800603340038119041205bc31d84e90c4a005c0b881391a8223bc07082f6802f084c16140078cea10c400381850641001e381847309d213f40b483b100da052a001c0050006001c00b83dd057611e402580550096003c0cf82bb08f215440dd801a802f00a40038551000a083c1b183170dca37f400b801f06420abc0b8813f02720074162401f8aa20c841578551041e1564104804108c2007c02140178052000c00b807b021a046402082f9041218ec2818057005605c409f80f080570124015405787521d0a015c5c70aea032c06f842e805300140038003005600a41ee82bb08f2012c02ac5ab002614c2014c3dd0052012e15d8479001e18ec1048257037600be0b0824100da07d417c80568057001c2a88005041e0d8c18b86e51bfa1b9c108802f055e012c1908503075e03fc1448265041e156431d820902c20f0c0158519025e06d40ff8cc511ce33da025c4790aa2083c230801f0642156410481bb008714640978d051a320a3c100402f800a001c2a88003002e0c842a88503075e18741fc802f025e07ec10e804303a2030c1cd805c8087187431d820902c2140c1d782890f7a078c015844706fa08e41a885ef0c5e01f2014c00f033e1544040801a802f001c2a88461000a007c190820f06c60c5c3728dfd0ab208241fc8045037604bc28c8d05037207fc6e78d0e800f001c6d6801700520bb428180030c4a003c002859d025e05d430e8078806304641dd81c1040a0632014c017000e000c01482b10b5a00c40dd81df0b921782018c0051b5a003c0254029802e01ea00fcd2f06722c0200bc017000e08240208029003e0ac43978128803f17ec0028003002e0434014800702320be4028800f02ea010430e8da71a7e082400f8055003a04ec02182a30b6e0d445808e7715a9) (ReplayFast.packedGroup 6 0x251a00bc82f1485005646c8d8f155d004e00280131b5a000c22a868114d6267c32d85b71611004e6d68003002600144f84013802636b434080030dfe0fe41048193002e06ec00180e908aa16546d2850d15c9004e6d680030d02115400a84cf00260fe40c9869a80270054267845500260d2c34d40158b2a2b2a009c9990a1e14ac1fb85b8802301a41b48496801b132c23581450c5e0a943a78557040607ec106805102660e941ce82290066095408182eb04de09d40df800d03a61a7c344808d006e00ec05583710cb6077432f83cd0955002e30f86211391000e00c800b0026000c1de82bf0465000e0058daf00260b346d6800500b218ec001876f02360ef400080110b5a008c00a8305066209dc11185e4802b0744027861d0029008e03589ad096d000e02c863b0026002c1668dad0006000401580b3004a02943b782fd05a2225418181c3026204ec0578361056e150a00ac083022602dc2a380c08027002c313801500461dbc1de81ed03ca004c18f80bd026a120c11983bf0e2e168424240138016008c1de876f020236b400a82cd0c4e000c002802d0c7636bc05e811b0a96010c28c812f046208b4009864b060a0a5c13b872d006a3212009c1210c3a013c6d387730e521c740098693051900b6005876f020200546d68003000a046c021857d018e29c457d80211565008e00582ff001636bc00a86270006016431d802b03a20094059805b0046192c249847b07a9008e6d6800500c6000c30e802d008a1d1c10680230efe093c0bc822d00ae250202dc0db0015015e02b893280b3000c02acdad01b900b66d6800500c6000c3a3877f005901164b88875132e26144bf841312d5010e4a0891f12560084499402d834215dc53a402b877a002a011ca2500e2282c0208a18802b000400540139172079c50a400b803236b4002800b00061f3a005c015000636b4009800b000a029407e825f005a00ac11580830086131c01182e705d21c3c0a140438a02150c18780a8805b00140018dad0016029407e825f0e420764016822b0e3e050a016c0031b5a002c05281a70b1a16ac22c84b704d617ac28485b30c5e050c71e85470ba61a52015c5ad01fa027422c811102b6017a00ac005000636b4009869d02ea002c30e80a5002a097c082802b04561dcc38e828708da0d92015c49f098e138c09985ea802b000c6d6800b000a03740ba861d05de00542f5822b028602c41b2401589d20bbc09440139b5a000c06981ab014900466d680030149002e6d68003000a1f3c6d68003000a18740088013002a00ac31e81351b1e02942c983311256247c1a2811f0016050c115871f074e1dcc17580230e3a131c14384690eed00ae2c980031b5a004c0e685eb002a01746d68003000a247c1a2861d1b4d00560018dad0026073400880050c3a1abc00a8d8f0b2624ac48687310ee6087438e84be802b164c0098dad000617ac0018dad00260734287862f000a1abc30e8059123d004e292802a802336b400180050c3a00b40e681750d3a004416a8013026a029422b83510b26247c00a81ad0b5a050c10687730c8605ec130871d0542091412c83cf0b66069425f8409125500560018dad0c3a00143b9826103b2050c2d3876107360e84495830b0455004e6d6802d000a05d42c980031b5a07342f580050c3a010c48f40118b26000c6d6806f014a001401681430d3a07340ba861d041a093c1288253002616b448f890d035a0b241a9827300b60914150829d050a037400a801080271a7402a801302e60112037c005000636b40168175039a17ac3a3877f0b26015a016c02b00060d64016402b9b5a000c05283dd0055004e0098866805700140018dad0b2623d4015890c802723d44868173129d002e00983810d8e0e24005405d85aa36b400180051a7e1ca473b8351032205345b1836480b31cfc4864057923e12cc486405591ea0c344b8404b87ba0502022c30d141500be0828132805b0acc085402b929e092c164834b0c3a08541ba82aa803f007c09d8d8480430fc41b48416803f0b34010401b868a010a00bc35d026e0a8a001c019001e001400d84310006005c1c785250055005e00b8003003610c40078005003d005e001801b0862003c0028017071e0fe401540178006006c218800f000a1c840ba80170b5a0ac42f282cf08be07c471485c2802f0014007801b0862005c001c0030802006c00180cd0412011423287110125000e017800300960ac4014c5ad1b75000e017805505aa006c2188003001e0014014813509c610f46da802c805301741d1861d0af62b3c201802880970164017c055003608241248899005e012c2d682b1015e1792025c05505aa00bc0c5824906a218ec10481610662006c0b784310006003c002861d00ae01d411a806f0ee61c7402587d513ad012e30e87730e3a16bc27f80f50db60414095839b009610b41f6840c80eb0014001801b086209241a88057001e01d400d8431000a000c041824906a2015c30e81fb0ee6087438e80c305d604aa037c11104d1015e30e8ab9152e18bc32e85b7156d00be00d816f0862000c0078005005e01b4041806f00ae01d64eb89c309961e3202bc61d03f61dcc011821d0dc21c7406085a705d6015a037c61d139e25fc55b81fb03b61e5a02bc291102a11ac413405580aa01bc15885ad00ae))) (q (q (ReplayFast.packedGroup 5 0x23640158ae480370a9c12e400d800a00346d6800313e200445358345000e006c5658023002e007423580250e9e2a1a012c2b1096d008e6d680030c4a13f407e84bb11b2065c516852915c9006e0068dad000627c40038acb0d0236b40018af907ba006c535400d800e00941c7843100460034001802d002e11ac00e8005150e27c453583450e9d008e012800708620e3c04b8003005a0c8400280030d02008c0ba876315c9005e00b8aae801b00340038025093204242d784ff013a01240888431064218ec10482f90ae100360018007004a0e3c218802d001a007400289f111b205d40178aae803b06bc072400d800e00941c78123000e009427484d103c2081416b801d01fe000c1c784310ce61a0401e8703006218140e78259001a15fc27c4025800600446d68025005a19cc1908455099e086c2ca80228067236403f8a6a805b149c56540258f1e2be2008c38f000d003656588d9145a0c74572400b8b022c12003c0050022001c0058003005a27c44cf894703aa14945168b0901920dec1bb82a106a20f82005c00308621a1a003c40b0022000c136800b09c21a04270800315ca05bc5828007034e2a1c0fc8b08800f05bc27180068017000c205826d00220094005802d13e2000c5658aaf08d6132c0068033160a01b4041855680672abc265846b1b4e155c391808308561b02006c0031596267c585800314d620ec41f800c8047000c0114025802210e400180251b5a27c456588d900662abc26580528067000c6d6840b13e22364565899f0d0229ac008826d09fa13a417d8a870c5e0224106824d006605f4175856515ca0d9c3b1403386d2204c29e40258006102c1368025001600b453589f1107e20ec4cf8acb16160034557402d88620042012c003081609b4008803f14d61a044cf8acb11b22c2c0128185150e02242288597083a098c1ef83cd05ba2b92012c011007e0c82011c3510492065a009c0ed06260c444dc4011800a36b40018af90026000c6d68011041e07bc34089f1133e2b940eb830d069614345358025155e03a43a88a870b5600b42788a2d0056008c46c402b820a00aa016c51909de33fa012c00315ca012c46c80251596011c20f8d5b029d0096286899f069611bc0128a87072e055c516402b880e1732009c0131b5a000c5854025899e1a92008cdad000600444f8402388da022c6d28d4d07360562008cdad0006251c31080231b5a1c840018ae50022133c0748acb037618f402683310fa6065c03440119b5a1c840018a6b0cf2010439c8acb002201cc3e94023802636b400184011615004e2cc8005002636b40018af8802700140098dad0006) (ReplayFast.packedGroup 4 0x2abc0108af880271dbc0034011800e002c0078584801b036c003400b800e18dc007876f003e0ef2004c001000f00340058003000e004c6c18686800f002c0038dad0011003602a800b800e003400582b1002210040b7802880230014008816d001636b4006800700062be42008015004e2a1c584873715c900466d6800315f223640088a6b035a27c43408175001a00745438023002e03a4041801a804736b40018a87089e00b200ec003001636b4003800d00c22be453581ad13e20bb400b80e9020a2b9401584968023001c00582b11b5a0034001889d15f227c401280e90039002e006800b09c200440b7832080170014005401b85260312005c00d0036002c011800313e229ac1a281350ce62be454384530d02001c1328461005e005423e84d5011e0eb466a83c7083a00e4371402f800627c45358345150e1a040d6802d02ee005a016c41f0a1214ba005c01b0046000c006802d000e04d4339806703e2002a016c0030036008c00682a704ba1a043398af901d21154019402b9b2a19c200dc00d093a083c00183630036008c5858af9150e114c0158135062e118404183ad0dca335467486a701f500ae00382af001a009623c81ba8047361c006401b8006001c157800d1b0e2be44f8801b09e203a400e809d03060de200eca2d155e)) (q (ReplayFast.packedGroup 2 0x1c1668627000a1e7c1da80bd05f9001600180ef000d000e003800b000600240068d830026046c6d78004801b001c00780a51b06002e0038daf000e000c004800b002200343b780058202005400282c111b22b2c535812115ca0d24288801700ca2a1c6a78b08802f065c2948a2c802b000c0028acb14d6) (ReplayFast.packedGroup 1 0xc8007059a000c00280090c1a192c0ae800109060ed410585a100ee0efc24340098006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28594 : (runProg 6 (evenMask 217) (s28594,get4 s28594 0) p28594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h80 h87 h91 h94 h100 h103 h109 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4584,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z942 u27 27),Z5512,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1897,Z6508,Z1897,Z1897⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4945,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,Z5736,Z1121,Z1121⟩,⟨Z2151,Z6826,Z2151,Z2151⟩,Z3352⟩,⟨⟨Z440,(R Z5084 u117 117),Z440,Z440⟩,⟨(R (R u91 Z1388 91) u92 92),Z5850,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨(R u126 Z2390 126),Z7608,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3645⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5277 u109 109),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),Z6188,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 (R u36 Z2672 36) 52),Z3883⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4644 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R Z5563 u109 109),Z982,Z982⟩,⟨Z1952,Z6616,Z1952,Z1952⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z295,(R Z4987 u117 117),Z295,Z295⟩,⟨Z1182,(R Z5768 u114 114),Z1182,Z1182⟩,⟨Z2198,Z6882,Z2198,Z2198⟩,Z3425⟩,⟨⟨Z491,Z5138,Z491,Z491⟩,⟨Z1461,Z5942,Z1461,Z1461⟩,⟨Z2454,Z7809,Z2454,Z2454⟩,Z3713⟩,⟨⟨(R u71 Z745 71),(R Z5303 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1724 36),Z6268,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2738,Z4156⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4688 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5610,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1990 7),Z6706,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u52 (R u28 Z3091 28) 52)⟩,⟨⟨(R u7 Z335 7),(R (R Z5030 u109 109) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u87 87),(R Z5798 u117 117),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2239,Z7088,Z2239,Z2239⟩,Z3498⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z5176,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u62 Z1509 62),Z6028,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2505 u80 80) u128 128),Z3776⟩,⟨⟨(R u65 Z840 65),(R Z5369 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6348 u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u63 Z2840 63),Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4915 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5634 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6766,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z386 u80 80),(R Z5052 u117 117),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u28 Z1289 28),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2274,Z7349,Z2274,Z2274⟩,Z3566⟩,⟨⟨Z631,Z5206,Z631,Z631⟩,⟨(R (R Z1603 u87 87) u127 127),Z6104,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,Z2655,Z3837⟩,⟨⟨Z891,(R Z5395 u109 109),Z891,Z891⟩,⟨(R u36 Z1833 36),Z6428,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z2928 u128 128),(R Z4406 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4603,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z952 91),Z5518,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z6524,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,(R u121 Z2957 121)⟩,⟨⟨Z267,Z4950,Z267,Z267⟩,⟨(R Z1127 u94 94),Z5744,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2162 u46 46),Z6857,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3372⟩,⟨⟨(R u76 Z467 76),(R Z5109 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R Z5858 u114 114) u117 117),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2401,Z7654,Z2401,Z2401⟩,Z3663⟩,⟨⟨Z705,(R Z5287 u109 109),Z705,Z705⟩,⟨(R u65 Z1692 65),Z6208,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 Z2677 52),Z3955⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z986 52),(R (R Z5573 u114 114) u117 117),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1963,Z6636,Z1963,Z1963⟩,Z3018⟩,⟨⟨(R u7 Z303 7),Z5007,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1205,(R Z5774 u114 114),Z1205,Z1205⟩,⟨Z2212,(R Z6937 u80 80),Z2212,Z2212⟩,Z3443⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5153 u117 117),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1471 u61 61),Z5968,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2472,Z7826,Z2472,Z2472⟩,Z3733⟩,⟨⟨(R u71 Z751 71),Z5310,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z6284,Z1743,Z1743⟩,(R (R Z2744 u54 54) u61 61),(R Z4173 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,Z5614,Z1027,Z1027⟩,⟨(R u7 Z1996 7),Z6724,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,⟨⟨(R u7 Z339 7),(R Z5034 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z5804 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z7164,Z2243,Z2243⟩,Z3505⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z5184,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u62 Z1516 62),(R Z6044 u80 80),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u57 Z2518 57),Z3783⟩,⟨⟨(R u65 Z849 65),(R Z5376 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1819 36),Z6368,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z4294⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4921,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1079,(R Z5640 u114 114),Z1079,Z1079⟩,⟨Z2083,Z6773,Z2083,Z2083⟩,Z3317⟩,⟨⟨(R u1 Z398 1),Z5060,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1300 28),(R Z5829 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u76 Z2281 76),(R Z7463 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3583⟩,⟨⟨(R Z650 u109 109),(R Z5231 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1612 28),Z6120,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2659,Z3866⟩,⟨⟨Z902,Z5401,Z902,Z902⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6448,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R u57 Z2935 57),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4624 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z972 28),(R Z5538 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1931,Z6580,Z1931,Z1931⟩,(R u121 Z2961 121)⟩,⟨⟨Z287,(R Z4971 u109 109),Z287,Z287⟩,⟨(R u7 Z1137 7),Z5754,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,Z6863,Z2180,Z2180⟩,Z3384⟩,⟨⟨(R u76 Z477 76),Z5117,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1409 28),(R Z5869 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 Z2413 63),Z7708,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3674⟩,⟨⟨(R u7 Z714 7),(R Z5292 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z6232,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u52 Z2681 52),(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4675 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 (R u28 Z990 28) 52),Z5578,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1973,Z6656,Z1973,Z1973⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z316 7),Z5014,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1221,(R Z5779 u117 117),Z1221,Z1221⟩,⟨Z2222,Z7017,Z2222,Z2222⟩,Z3452⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5161 u117 117),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1490,Z5984,Z1490,Z1490⟩,(R Z2479 u64 64),Z3739⟩,⟨⟨(R Z780 u12 12),Z5341,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6304 u80 80),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R Z2821 u114 114) u117 117),Z4184⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4716 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z5621 u117 117),Z1044,Z1044⟩,⟨(R u36 Z2042 36),Z6748,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z343 7),Z5040,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R Z5811 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z7212,Z2248,Z2248⟩,Z3527⟩,⟨⟨Z609,Z5190,Z609,Z609⟩,⟨Z1553,Z6060,Z1553,Z1553⟩,(R u52 Z2563 52),Z3806⟩,⟨⟨Z864,(R Z5384 u114 114),Z864,Z864⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6384,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,(R u52 Z2897 52),Z4369⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4929 u109 109),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1098 u54 54),Z5645,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u121 Z2112 121),Z6807,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3321⟩,⟨⟨(R u65 Z418 65),Z5068,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5835 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2310,(R Z7470 u80 80),Z2310,Z2310⟩,Z3591⟩,⟨⟨Z654,Z5245,Z654,Z654⟩,⟨(R Z1630 u64 64),Z6144,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R Z2663 u116 116),Z3875⟩,⟨⟨(R Z913 u114 114),(R Z5406 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1874,Z6468,Z1874,Z1874⟩,(R u57 Z2945 57),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4632 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z978 28),Z5557,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6600,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2965⟩,⟨⟨Z291,Z4981,Z291,Z291⟩,⟨(R u7 Z1145 7),(R (R Z5762 u109 109) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z6869,Z2187,Z2187⟩,Z3412⟩,⟨⟨(R u76 Z481 76),(R Z5121 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5898,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z7724,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3707⟩,⟨⟨(R u7 Z722 7),(R Z5298 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z6248,Z1706,Z1706⟩,(R u52 (R u36 Z2685 36) 52),Z4114⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4684 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1008,Z5584,Z1008,Z1008⟩,⟨(R u7 Z1981 7),Z6680,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z324 71),Z5019,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1225,Z5786,Z1225,Z1225⟩,⟨Z2233,(R Z7073 u80 80),Z2233,Z2233⟩,Z3470⟩,⟨⟨(R u76 Z574 76),(R (R Z5168 u109 109) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1498 u94 94),Z6004,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2491,Z3759⟩,⟨⟨(R u1 Z817 1),(R Z5346 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z6324 u80 80),Z1765,Z1765⟩,(R u63 Z2830 63),(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R (R Z5628 u109 109) u117 117),Z1054,Z1054⟩,⟨Z2070,Z6758,Z2070,Z2070⟩,(R u63 Z3228 63)⟩,⟨⟨(R u71 Z364 71),(R Z5045 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5819 u109 109) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u36 Z2256 36),Z7275,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3534⟩,⟨⟨Z621,(R Z5200 u109 109),Z621,Z621⟩,⟨(R u91 Z1580 91),Z6080,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2613,Z3829⟩,⟨⟨Z879,(R (R Z5391 u109 109) u114 114),Z879,Z879⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6408,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,Z2914,Z4393⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4939,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5715,Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z6813,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3331⟩,⟨⟨(R u65 Z427 65),Z5078,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1378 91),(R Z5841 u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7503,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3609⟩,⟨⟨(R Z675 u46 46),Z5266,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6172,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u52 Z2668 52),Z3879⟩,⟨⟨Z917,(R Z5413 u117 117),Z917,Z917⟩,⟨Z1888,Z6484,Z1888,Z1888⟩,(R u121 Z2949 121),Z4535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4590 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z943 u27 27),(R Z5513 u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6512,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4946 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5738 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2157 u46 46),Z6833,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3353⟩,⟨⟨Z450,Z5086,Z450,Z450⟩,⟨(R (R u91 Z1389 91) u92 92),(R Z5854 u114 114),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨(R u126 Z2391 126),Z7615,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3647⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5278,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1677 1),Z6192,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u52 (R u36 Z2674 36) 52),Z3884⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4650 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 Z983 52),(R Z5564 u109 109),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1954,Z6620,Z1954,Z1954⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z296,Z4988,Z296,Z296⟩,⟨Z1195,(R Z5770 u117 117),Z1195,Z1195⟩,⟨Z2207,Z6892,Z2207,Z2207⟩,Z3427⟩,⟨⟨Z493,(R Z5142 u114 114),Z493,Z493⟩,⟨Z1464,Z5950,Z1464,Z1464⟩,⟨Z2459,Z7812,Z2459,Z2459⟩,Z3716⟩,⟨⟨(R u71 Z746 71),Z5305,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1726 36),Z6272,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R Z2740 u54 54) u61 61),(R Z4160 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4695 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5611 u114 114),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z6708,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u7 Z336 7),(R Z5031 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u87 87),Z5800,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2240,Z7092,Z2240,Z2240⟩,Z3500⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5178 u114 114),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u62 Z1510 62),Z6032,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2506 u80 80) u128 128),Z3778⟩,⟨⟨(R u65 Z843 65),Z5371,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6352,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),Z4261⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4917 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5636,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6767,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z387,Z5054,Z387,Z387⟩,⟨(R u28 Z1290 28),(R (R Z5825 u109 109) u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u76 Z2275 76),Z7373,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3570⟩,⟨⟨Z646,Z5222,Z646,Z646⟩,⟨Z1606,Z6108,Z1606,Z1606⟩,Z2656,Z3840⟩,⟨⟨Z892,(R Z5397 u114 114),Z892,Z892⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6432,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R (R Z2929 u116 116) u128 128),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4612,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z958 91),Z5519,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,Z6532,Z1924,Z1924⟩,(R u121 Z2958 121)⟩,⟨⟨Z268,Z4966,Z268,Z268⟩,⟨(R Z1128 u94 94),Z5745,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2164,Z6858,Z2164,Z2164⟩,Z3373⟩,⟨⟨(R u76 Z469 76),(R Z5111 u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u91 Z1393 91),(R Z5860 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2402,Z7659,Z2402,Z2402⟩,Z3665⟩,⟨⟨(R u7 Z707 7),(R (R Z5288 u109 109) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z6212,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 (R u36 Z2678 36) 52),Z4056⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4666,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z987 28),(R Z5574 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1966,Z6640,Z1966,Z1966⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z304 7),(R Z5008 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1206,(R (R Z5775 u114 114) u117 117),Z1206,Z1206⟩,⟨Z2214,(R Z6938 u80 80),Z2214,Z2214⟩,Z3445⟩,⟨⟨(R Z519 u27 27),Z5155,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1472 u61 61),(R Z5972 u80 80),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7827,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R Z754 u80 80),(R Z5334 u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1756,Z6292,Z1756,Z1756⟩,(R u126 Z2812 126),(R Z4176 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,Z5615,Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z6725,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z340 7),(R Z5036 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),(R Z5805 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u36 Z2244 36),Z7166,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3517⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5185,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u62 Z1518 62),Z6048,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u121 Z2547 121),Z3801⟩,⟨⟨(R u65 Z854 65),(R Z5378 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1820 36),Z6372,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2878,Z4295⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4923,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1082,(R Z5641 u114 114),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z6778,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3318⟩,⟨⟨(R u1 Z404 1),Z5064,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1302 28),(R Z5830 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u76 Z2284 76),(R Z7464 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3585⟩,⟨⟨(R Z651 u109 109),Z5233,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1614,Z6124,Z1614,Z1614⟩,(R Z2660 u116 116),Z3868⟩,⟨⟨Z904,(R Z5403 u114 114),Z904,Z904⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6452,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,(R u57 Z2939 57),(R Z4446 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4628 u109 109) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z5540,Z973,Z973⟩,⟨Z1937,Z6584,Z1937,Z1937⟩,(R u121 Z2962 121)⟩,⟨⟨Z288,(R Z4975 u117 117),Z288,Z288⟩,⟨(R u7 Z1139 7),(R Z5755 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,Z6864,Z2183,Z2183⟩,Z3385⟩,⟨⟨(R u76 Z478 76),Z5118,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1412 28),Z5878,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u63 Z2415 63),Z7714,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3675⟩,⟨⟨(R u7 Z716 7),Z5293,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R Z6236 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u52 (R u36 Z2682 36) 52),Z4103⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4676 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,Z5579,Z997,Z997⟩,⟨Z1974,Z6660,Z1974,Z1974⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z317 7),(R Z5015 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,Z5781,Z1222,Z1222⟩,⟨Z2223,Z7024,Z2223,Z2223⟩,Z3454⟩,⟨⟨(R u76 Z526 76),Z5163,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1495 u94 94),Z5988,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R Z2480 u46 46) u64 64),Z3754⟩,⟨⟨(R Z783 u12 12),Z5342,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6308 u80 80),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2825,Z4200⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,Z5623,Z1046,Z1046⟩,⟨Z2044,(R Z6749 u80 80),Z2044,Z2044⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z344 7),(R Z5042 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R Z5812 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2250 36),Z7244,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3528⟩,⟨⟨Z615,Z5194,Z615,Z615⟩,⟨(R u63 Z1557 63),Z6068,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u52 Z2564 52),Z3808⟩,⟨⟨Z873,(R Z5386 u117 117),Z873,Z873⟩,⟨(R u36 Z1825 36),Z6392,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2902 u54 54) u64 64),Z4377⟩⟩,⟨⟨⟨Z194,(R Z4933 u117 117),Z194,Z194⟩,⟨(R Z1101 u54 54),(R Z5647 u117 117),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u121 Z2117 121),Z6810,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨(R u65 Z421 65),(R Z5069 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5838 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2313,(R Z7471 u80 80),Z2313,Z2313⟩,Z3593⟩,⟨⟨Z657,(R Z5262 u114 114),Z657,Z657⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6148,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,(R Z2664 u116 116),Z3876⟩,⟨⟨(R Z914 u114 114),(R Z5408 u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1876,Z6472,Z1876,Z1876⟩,(R u57 Z2946 57),Z4457⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4633 u109 109) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5559 u109 109),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6604,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z292,(R Z4983 u109 109),Z292,Z292⟩,⟨(R u7 Z1146 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,Z6871,Z2188,Z2188⟩,Z3413⟩,⟨⟨(R u76 Z482 76),(R Z5123 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1450,Z5906,Z1450,Z1450⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z7727,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3708⟩,⟨⟨(R u7 Z723 7),(R (R Z5299 u114 114) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6252,Z1712,Z1712⟩,(R u52 (R u36 Z2686 36) 52),Z4116⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4685 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1017 u92 92),Z5606,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1984 7),Z6688,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u71 Z327 71),(R Z5025 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1226,(R (R Z5790 u109 109) u114 114),Z1226,Z1226⟩,⟨Z2236,(R Z7077 u80 80),Z2236,Z2236⟩,Z3471⟩,⟨⟨(R u76 Z576 76),(R Z5170 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1499,Z6008,Z1499,Z1499⟩,(R Z2501 u128 128),Z3762⟩,⟨⟨(R u1 Z823 1),Z5347,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1773 36),(R Z6328 u80 80),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u63 Z2833 63),Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4910,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1071 u87 87) u117 117),(R Z5629 u109 109),(R (R Z1071 u87 87) u117 117),(R (R Z1071 u87 87) u117 117)⟩,⟨Z2071,Z6760,Z2071,Z2071⟩,(R u63 Z3229 63)⟩,⟨⟨(R u71 Z366 71),(R Z5047 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5820 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2259 36),(R Z7298 u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3545⟩,⟨⟨Z623,Z5201,Z623,Z623⟩,⟨Z1582,Z6084,Z1582,Z1582⟩,Z2629,Z3830⟩,⟨⟨Z882,(R Z5392 u109 109),Z882,Z882⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6416,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2920,Z4396⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4941,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R Z5717 u109 109),Z1108,Z1108⟩,⟨(R Z2131 u109 109),Z6814,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3335⟩,⟨⟨(R u65 Z430 65),(R Z5080 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1379 91),Z5845,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7549,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3610⟩,⟨⟨(R Z676 u46 46),(R Z5271 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z6176 u80 80),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,(R u52 (R u36 Z2669 36) 52),Z3880⟩,⟨⟨(R Z938 u27 27),Z5415,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1893,Z6492,Z1893,Z1893⟩,(R u121 Z2950 121),Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4595,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z945 91),Z5514,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z6516,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,(R u121 Z2955 121)⟩,⟨⟨Z247,(R Z4948 u117 117),Z247,Z247⟩,⟨(R Z1124 u94 94),(R Z5740 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2159 u46 46),Z6836,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3355⟩,⟨⟨Z459,(R Z5107 u109 109),Z459,Z459⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5855 u114 114),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R u126 Z2393 126),Z7624,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3649⟩,⟨⟨(R Z703 u94 94),Z5283,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1678 1),Z6200,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u52 Z2675 52),Z3885⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z984 28),Z5570,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1957,Z6628,Z1957,Z1957⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z297,Z4989,Z297,Z297⟩,⟨Z1197,Z5771,Z1197,Z1197⟩,⟨Z2209,Z6920,Z2209,Z2209⟩,Z3428⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5146,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1469 u61 61),Z5956,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2461,Z7816,Z2461,Z2461⟩,Z3719⟩,⟨⟨(R u71 Z748 71),(R Z5307 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1727 36),Z6276,(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R (R Z2741 u54 54) u61 61),(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4699,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5612,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6714,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,⟨⟨(R u7 Z337 7),(R (R Z5032 u109 109) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1233 u87 87),(R Z5802 u114 114),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2241,Z7104,Z2241,Z2241⟩,Z3501⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5180 u114 114),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u62 Z1513 62),Z6036,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2507,Z3780⟩,⟨⟨(R u65 Z845 65),(R Z5374 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6356,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4263⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4918,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z5638 u114 114),Z1076,Z1076⟩,⟨(R (R Z2079 u100 100) u103 103),Z6771,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z389 1),Z5057,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1291 28),(R (R Z5826 u109 109) u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u76 Z2278 76),Z7385,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3581⟩,⟨⟨(R Z647 u109 109),(R Z5227 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1607 28),(R Z6112 u80 80),(R u28 Z1607 28),(R u28 Z1607 28)⟩,Z2657,Z3854⟩,⟨⟨Z895,(R Z5399 u117 117),Z895,Z895⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6436,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,(R (R Z2930 u116 116) u128 128),(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z966 u87 87),(R Z5534 u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1925,Z6572,Z1925,Z1925⟩,(R u121 Z2959 121)⟩,⟨⟨Z269,Z4968,Z269,Z269⟩,⟨(R u7 Z1132 7),(R Z5748 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2169,Z6859,Z2169,Z2169⟩,Z3375⟩,⟨⟨(R u76 Z470 76),Z5113,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1405 28),(R Z5864 u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u63 Z2404 63),Z7675,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3666⟩,⟨⟨(R u7 Z710 7),(R Z5289 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z6216,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2679 52),Z4068⟩⟩,⟨⟨⟨Z35,Z4668,Z35,Z35⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5575 u114 114),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1971,Z6644,Z1971,Z1971⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z309 7),Z5010,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1207,(R Z5776 u114 114),Z1207,Z1207⟩,⟨Z2217,(R Z6939 u80 80),Z2217,Z2217⟩,Z3446⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z5159 u114 114),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1485,Z5976,Z1485,Z1485⟩,⟨(R (R Z2477 u46 46) u64 64),Z7847,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3737⟩,⟨⟨Z774,(R Z5336 u117 117),Z774,Z774⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6296 u80 80),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u126 Z2813 126),Z4180⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4712 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1034,(R Z5617 u109 109),Z1034,Z1034⟩,⟨Z2030,Z6728,Z2030,Z2030⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z5038 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5807 u117 117),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2245,Z7171,Z2245,Z2245⟩,Z3519⟩,⟨⟨Z599,(R Z5187 u117 117),Z599,Z599⟩,⟨(R u62 Z1519 62),Z6052,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u121 Z2548 121),Z3803⟩,⟨⟨(R u65 Z856 65),Z5379,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6376,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u52 Z2885 52),Z4306⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4924,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1084,(R Z5643 u117 117),Z1084,Z1084⟩,⟨(R u57 Z2089 57),(R Z6786 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R u1 Z405 1),(R Z5065 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1313,(R (R Z5832 u109 109) u117 117),Z1313,Z1313⟩,⟨(R u76 Z2287 76),(R Z7465 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3586⟩,⟨⟨Z652,(R Z5241 u114 114),Z652,Z652⟩,⟨(R u28 Z1618 28),Z6128,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R Z2661 u116 116),Z3873⟩,⟨⟨Z907,(R (R Z5404 u114 114) u117 117),Z907,Z907⟩,⟨Z1871,Z6460,Z1871,Z1871⟩,(R u57 Z2940 57),(R Z4448 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4630 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z975 28),Z5549,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6588,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2963 121)⟩,⟨⟨Z289,Z4976,Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5757 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,Z6865,Z2185,Z2185⟩,Z3386⟩,⟨⟨(R u76 Z479 76),(R Z5119 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5886,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2423,Z7719,Z2423,Z2423⟩,Z3677⟩,⟨⟨(R u7 Z719 7),(R Z5294 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z6240,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u52 (R u36 Z2683 36) 52),Z4104⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4680 u114 114) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,(R Z5581 u117 117),Z999,Z999⟩,⟨Z1975,Z6664,Z1975,Z1975⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z318 71),(R Z5017 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R Z5783 u117 117),Z1223,Z1223⟩,⟨Z2224,Z7059,Z2224,Z2224⟩,Z3458⟩,⟨⟨(R u91 (R u76 Z529 76) 91),(R Z5165 u109 109),(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,⟨(R Z1496 u94 94),Z5996,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2481,Z3756⟩,⟨⟨Z811,(R Z5344 u109 109),Z811,Z811⟩,⟨(R Z1763 u114 114),(R Z6316 u80 80),(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2826,Z4201⟩⟩,⟨⟨⟨Z87,Z4724,Z87,Z87⟩,⟨Z1047,(R Z5625 u109 109),Z1047,Z1047⟩,⟨(R u36 Z2047 36),Z6752,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z361 71),(R (R Z5043 u114 114) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5814,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u36 Z2253 36),Z7267,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3530⟩,⟨⟨Z618,Z5195,Z618,Z618⟩,⟨(R u63 Z1568 63),Z6072,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u52 Z2576 52),Z3809⟩,⟨⟨Z875,Z5387,Z875,Z875⟩,⟨(R u52 (R u36 Z1826 36) 52),Z6400,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,Z2907,(R Z4389 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4935,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1102 u54 54),(R Z5648 u117 117),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u121 Z2119 121),Z6811,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3324⟩,⟨⟨(R u65 Z422 65),Z5071,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1339 u94 94),(R (R Z5839 u114 114) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7479 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3594⟩,⟨⟨Z658,Z5263,Z658,Z658⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6160,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2665,Z3877⟩,⟨⟨(R Z915 u114 114),Z5410,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1879,Z6476,Z1879,Z1879⟩,(R u57 Z2947 57),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4636 u109 109) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z980 52),(R Z5561 u109 109),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6612,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z293,Z4984,Z293,Z293⟩,⟨(R u7 Z1148 7),(R Z5765 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6874,Z2189,Z2189⟩,Z3422⟩,⟨⟨Z484,Z5124,Z484,Z484⟩,⟨Z1455,Z5910,Z1455,Z1455⟩,⟨(R (R Z2452 u103 103) u127 127),Z7798,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3710⟩,⟨⟨(R u7 Z725 7),(R Z5300 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1714 36),Z6260,(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2731,Z4122⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4686 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5608,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z6692,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z5027,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1227,(R Z5794 u109 109),Z1227,Z1227⟩,⟨Z2237,(R Z7079 u80 80),Z2237,Z2237⟩,Z3488⟩,⟨⟨(R u76 Z581 76),(R Z5172 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 Z1504 62),Z6012,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R Z2503 u80 80) u128 128),Z3763⟩,⟨⟨(R u1 Z828 1),(R Z5348 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,(R Z6332 u80 80),Z1791,Z1791⟩,(R u63 Z2836 63),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4913 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5630 u109 109),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2072,Z6761,Z2072,Z2072⟩,(R u63 Z3230 63)⟩,⟨⟨(R u71 Z367 71),Z5049,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R Z5821 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2269,Z7317,Z2269,Z2269⟩,Z3547⟩,⟨⟨Z625,(R Z5202 u114 114),Z625,Z625⟩,⟨(R u91 Z1585 91),Z6092,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2632,Z3833⟩,⟨⟨Z884,(R (R Z5393 u109 109) u117 117),Z884,Z884⟩,⟨(R u36 Z1831 36),Z6420,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2925 u116 116) u128 128),(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4942,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z5723,Z1114,Z1114⟩,⟨Z2136,Z6815,Z2136,Z2136⟩,Z3341⟩,⟨⟨(R u65 Z431 65),Z5081,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1384 91),(R Z5847 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u126 Z2386 126),Z7558,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3619⟩,⟨⟨(R Z678 u46 46),(R Z5273 u117 117),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1659,Z6180,Z1659,Z1659⟩,(R u52 Z2670 52),Z3881⟩,⟨⟨Z940,Z5510,Z940,Z940⟩,⟨Z1894,Z6500,Z1894,Z1894⟩,(R u121 Z2951 121),Z4571⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4600 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,(R Z5517 u117 117),Z947,Z947⟩,⟨(R (R Z1922 u109 109) u117 117),Z6520,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u121 Z2956 121)⟩,⟨⟨Z263,Z4949,Z263,Z263⟩,⟨(R Z1126 u94 94),(R Z5741 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2161 u46 46),Z6856,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3357⟩,⟨⟨(R Z461 u12 12),Z5108,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z5857 u114 114) u117 117),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R u126 Z2394 126),Z7627,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3661⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5286 u109 109) u114 114),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),Z6204,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 (R u36 Z2676 36) 52),Z3918⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4655,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5572 u114 114),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1959,Z6632,Z1959,Z1959⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z298,Z5005,Z298,Z298⟩,⟨Z1203,Z5772,Z1203,Z1203⟩,⟨Z2210,Z6923,Z2210,Z2210⟩,Z3441⟩,⟨⟨(R Z515 u12 12),(R Z5151 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1470 u61 61),Z5964,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2463,Z7823,Z2463,Z2463⟩,Z3722⟩,⟨⟨(R u71 Z749 71),(R Z5308 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z6280,Z1729,Z1729⟩,(R (R Z2743 u54 54) u61 61),(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4702,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R Z5613 u117 117),Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z6715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u7 Z338 7),(R Z5033 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R (R Z5803 u114 114) u117 117),Z1235,Z1235⟩,⟨Z2242,Z7149,Z2242,Z2242⟩,Z3503⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5181 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u62 Z1515 62),Z6040,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u57 Z2512 57),Z3782⟩,⟨⟨(R u65 Z847 65),Z5375,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u103 103),Z6360,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z4292 u114 114)⟩⟩,⟨⟨⟨Z141,Z4919,Z141,Z141⟩,⟨Z1077,(R (R Z5639 u114 114) u117 117),Z1077,Z1077⟩,⟨(R (R Z2081 u100 100) u103 103),Z6772,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z392 1),Z5059,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1299 28),(R (R Z5828 u109 109) u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2280,Z7396,Z2280,Z2280⟩,Z3582⟩,⟨⟨(R Z649 u109 109),(R Z5229 u114 114),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1611 28),Z6116,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2658,Z3861⟩,⟨⟨Z901,Z5400,Z901,Z901⟩,⟨(R u36 Z1836 36),Z6440,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u57 Z2933 57),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z5537,Z970,Z970⟩,⟨Z1928,Z6576,Z1928,Z1928⟩,(R u121 Z2960 121)⟩,⟨⟨Z270,Z4969,Z270,Z270⟩,⟨(R u7 Z1135 7),Z5750,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z6860,Z2177,Z2177⟩,Z3382⟩,⟨⟨Z476,Z5116,Z476,Z476⟩,⟨(R u28 Z1407 28),Z5866,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u63 Z2407 63),Z7679,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3671⟩,⟨⟨(R u7 Z713 7),(R Z5290 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z6224,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u52 (R u36 Z2680 36) 52),(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4674 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z989 52),(R Z5577 u117 117),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1972,Z6652,Z1972,Z1972⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z314 7),(R Z5013 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1219,(R Z5777 u114 114),Z1219,Z1219⟩,⟨Z2220,(R Z6941 u80 80),Z2220,Z2220⟩,Z3451⟩,⟨⟨(R u76 Z523 76),Z5160,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1487,Z5980,Z1487,Z1487⟩,(R (R Z2478 u46 46) u64 64),Z3738⟩,⟨⟨(R Z779 u12 12),Z5338,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1760 u100 100),(R Z6300 u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 Z2818 126),Z4182⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4714 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R Z5619 u114 114),Z1038,Z1038⟩,⟨(R u36 Z2041 36),Z6731,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z342 7),Z5039,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),Z5809,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2247 36),Z7207,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3521⟩,⟨⟨Z606,(R Z5188 u117 117),Z606,Z606⟩,⟨(R u62 Z1520 62),Z6056,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2556 u114 114) u117 117),Z3805⟩,⟨⟨Z859,Z5380,Z859,Z859⟩,⟨(R u36 Z1822 36),Z6380,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2888,Z4308⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4928,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1088,Z5644,Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z6793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3320⟩,⟨⟨(R u65 Z415 65),(R Z5067 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R (R Z5833 u109 109) u117 117),Z1322,Z1322⟩,⟨(R Z2289 u100 100),(R Z7469 u80 80),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3589⟩,⟨⟨Z653,(R Z5243 u117 117),Z653,Z653⟩,⟨(R u28 Z1623 28),Z6136,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R Z2662 u116 116),Z3874⟩,⟨⟨(R Z912 u114 114),(R Z5405 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1873,Z6464,Z1873,Z1873⟩,(R u57 Z2941 57),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4631 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,Z5552,Z976,Z976⟩,⟨(R Z1946 u46 46),Z6592,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z2964 121)⟩,⟨⟨Z290,Z4977,Z290,Z290⟩,⟨(R u7 Z1143 7),Z5759,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,Z6866,Z2186,Z2186⟩,Z3388⟩,⟨⟨(R u76 Z480 76),Z5120,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),Z5890,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2434,Z7723,Z2434,Z2434⟩,Z3689⟩,⟨⟨(R u7 Z720 7),Z5296,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z6244,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2684 52),(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4682 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,(R Z5582 u117 117),Z1002,Z1002⟩,⟨Z1976,Z6672,Z1976,Z1976⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z320 71),Z5018,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,(R Z5784 u117 117),Z1224,Z1224⟩,⟨Z2228,(R Z7068 u80 80),Z2228,Z2228⟩,Z3469⟩,⟨⟨(R u91 Z538 91),(R (R Z5166 u109 109) u114 114),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1497 u94 94),Z6000,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2485,Z3758⟩,⟨⟨(R u1 Z814 1),Z5345,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6320 u80 80),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u63 Z2827 63),(R Z4221 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4904,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z5626 u109 109) u114 114),Z1049,Z1049⟩,⟨Z2054,Z6756,Z2054,Z2054⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u71 Z363 71),(R Z5044 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5817 u109 109) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2254,Z7268,Z2254,Z2254⟩,Z3531⟩,⟨⟨Z620,Z5198,Z620,Z620⟩,⟨(R Z1574 u27 27),Z6076,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R Z2585 u54 54),Z3823⟩,⟨⟨Z877,Z5388,Z877,Z877⟩,⟨(R u36 Z1827 36),Z6404,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2908,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4938,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5650,Z1103,Z1103⟩,⟨(R u121 Z2123 121),Z6812,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3326⟩,⟨⟨(R u65 Z424 65),Z5077,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5840 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7498,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3596⟩,⟨⟨Z663,(R Z5264 u117 117),Z663,Z663⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6168,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,(R u52 Z2667 52),Z3878⟩,⟨⟨(R Z916 u114 114),(R Z5412 u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1885,Z6480,Z1885,Z1885⟩,(R (R u57 Z2948 57) u61 61),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4642 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z981 28),(R (R Z5562 u109 109) u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1951,Z6614,Z1951,Z1951⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z294,(R Z4985 u114 114),Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z5766 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6878,Z2194,Z2194⟩,Z3424⟩,⟨⟨Z485,Z5125,Z485,Z485⟩,⟨Z1459,Z5918,Z1459,Z1459⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z7808,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,Z3712⟩,⟨⟨(R u71 Z742 71),(R Z5301 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1723 36),Z6264,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2735,Z4124⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4687 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5609 u109 109),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1987 7),Z6700,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3071⟩,⟨⟨Z334,(R Z5029 u109 109),Z334,Z334⟩,⟨Z1228,(R Z5796 u114 114),Z1228,Z1228⟩,⟨Z2238,Z7087,Z2238,Z2238⟩,Z3489⟩,⟨⟨(R u76 Z587 76),(R Z5174 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1507 62),Z6020,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R Z2504 u80 80) u128 128),Z3775⟩,⟨⟨(R u1 Z830 1),Z5350,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1805,(R Z6340 u80 80),Z1805,Z1805⟩,(R u63 Z2839 63),Z4246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4914,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5632 u114 114),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2076,(R Z6764 u80 80),Z2076,Z2076⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z370 71),(R Z5051 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,(R (R Z5823 u109 109) u114 114),Z1288,Z1288⟩,⟨(R u76 Z2272 76),Z7340,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3550⟩,⟨⟨Z628,(R Z5204 u117 117),Z628,Z628⟩,⟨(R u91 Z1591 91),Z6100,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2652,Z3835⟩,⟨⟨Z885,(R Z5394 u109 109),Z885,Z885⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6424,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,(R (R Z2926 u116 116) u128 128),(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4944 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R Z5730 u109 109),Z1118,Z1118⟩,⟨Z2145,Z6823,Z2145,Z2145⟩,Z3351⟩,⟨⟨Z436,(R Z5082 u114 114),Z436,Z436⟩,⟨(R u91 Z1386 91),(R Z5848 u117 117),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u126 Z2388 126),Z7561,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨Z683,Z5275,Z683,Z683⟩,⟨(R u1 Z1666 1),Z6184,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2671 52),Z3882⟩,⟨⟨(R Z941 u27 27),Z5511,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1895,Z6504,Z1895,Z1895⟩,(R u121 Z2952 121),Z4582⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28594 ok28594)
