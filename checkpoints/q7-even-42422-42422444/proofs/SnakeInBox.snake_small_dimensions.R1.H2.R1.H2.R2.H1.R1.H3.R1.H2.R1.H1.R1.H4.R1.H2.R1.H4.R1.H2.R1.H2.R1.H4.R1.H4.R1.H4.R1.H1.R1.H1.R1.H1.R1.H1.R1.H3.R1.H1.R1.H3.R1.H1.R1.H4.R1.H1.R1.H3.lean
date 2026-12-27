import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s37422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 936836693758705690) (lf 57349)) (node (lf 864779649745649808) (lf 119853881704459) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042086981) (lf 8043645209526441345082) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 7453160220494521352200) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 79791760605869320014209030) (lf 85770966892568) (lf 122056528953438) (lf 79791760605869320014209030)) (node (lf 102815948431523) (lf 105560230330392) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 9150611986836148224064) (lf 110514274869385) (lf 110514274869385)) (node (lf 1958063) (lf 7453376393276635529224) (lf 1958063) (lf 1958063))) (node (node (lf 5436219409) (lf 94567060045864) (lf 7453340383171314171946) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1026906483658948636) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027399313) (lf 119853881704534) (lf 14027399313) (lf 14027399313)) (node (lf 3227907) (lf 7674593209172499939340) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 900825487650652224) (lf 999910174930747466) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 1035944469373550632) (lf 12953559197) (lf 12953559197)) (node (lf 16644776148) (lf 134703731703882) (lf 16644776148) (lf 16644776148)) (node (lf 3440941) (lf 765693307493105684) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597573) (lf 3375461) (lf 8191264180520473935898) (lf 1597573)) (node (lf 15235080355) (lf 85764591550488) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 102261695545402) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127008828350631) (lf 999887087334047752) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 9060319256) (lf 7453277329477995986980) (lf 1663115)) (node (lf 11068532859376786292772) (lf 1026937269984591896) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 99740291179273090748661770) (lf 9150539933640156676168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007667) (lf 1071931485487693832) (lf 1007667) (lf 1007667))) (node (node (lf 5570256915) (lf 125353654517800) (lf 891809490222497840) (lf 5570256915)) (node (lf 417811) (lf 1035913683316555804) (lf 417811) (lf 417811)) (node (lf 1531272257522516036) (lf 1117019159479009382) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195149) (lf 7453367388276404027404) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1116998269764829248) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 1117019159478976552) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 1103489672657010736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440955) (lf 8781559987581718446100) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409392645) (lf 3244399) (lf 999890387479543846) (lf 1409392645)) (node (lf 1026915284114751620) (lf 5100601368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007083520195) (lf 9150611983537613340730) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282196222757368004680) (lf 7305658325498614562824) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 774704907278172292) (lf 136347495104523) (lf 765703203097755686) (lf 774704907278172292)) (node (lf 6936768500368374268044) (lf 126450951569432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531386436) (lf 116554004594764) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121147479) (lf 666609717644263436) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677893637) (lf 1026915282100977708) (lf 999907981276201030) (lf 1677893637)) (node (lf 12416508055) (lf 102259682132008) (lf 12416508055) (lf 12416508055)) (node (lf 9003002018649834291348) (lf 1103463281961631756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277079) (lf 7453178241490100633620) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638221) (lf 125351037075467) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171377) (lf 7822320301741961707564) (lf 106115557171377) (lf 106115557171377)) (node (lf 12913148743045081579550) (lf 134703328591940) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195205) (lf 6272631657866327261206) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3539321) (lf 936856485370658884) (lf 1105927)) (node (lf 57727649128487) (lf 1116987273641295896) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933166964745) (lf 1116998268757835840) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693613) (lf 7969786148149640167432) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302667) (lf 954848888546885643) (lf 7453367402570055188518) (lf 1302667)) (node (lf 7449600047) (lf 837755298369716252) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1117019159478976588) (lf 14966989007) (lf 14966989007)) (node (lf 2007277) (lf 855771899526365196) (lf 2007277) (lf 2007277))) (node (node (lf 10256777027746147745798) (lf 954865381221548043) (lf 7969903271426765963326) (lf 10256777027746147745798)) (node (lf 11585104749883086422042) (lf 954873077803057192) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 5973401673) (lf 134702523645972) (lf 5973401673) (lf 5973401673)) (node (lf 3227941) (lf 1071944682177413140) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 116557561544788) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 954857686116761644) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 7231754255613330292744) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 7674737329858134196246) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3440987) (lf 7453223280784909303834) (lf 548869)) (node (lf 2617548835) (lf 1035953265466703883) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 7822320309438543102010) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 6051225685288554807304) (lf 1892455) (lf 1892455))) (node (node (lf 900799099506311300) (lf 9328459800) (lf 7453232293481722200100) (lf 900799099506311300)) (node (lf 837764100167843978) (lf 109956934729752) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 119311039013061) (lf 954873077803089992) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906513073) (lf 891787499989942280) (lf 15906513073) (lf 15906513073))) (node (node (lf 14026940557) (lf 102263909990440) (lf 7674755355251759988778) (lf 14026940557)) (node (lf 11215908654132547092496) (lf 8412670146501176623132) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6107603027) (lf 1117018059967332438) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 7969759128750899150860) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 954868679756480519) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 125351037157416) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 1103478676735262756) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 909828289731313684) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204363) (lf 3506533) (lf 747687708834709540) (lf 1204363)) (node (lf 1351717) (lf 900805692213133336) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 8412670162993851039802) (lf 56629748359235) (lf 56629748359235)) (node (lf 127008761233574) (lf 6493992579054663139336) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 81000833945388945089052676) (lf 9060401176) (lf 909828290805055524) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 119852807929880) (lf 97318390292621) (lf 97318390292621)) (node (lf 119860593516682) (lf 109958277021768) (lf 119860593516682) (lf 119860593516682)) (node (lf 13651140118577370775602) (lf 6051198665889813790732) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14161191059) (lf 136348502523944) (lf 972874283515314224) (lf 14161191059)) (node (lf 12550824099) (lf 864785690750451752) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522401300) (lf 1103472077786349576) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162383) (lf 8191264172823892541452) (lf 3162383) (lf 3162383))) (node (node (lf 1279038238836817932) (lf 109960491614280) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 837764093791649836) (lf 12819325087) (lf 12819325087)) (node (lf 990912328639266970) (lf 134703463465030) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162431) (lf 7453178242589612261398) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 891809493980594224) (lf 4630683653)) (node (lf 10846892702916925472774) (lf 125351036780568) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1035937878814244998) (lf 7822320312737077985344) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030211084363) (lf 8191102041038283653128) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 647185) (lf 85771235426332) (lf 7969786164642314584102) (lf 647185)) (node (lf 8707709974640019669132) (lf 900805692213231644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 1117009263874179148) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264484952) (lf 6272568601973985820684) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 83418980732527781374738436) (lf 94565113888779) (lf 972888582535184458) (lf 83418980732527781374738436)) (node (lf 104465954128038) (lf 1035930175722176552) (lf 104465954128038) (lf 104465954128038)) (node (lf 52232641470535) (lf 1103475376589717516) (lf 52232641470535) (lf 52232641470535)) (node (lf 3424537) (lf 747685509006147604) (lf 3424537) (lf 3424537))) (node (node (lf 6936696433977169445004) (lf 9329000524) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869299194305118384) (lf 8486403088396713525292) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6376071249) (lf 1103512763877933126) (lf 6376071249) (lf 6376071249)) (node (lf 3211591) (lf 7453232285785140805654) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3391869) (lf 936857584882286662) (lf 581639)) (node (lf 57727112224777) (lf 954865381221548056) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 8486457142587358347328) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941677) (lf 891813890416492552) (lf 1941677) (lf 1941677))) (node (node (lf 1433735) (lf 85771235803164) (lf 7674755353052736733222) (lf 1433735)) (node (lf 16040468655) (lf 864776895462899740) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 116555346788436) (lf 16040714443) (lf 16040714443)) (node (lf 1941693) (lf 936836692819181580) (lf 1941693) (lf 1941693))) (node (node (lf 13745439023113) (lf 981886979388424203) (lf 7674737355146901635140) (lf 13745439023113)) (node (lf 105015911276699) (lf 1035937872303685672) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882073) (lf 134702523662358) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260711) (lf 7674584206371291693076) (lf 3260711) (lf 3260711))) (node (node (lf 14966595743) (lf 119855827861590) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 8486484153190006341676) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 720657313366704136) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 909809595080851478) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3244383) (lf 7453277323980437848090) (lf 286739)) (node (lf 3422871587) (lf 1117018060974129252) (lf 3422871587) (lf 3422871587)) (node (lf 125908377215173) (lf 8486403096093294919738) (lf 125908377215173) (lf 125908377215173)) (node (lf 65427989127207) (lf 747685508200841224) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1138699) (lf 102263641554968) (lf 828755800930730020) (lf 1138699)) (node (lf 26941055131661) (lf 1117002666804314136) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211819716) (lf 1035937872303718472) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15973613744) (lf 8191264170624869285896) (lf 15973613744) (lf 15973613744))) (node (node (lf 11879587985) (lf 9060319272) (lf 8781559999676346351658) (lf 11879587985)) (node (lf 106114751766673) (lf 1035913683047989276) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 1026940568922259546) (lf 14295916739) (lf 14295916739)) (node (lf 3514795) (lf 7969786150348663422988) (lf 3514795) (lf 3514795))) (node (node (lf 120407194820755) (lf 105562176667712) (lf 120407194820755) (lf 120407194820755)) (node (lf 1432179320012783646) (lf 1026940568519524392) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 12765696389844703002650) (lf 134702523793446) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3375413) (lf 855765300040679444) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3309929) (lf 891802896910827556) (lf 1597587)) (node (lf 55528357437477) (lf 1026906483658555416) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151012419) (lf 102261695627322) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273498665) (lf 7969732104954111623176) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 86321394720901) (lf 125353386082328) (lf 7453367401470543560740) (lf 86321394720901)) (node (lf 130303739125925) (lf 136347495612440) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162635) (lf 981894677043822664) (lf 59928820162635) (lf 59928820162635)) (node (lf 1859795) (lf 828743704692031500) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 900814492534374444) (lf 104465953521726) (lf 12013756563)) (node (lf 20669939732) (lf 94563771711528) (lf 20669939732) (lf 20669939732)) (node (lf 117112149942421) (lf 1103486371437723656) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 5682272796012252938260) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682651) (lf 109958276907019) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926223028272) (lf 9150422824656682041388) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832803997) (lf 134705074077790) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 101165808402454) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3506547) (lf 111063023747146) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 837764092583575576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 8486403099391829803072) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261609002) (lf 828755799051681800) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 647199) (lf 837755296490422283) (lf 891813892429758502) (lf 647199)) (node (lf 3288719399) (lf 1035913683047612444) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1026940568519524428) (lf 5302214727) (lf 5302214727)) (node (lf 16712106200) (lf 7674521151578461880332) (lf 16712106200) (lf 16712106200))) (node (node (lf 116558702747794) (lf 864793392096739386) (lf 999917876880851032) (lf 116558702747794)) (node (lf 104465551376534) (lf 105558217064488) (lf 104465551376534) (lf 104465551376534)) (node (lf 65427317907479) (lf 1103492968776024076) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244315) (lf 855771900063236116) (lf 3244315) (lf 3244315))) (node (node (lf 8117414155484147122316) (lf 116557292945492) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869298094524989600) (lf 94563771973676) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 193520355442768) (lf 134704670769240) (lf 193520355442768) (lf 193520355442768)) (node (lf 3342663) (lf 909828289865531414) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3506557) (lf 936859783905542218) (lf 1630343)) (node (lf 58826892337187) (lf 1035930175722176536) (lf 58826892337187) (lf 58826892337187)) (node (lf 57730333810761) (lf 1026926274868330560) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076833839) (lf 101164197412872) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695919) (lf 1026906483658555403) (lf 972868785957175334) (lf 1695919)) (node (lf 12819226791) (lf 9150449837458353291292) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 9150566961834990714964) (lf 1712209) (lf 1712209)) (node (lf 1949918) (lf 6493992581253686394892) (lf 1949918) (lf 1949918))) (node (node (lf 1261056275853262868) (lf 1026922978950807610) (lf 936856481612562500) (lf 1261056275853262868)) (node (lf 855787295844221082) (lf 5771984936) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426865689) (lf 1103475377529241626) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162411) (lf 828753600833699860) (lf 3162411) (lf 3162411))) (node (node (lf 12819095703) (lf 126453166162006) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 1026915280154820652) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 7305577260705321746440) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375445) (lf 738678310154043418) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 101165405372442) (lf 1106053)) (node (lf 12013838499) (lf 126450951569419) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276696404162) (lf 102260353368122) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029808136231) (lf 891800696276959240) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 105557411430411) (lf 765702103586127908) (lf 614411)) (node (lf 59926672416805) (lf 126450682920984) (lf 59926672416805) (lf 59926672416805)) (node (lf 972891882211803272) (lf 8043735289215570313288) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 974931) (lf 8191291192222633558024) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 9060401192) (lf 7453340386469849055280) (lf 1204243)) (node (lf 864788446912544912) (lf 9150566931048665137180) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 981901281160872082) (lf 1117012562409242714) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260681) (lf 972878683977744396) (lf 3260681) (lf 3260681))) (node (node (lf 8043618172539944263818) (lf 1026926277217255488) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575611) (lf 1035953265466703912) (lf 12953575611) (lf 12953575611)) (node (lf 122610379350171) (lf 1103500667102363686) (lf 122610379350171) (lf 122610379350171)) (node (lf 3506485) (lf 891794097059708948) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3441003) (lf 101166211137574) (lf 872488965)) (node (lf 125905692565667) (lf 94560953106456) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 981886980462428218) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 6494001586253917896712) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 6346382602072256233604) (lf 7113736203) (lf 972867686445547556) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 1117012562409111576) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 9150611991234194735176) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040053) (lf 7453151215494289850380) (lf 2040053) (lf 2040053))) (node (node (lf 1677893651) (lf 94567328743468) (lf 107764488405060) (lf 1677893651)) (node (lf 12416606375) (lf 94565113888808) (lf 12416606375) (lf 12416606375)) (node (lf 121510330671253) (lf 1103496267042521096) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227925) (lf 675621314945531924) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230797) (lf 116557561364556) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 8412580083304722071596) (lf 106115691421873) (lf 106115691421873)) (node (lf 6376087631) (lf 1103490773510832196) (lf 6376087631) (lf 6376087631)) (node (lf 3506497) (lf 972865490509299734) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 909831589071503422) (lf 13221601413)) (node (lf 26940786663461) (lf 981879282806915096) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852103) (lf 105558888251456) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742821) (lf 828759097586614280) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187975) (lf 900805696709787676) (lf 999900283486847014) (lf 1187975)) (node (lf 4228243499) (lf 8412490002516081475612) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1035953265466703948) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 738678309214519308) (lf 1007707) (lf 1007707))) (node (node (lf 47830433718291) (lf 900822189384204346) (lf 7453376422963449479230) (lf 47830433718291)) (node (lf 34638576050203) (lf 1026926274868150312) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401685) (lf 1103464382010146836) (lf 5973401685) (lf 5973401685)) (node (lf 3391773) (lf 936836693356052500) (lf 3391773) (lf 3391773))) (node (node (lf 4228112411) (lf 1026937269984591883) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 94565114150956) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 6051162634893771505672) (lf 7181475939) (lf 7181475939)) (node (lf 3162443) (lf 7453340372176197894166) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79790579942186610048679940) (lf 105562176487435) (lf 1071967772726902858) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 954868679756480536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877828) (lf 8412697187890150195264) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1958119) (lf 7453367386077380771848) (lf 1958119) (lf 1958119))) (node (node (lf 3288473613) (lf 85769020735499) (lf 792726999885283370) (lf 3288473613)) (node (lf 26941189365801) (lf 8486403079600620503068) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436448841) (lf 9150621005030519259220) (lf 5436448841) (lf 5436448841)) (node (lf 15973728446) (lf 7969732107153134878732) (lf 15973728446) (lf 15973728446))) (node (node (lf 50031738724379) (lf 102263910383674) (lf 8191291226307494019142) (lf 50031738724379)) (node (lf 12953559227) (lf 7114162216) (lf 12953559227) (lf 12953559227)) (node (lf 103972048106303450790821912) (lf 134701181567012) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3309867) (lf 6494019607249497178132) (lf 3309867) (lf 3309867))) (node (node (lf 106113677893777) (lf 136348770959446) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505150531) (lf 7379562422871689527354) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134568226422339960868) (lf 720658412878348296) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3490133) (lf 855771900465889306) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90117) (lf 3342681) (lf 972865490777735194) (lf 90117)) (node (lf 105563922088080) (lf 119856096428122) (lf 105563922088080) (lf 105563922088080)) (node (lf 97926090784102505085681668) (lf 8412580091001303466042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 7674521149379438624776) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 110510650499205) (lf 85763786211339) (lf 130852622024808) (lf 110510650499205)) (node (lf 6862972516324592599178) (lf 1116998268757737496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311039013063) (lf 1035933474525855808) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040960209) (lf 7674737322161552801800) (lf 16040960209) (lf 16040960209))) (node (node (lf 9731940489) (lf 94560953106443) (lf 7453367404769078444074) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 1035913683047907356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912791167120) (lf 1117012562409111638) (lf 114912791167120) (lf 114912791167120)) (node (lf 3252619) (lf 828755799320117260) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 900825483422728203) (lf 972891875701358672) (lf 87421711769747)) (node (lf 12684992669) (lf 116555346772008) (lf 12684992669) (lf 12684992669)) (node (lf 136354006204616) (lf 134704671227992) (lf 136354006204616) (lf 136354006204616)) (node (lf 3457325) (lf 7453277320681902964756) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3391845) (lf 909811794104107034) (lf 1204359)) (node (lf 12013887651) (lf 774704900767711256) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276696404100) (lf 1116994970222952506) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407143297191) (lf 87970057879560) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 9328754712) (lf 7969786163542802956324) (lf 1155085)) (node (lf 11068532857727317475340) (lf 1035944469373550616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99740291233317385788735498) (lf 981894675970048072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 126452897726504) (lf 7674755358550294872112) (lf 10134659219)) (node (lf 1532083) (lf 9150620974244193681436) (lf 1532083) (lf 1532083)) (node (lf 1531272257522515988) (lf 1103458883646619656) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244301) (lf 7453376395475658784780) (lf 3244301) (lf 3244301))) (node (node (lf 1279038238836817932) (lf 1116998270033264704) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 136347495776296) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867210) (lf 1103492971191943216) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473723) (lf 936830093333495828) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 91270203375654) (lf 2483134469)) (node (lf 125355399856260) (lf 116553870016536) (lf 125355399856260) (lf 125355399856260)) (node (lf 127007486189767) (lf 9150620990736868098106) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282128667113555558440) (lf 7453232278088559411208) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 139275) (lf 136348770959384) (lf 828759099599880230) (lf 139275)) (node (lf 8707709976289488486564) (lf 1117019159478976536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386380) (lf 981901273039798348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7986798679) (lf 8781316788803793485836) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704458261) (lf 1026915279751708683) (lf 108864000032838) (lf 5704458261)) (node (lf 12819259559) (lf 954865381221548072) (lf 12819259559) (lf 12819259559)) (node (lf 52232775721031) (lf 666609718919331852) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293463) (lf 7674539170375017906196) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682637) (lf 125353654517836) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171361) (lf 900814489246040108) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070927) (lf 1103496271203270726) (lf 14967070927) (lf 14967070927)) (node (lf 3227973) (lf 6493992586751244533782) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3187075) (lf 999906880153960516) (lf 73735)) (node (lf 57727112241161) (lf 864793387331960856) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 954868679890862144) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315497005) (lf 792708308187611144) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433739) (lf 954848892238331932) (lf 7453376409769309945894) (lf 1433739)) (node (lf 11879702699) (lf 837755299711893532) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 136347495776332) (lf 16040730831) (lf 16040730831)) (node (lf 2007261) (lf 882793497290637324) (lf 2007261) (lf 2007261))) (node (node (lf 10256777031044682629126) (lf 954865384912748602) (lf 8191264200311683235902) (lf 10256777031044682629126)) (node (lf 105016045559979) (lf 109956934729768) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901719) (lf 1103500665894404116) (lf 8120901719) (lf 8120901719)) (node (lf 3162407) (lf 6272631656766815633428) (lf 3162407) (lf 3162407))) (node (node (lf 10805829787) (lf 1117009264881107028) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 9150539918246993887276) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 7305541231908302716936) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 891795196571336726) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 828753601236353050) (lf 155659)) (node (lf 2885984291) (lf 1035953267949748324) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 900822185827434554) (lf 117111478853827) (lf 117111478853827)) (node (lf 65428391796839) (lf 6125012661583527231496) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 109960357789828) (lf 94567060045848) (lf 7969741127546529169444) (lf 109960357789828)) (node (lf 837765199679471754) (lf 1026930672914726936) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912455598217) (lf 109956934762568) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973843152) (lf 8781541966586139164680) (lf 15973843152) (lf 15973843152))) (node (node (lf 10805715081) (lf 105557411561483) (lf 7969903260431649685546) (lf 10805715081)) (node (lf 106114751783085) (lf 8486457122796149047324) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 1117019159478976598) (lf 6107619411) (lf 6107619411)) (node (lf 3326211) (lf 765688909446594572) (lf 3326211) (lf 3326211))) (node (node (lf 120407060603027) (lf 954868683179196480) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 126450683002920) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 134702523777060) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 972878684514615316) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3539301) (lf 765702107344224292) (lf 1335435)) (node (lf 3020202019) (lf 85767007469592) (lf 3020202019) (lf 3020202019)) (node (lf 47834058006599) (lf 954865382698156090) (lf 47834058006599) (lf 47834058006599)) (node (lf 130857387475110) (lf 828752500516749320) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 81000834017446539126980612) (lf 9328836632) (lf 101166076461092) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 125351037157400) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860392116362) (lf 1117002666804428872) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007267) (lf 6124985642184786214924) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 136348770959400) (lf 1071953475720249392) (lf 10403111059)) (node (lf 12550824083) (lf 900814488306286632) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 1103475376321282056) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211535) (lf 909804097522712588) (lf 3211535) (lf 3211535))) (node (node (lf 156132597465100) (lf 981894679258415176) (lf 156132597465100) (lf 156132597465100)) (node (lf 1564847) (lf 7822257251347178405932) (lf 1564847) (lf 1564847)) (node (lf 999919527894007962) (lf 134703731900490) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211583) (lf 738678309885607958) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 909823892490108976) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 126450682626072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177416278150) (lf 900825484362317888) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930564976683) (lf 747672311913824264) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 253963) (lf 774704900767711243) (lf 792724800862027814) (lf 253963)) (node (lf 8707709976289488437388) (lf 954848888546983964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 125351037157452) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 6493929530858903093260) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108525670547) (lf 94567328989228) (lf 111063023288394) (lf 117108525670547)) (node (lf 104465954128022) (lf 102261695397928) (lf 104465954128022) (lf 104465954128022)) (node (lf 47834326425623) (lf 134702523580428) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522841) (lf 765699907515662356) (lf 3522841) (lf 3522841))) (node (node (lf 8117288054694580748428) (lf 136348502523980) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194305118368) (lf 900814490588217388) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 193520355442768) (lf 972891876976427088) (lf 193520355442768) (lf 193520355442768)) (node (lf 3227975) (lf 6494019608349008805910) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3416479) (lf 972886381901316166) (lf 1122439)) (node (lf 57727649128457) (lf 102260353220632) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745221) (lf 954868681233039424) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 909828288926007304) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 981870486713761803) (lf 8191264187117543702566) (lf 1695879)) (node (lf 11745452199) (lf 7822284264148849655836) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1117009263874195540) (lf 14966972615) (lf 14966972615)) (node (lf 1810621) (lf 972865489838211084) (lf 1810621) (lf 1810621))) (node (node (lf 48929945346069) (lf 981886982677020730) (lf 7969885260326791331908) (lf 48929945346069)) (node (lf 105015911211163) (lf 109958276907048) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 1103489670912180246) (lf 5973385289) (lf 5973385289)) (node (lf 3309863) (lf 7969732111551181389844) (lf 3309863) (lf 3309863))) (node (node (lf 10671579287) (lf 119856096297046) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 981879283881033772) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971973) (lf 6124985639985762959368) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211601) (lf 8781559988681230073878) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 891813891624452122) (lf 548883)) (node (lf 6644097059) (lf 1117018059967332363) (lf 6644097059) (lf 6644097059)) (node (lf 117111478853765) (lf 900822187169611834) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 792721504474628104) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 106507) (lf 102258473893899) (lf 7305676355290286866468) (lf 106507)) (node (lf 24741897609229) (lf 116553870311448) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 109958276939848) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15839396016) (lf 909801898499457032) (lf 15839396016) (lf 15839396016))) (node (node (lf 14027071633) (lf 116557292929064) (lf 972870984980430890) (lf 14027071633)) (node (lf 12953460909) (lf 85769021210652) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 9150612001129799385178) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 792710507210866700) (lf 3178761) (lf 3178761))) (node (node (lf 120409073868947) (lf 105558888153099) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575611) (lf 1035947767908483112) (lf 12953575611) (lf 12953575611)) (node (lf 12765696389844702937114) (lf 101166210834470) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3391797) (lf 7453367392674450538516) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3342697) (lf 909817295420342308) (lf 1597603)) (node (lf 6778331173) (lf 1035913683047514136) (lf 6778331173) (lf 6778331173)) (node (lf 56630687883331) (lf 1116994970223034426) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755017) (lf 738665112659066888) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95117487743109) (lf 125351036649483) (lf 7453376408669798318116) (lf 95117487743109)) (node (lf 130303739125901) (lf 1026940568519524376) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 9150566955237920948296) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 900814492802809900) (lf 891820490707484740) (lf 14161240211)) (node (lf 169328146415636) (lf 981879282806915112) (lf 169328146415636) (lf 169328146415636)) (node (lf 121510599237829) (lf 1103489669972656136) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326223) (lf 720658413683654676) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 1117002667811340360) (lf 86322065875085) (lf 86322065875085)) (node (lf 21475369022) (lf 864785691555921964) (lf 21475369022) (lf 21475369022)) (node (lf 121510666338460) (lf 16443179112) (lf 121510666338460) (lf 121510666338460)) (node (lf 3375425) (lf 855771900197453846) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 118759605141592) (lf 13221568645)) (node (lf 15503515811) (lf 94563100622872) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964805) (lf 900825485704495168) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261412394) (lf 7305676339897124077576) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 647215) (lf 837755301926486044) (lf 909828290939273254) (lf 647215)) (node (lf 4228259887) (lf 85769020833820) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1035947767908483148) (lf 6375989323) (lf 6375989323)) (node (lf 16712106168) (lf 720660612170072076) (lf 16712106168) (lf 16712106168))) (node (node (lf 116558232961156) (lf 864793387331960843) (lf 118759604682840) (lf 116558232961156)) (node (lf 16711688377) (lf 954868679756480552) (lf 16711688377) (lf 16711688377)) (node (lf 65426780905495) (lf 1103496267310956556) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277083) (lf 882793497827508244) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615890572) (lf 116557561380948) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 981879282807177260) (lf 1597507) (lf 1597507)) (node (lf 23623041104) (lf 134705073422430) (lf 23623041104) (lf 23623041104)) (node (lf 3408201) (lf 972878684648833046) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 3539325) (lf 972888580924571722) (lf 1122313)) (node (lf 58827831877675) (lf 102261695397912) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852041) (lf 1035933474257289280) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503516619794991923246) (lf 1071957875511640072) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7600842271574581133446) (lf 1026906486276390940) (lf 828759099868315690) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 900805692481929244) (lf 16040452263) (lf 16040452263)) (node (lf 44535523156041) (lf 8486529211176512684116) (lf 44535523156041) (lf 44535523156041)) (node (lf 1949886) (lf 828752500785184780) (lf 1949886) (lf 1949886))) (node (node (lf 1261056275853246472) (lf 1035930175722176523) (lf 972885278631592004) (lf 1261056275853246472)) (node (lf 855787295844155546) (lf 119852807847976) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901705) (lf 134702523695130) (lf 8120901705) (lf 8120901705)) (node (lf 3195179) (lf 7305658332095684329492) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 7114244107) (lf 14966579351) (lf 14966579351)) (node (lf 42336097181763) (lf 9150611975841031946284) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134568226422340206660) (lf 7453151213295266594824) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3391829) (lf 747685509408800794) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 7453340374375221149722) (lf 1138821)) (node (lf 15235063971) (lf 1117019160754192486) (lf 15235063971) (lf 15235063971)) (node (lf 954873085387358340) (lf 981886979388571706) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798918) (lf 909815094786473992) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155211) (lf 105562444922904) (lf 828759099465662500) (lf 1155211)) (node (lf 59926672416781) (lf 7114162200) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 8412670170690432434248) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 936823496263729160) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 119856096297000) (lf 7453367408067613327408) (lf 1543675923)) (node (lf 1466419) (lf 8486529180390187106332) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1035953265735155812) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 101164465848332) (lf 3293449) (lf 3293449))) (node (node (lf 8043618171440365453450) (lf 1035933476472012864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 125351439925288) (lf 1581247) (lf 1581247)) (node (lf 121510733373595) (lf 1103512761730449446) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522869) (lf 7674755343157132083220) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 891803996422455334) (lf 1409359877)) (node (lf 125905692565637) (lf 102258474024984) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 9150566947541339553850) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 828753600028393480) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 702640716170477700) (lf 9329000472) (lf 1071946878650482724) (lf 702640716170477700)) (node (lf 103915728511117) (lf 1035953265466703896) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 1035937872572366920) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 7674512144379207122956) (lf 2007269) (lf 2007269))) (node (node (lf 5704425491) (lf 954857688062918700) (lf 909835988728627270) (lf 5704425491)) (node (lf 12416606359) (lf 1116987273641295912) (lf 12416606359) (lf 12416606359)) (node (lf 9003002018649834406084) (lf 1103500665089097736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162391) (lf 720660612706942996) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 9060401228) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 8486367059599694495788) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376054863) (lf 1103496271069052996) (lf 6376054863) (lf 6376054863)) (node (lf 3522881) (lf 999887088273571862) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 104464342908990) (lf 11074183301)) (node (lf 22542605918217) (lf 1026915279751708696) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 981890277923455040) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742797) (lf 7231916385199915925512) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302673) (lf 85767007469579) (lf 101166210678822) (lf 1302673)) (node (lf 7449468971) (lf 8486276978811053899804) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 125351439925324) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 747685508469276684) (lf 1007675) (lf 1007675))) (node (node (lf 47830836387863) (lf 102259682131979) (lf 7674737351848366751806) (lf 47830836387863)) (node (lf 32439015923739) (lf 105560230330408) (lf 32439015923739) (lf 32439015923739)) (node (lf 48934106603593) (lf 134700913033236) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440925) (lf 972865490375082004) (lf 3440925) (lf 3440925))) (node (node (lf 6375596059) (lf 1026937272601968724) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 1116987273641558060) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 6124949611188743929864) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 7453367393773962166294) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760533807327459983364) (lf 9060319243) (lf 114359947558992) (lf 79791760533807327459983364)) (node (lf 90068884532267570048622602) (lf 105558888153112) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99135754527527676485877768) (lf 981890278997311552) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911055) (lf 7674728314962298044424) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957261) (lf 85771235967004) (lf 909828291207708714) (lf 5435957261)) (node (lf 35737416605737) (lf 900805694495195164) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436448785) (lf 1117009263874359380) (lf 5436448785) (lf 5436448785)) (node (lf 3162371) (lf 738667311682322444) (lf 3162371) (lf 3162371))) (node (node (lf 85231410240267290920763402) (lf 1116994971229945914) (lf 936857581124190278) (lf 85231410240267290920763402)) (node (lf 12685107373) (lf 136347495530536) (lf 12685107373) (lf 12685107373)) (node (lf 136903762026697) (lf 134701986873392) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326251) (lf 7453250299084138692628) (lf 3326251) (lf 3326251))) (node (node (lf 864779649745649808) (lf 1026940568519524363) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 46734412161093) (lf 864793388137316410) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 6124994647185017716744) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539285) (lf 882793498230161434) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 6272631660065350516762) (lf 155653)) (node (lf 105563922071696) (lf 1117012562409111563) (lf 105563922071696) (lf 105563922071696)) (node (lf 97926681079912863791333380) (lf 864793390150582330) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 675614717875765256) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 79174032212100) (lf 85771235328024) (lf 6494001601647080685604) (lf 79174032212100)) (node (lf 783720904639398026) (lf 109956263641112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912455614601) (lf 9150620994035402981440) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960177) (lf 7969885227341442498568) (lf 16040960177) (lf 16040960177))) (node (node (lf 10805715085) (lf 94567328481320) (lf 7453376411968333201450) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 85769021128732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1035953265466703958) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 7453250294686092181516) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 105562176585792) (lf 999913473465630800) (lf 102815008792731)) (node (lf 864795044787617948) (lf 1117009263874179112) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16644776136) (lf 118757994225752) (lf 16644776136) (lf 16644776136)) (node (lf 3506477) (lf 7969786154746709934100) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335431) (lf 3424613) (lf 8781559990880253329434) (lf 1335431)) (node (lf 15235113123) (lf 837755296490422296) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 954865381355978810) (lf 1630279) (lf 1630279)) (node (lf 130857387704518) (lf 6125057697579801018376) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 42334217805837) (lf 116557292929048) (lf 792723701350400036) (lf 42334217805837)) (node (lf 11068532859376786243596) (lf 116555346771992) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 981897982089117834) (lf 1026930672914841672) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 5682263784414951669772) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 126453166161960) (lf 7969903263730184568880) (lf 10403094675)) (node (lf 1466531) (lf 1116978477548781596) (lf 1466531) (lf 1466531)) (node (lf 12544182333624451366932) (lf 1103466580228128776) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293453) (lf 7674755338759085572108) (lf 3293453) (lf 3293453))) (node (node (lf 156132597514260) (lf 954873081494143048) (lf 156132597514260) (lf 156132597514260)) (node (lf 1564859) (lf 7084387488397454164012) (lf 1564859) (lf 1564859)) (node (lf 999920078253867162) (lf 1103500667773452336) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506491) (lf 972858890352525332) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 891806195445710890) (lf 4630618117)) (node (lf 1026915284114751620) (lf 5771690008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927851487757353094) (lf 1116994970223198266) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 108807751456828358694338600) (lf 7674593206973476683784) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 253969) (lf 85770966990876) (lf 7305703377987562766374) (lf 253969)) (node (lf 8707655931444491223180) (lf 136347495776280) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124496039062568972) (lf 1026937269984591948) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2039929) (lf 720658413146783756) (lf 2039929) (lf 2039929))) (node (node (lf 5704491029) (lf 1026915282369413164) (lf 1071965575314260038) (lf 5704491029)) (node (lf 12819259543) (lf 102260353220648) (lf 12819259543) (lf 12819259543)) (node (lf 52232775720983) (lf 1103466580496564236) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326231) (lf 693635713455046676) (lf 3326231) (lf 3326231))) (node (node (lf 103914386137229) (lf 126450682920971) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557105825) (lf 8043681230626878980140) (lf 106115557105825) (lf 106115557105825)) (node (lf 14967070879) (lf 1103500669249847366) (lf 14967070879) (lf 14967070879)) (node (lf 3342661) (lf 7453223278585886048278) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3219847) (lf 107762877792324) (lf 188423)) (node (lf 26940786647049) (lf 900822184887795736) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852101) (lf 8043735284817523802176) (lf 48933703852101) (lf 48933703852101)) (node (lf 13429720636300764741676) (lf 8781442887394336833544) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1695883) (lf 85770967367708) (lf 7674737338654227218470) (lf 1695883)) (node (lf 11879702695) (lf 9150422815860589019164) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 1026937269984608340) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 891800696545394700) (lf 2007229) (lf 2007229))) (node (node (lf 10671546515) (lf 102260353220619) (lf 909831585313407038) (lf 10671546515)) (node (lf 103916399648923) (lf 981894675969933352) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401625) (lf 972858891627593748) (lf 5973401625) (lf 5973401625)) (node (lf 3211559) (lf 6493992585651732906004) (lf 3211559) (lf 3211559))) (node (node (lf 10805829783) (lf 1117009263874179083) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1116987273641639980) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 7453115184498247565320) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 7674755344256643710998) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 7453232287984164061210) (lf 286731)) (node (lf 3422855203) (lf 125351439925259) (lf 3422855203) (lf 3422855203)) (node (lf 125907571876035) (lf 8043681238323460374586) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 7453178234893030866952) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 109960827576454) (lf 94560952975371) (lf 747687705076613156) (lf 109960827576454)) (node (lf 1417261) (lf 1035937872303685656) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 981894675969966152) (lf 119310502109321) (lf 119310502109321)) (node (lf 15973843120) (lf 7674755336560062316552) (lf 15973843120) (lf 15973843120))) (node (node (lf 11879456905) (lf 105562444922920) (lf 8191264189316566958122) (lf 11879456905)) (node (lf 11879702701) (lf 954848890023739420) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 136347495776342) (lf 5839151171) (lf 5839151171)) (node (lf 3350935) (lf 828759097855049740) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 954868679756480523) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893935505438) (lf 7114244136) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 50033349713947) (lf 1103500666968145956) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244337) (lf 101165002719252) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3457383) (lf 792723705108496420) (lf 1597579)) (node (lf 6778298403) (lf 954848888546885656) (lf 6778298403) (lf 6778298403)) (node (lf 56630151028807) (lf 9150539925943575281722) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 7305649318299359805448) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017453136398098442) (lf 119855827861528) (lf 1071957877390688292) (lf 81000834017453136398098442)) (node (lf 103915460059301) (lf 126450683002904) (lf 103915460059301) (lf 103915460059301)) (node (lf 981897982089117834) (lf 8412697192288196706376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 6272559594774731063308) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 837764092583575563) (lf 891817192172601406) (lf 12013723795)) (node (lf 3422855189) (lf 94563100622888) (lf 3422855189) (lf 3422855189)) (node (lf 119311307530389) (lf 1103478674856214536) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 8781559983183671934988) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 1026930675263766600) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564831) (lf 8043618180232095678508) (lf 1564831) (lf 1564831)) (node (lf 14832853205) (lf 134704134553680) (lf 14832853205) (lf 14832853205)) (node (lf 3277119) (lf 747685509140365334) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 96767761514544) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 7113867288) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035941177349128326) (lf 8043681241621995257920) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 8781397851398063046664) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385035) (lf 774704907143184412) (lf 855785095410728998) (lf 385035)) (node (lf 1433647) (lf 85767678656540) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 7114244172) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 7231799293808627335180) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525670533) (lf 1116987273641295883) (lf 972891881070067792) (lf 117108525670533)) (node (lf 101167016493206) (lf 1116994970222805032) (lf 101167016493206) (lf 101167016493206)) (node (lf 65427317907527) (lf 1103490769752735756) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162395) (lf 792721505279934484) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615939732) (lf 136347495530507) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305052832) (lf 9150485875051465343020) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 23623090264) (lf 134704133898320) (lf 23623090264) (lf 23623090264)) (node (lf 3260743) (lf 7453250300183650320406) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3441021) (lf 999907979665588294) (lf 1237127)) (node (lf 10920940892388331913224) (lf 981886979388424216) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 48933166948361) (lf 9150539929242110165056) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 936849886690279432) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 981870490002604060) (lf 909818391173873702) (lf 1433759)) (node (lf 12819226795) (lf 864776896133988380) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 8412697198885266473044) (lf 16040714439) (lf 16040714439)) (node (lf 134156258083004) (lf 87970326315020) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 48929945346057) (lf 1026922978682372154) (lf 891820485338775620) (lf 48929945346057)) (node (lf 102816351084699) (lf 1117002666804314152) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901717) (lf 1103492969447112726) (lf 8120901717) (lf 8120901717)) (node (lf 3326247) (lf 738671709728833556) (lf 3326247) (lf 3326247))) (node (node (lf 12819095707) (lf 125353386082390) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 9150566939844758159404) (lf 15235375299) (lf 15235375299)) (node (lf 59930430971941) (lf 6493920521460625080328) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244369) (lf 936831192845123606) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3375457) (lf 909828290133966874) (lf 548899)) (node (lf 11208532131) (lf 1117018061242564708) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 9150485882748046737466) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 101165808287752) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 221195) (lf 102263909990424) (lf 7453250307880231714852) (lf 221195)) (node (lf 59926403964941) (lf 5771984920) (lf 59926403964941) (lf 59926403964941)) (node (lf 972888033719779464) (lf 1117002666804346952) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1007735) (lf 8781559980984648679432) (lf 1007735) (lf 1007735))) (node (node (lf 14027202705) (lf 116557561364520) (lf 909828291610361904) (lf 14027202705)) (node (lf 11879686289) (lf 1116978477548617756) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1035947768177016922) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 909828289194442764) (lf 3211529) (lf 3211529))) (node (node (lf 6862900449933387776138) (lf 105562445103168) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 119853881704488) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765696388194831515674) (lf 1103490771497566246) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3424565) (lf 7674728321559367811092) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 90170691747876) (lf 7158066364012550996100)) (node (lf 6778363941) (lf 85769020735512) (lf 6778363941) (lf 6778363941)) (node (lf 56630687948871) (lf 8412697184591615311930) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 8781388844198808289288) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95118293082253) (lf 125353654517784) (lf 7674755351953225105444) (lf 95118293082253)) (node (lf 103915728511141) (lf 1035947767908483096) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710789) (lf 8486529204579442917448) (lf 59928551710789) (lf 59928551710789)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 94567060308012) (lf 909834889216999492) (lf 7748434236364146507923)) (node (lf 20669825044) (lf 1026915279751708712) (lf 20669825044) (lf 20669825044)) (node (lf 121510599237781) (lf 1103492968507588616) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178773) (lf 828744804740546580) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 1117002668079775816) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028272) (lf 7822284272944942678060) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 1103492972131467326) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 891800697216483350) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 12349341800) (lf 10000375941)) (node (lf 15503581351) (lf 954857684640038936) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 9150485886046581620800) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288167125515646877738) (lf 7453250292487068925960) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 81605370723245044590002182) (lf 864776894657298443) (lf 936849888703545382) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1116978477548240924) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 119853881704524) (lf 7449731147) (lf 7449731147)) (node (lf 136905573990584) (lf 6272586616372495335436) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954848892909928580) (lf 864793392365174842) (lf 130854232637544) (lf 954848892909928580)) (node (lf 16644571321) (lf 105558888153128) (lf 16644571321) (lf 16644571321)) (node (lf 103367511432038939215151174) (lf 134699570495500) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293467) (lf 891800697082265620) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 981901276328181844) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1026915279751970860) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 5460866824533992112136) (lf 1859683) (lf 1859683)) (node (lf 3424585) (lf 999900282413105174) (lf 3424585) (lf 3424585)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 999910178688843850) (lf 22541666230281)) (node (lf 58827831894059) (lf 1116994970222805016) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874249) (lf 105560230510656) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648378493627121710) (lf 7453340364479616499720) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1187857) (lf 1035913683047514123) (lf 7453277332776530870314) (lf 1187857)) (node (lf 16040583343) (lf 7822320292945868685340) (lf 16040583343) (lf 16040583343)) (node (lf 5436465229) (lf 1026937270387376212) (lf 5436465229) (lf 5436465229)) (node (lf 1818814) (lf 7453223273088327909388) (lf 1818814) (lf 1818814))) (node (node (lf 1269787) (lf 1035930178205564986) (lf 999906876395864132) (lf 1269787)) (node (lf 846779546229620890) (lf 125351037075496) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 5973286937) (lf 1103489671180615706) (lf 5973286937) (lf 5973286937)) (node (lf 3244331) (lf 7453232284685629177876) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 136348502523990) (lf 14966841503) (lf 14966841503)) (node (lf 46734143692867) (lf 9150620983040286703660) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134568226422340206628) (lf 7674512142180183867400) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3424597) (lf 765699907918315546) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7453376403172240179226) (lf 1204357)) (node (lf 11476983971) (lf 136347495776267) (lf 11476983971) (lf 11476983971)) (node (lf 1026930679425286276) (lf 1026922976333365306) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143526599) (lf 936836692550746120) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 109960223064088) (lf 7010555471708161441828) (lf 1269899)) (node (lf 59926403915789) (lf 136347495530520) (lf 59926403915789) (lf 59926403915789)) (node (lf 58829979623499) (lf 8486457146985404858440) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007715) (lf 972852293282758664) (lf 1007715) (lf 1007715))) (node (node (lf 1812111379) (lf 125353386082344) (lf 7453376415266868084784) (lf 1812111379)) (node (lf 483379) (lf 1026906484061798428) (lf 483379) (lf 483379)) (node (lf 46734814781461) (lf 9150621013826612281444) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326217) (lf 7453340366678639755276) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539877081226) (lf 1035933476740448320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 1117018059967332392) (lf 12953575599) (lf 12953575599)) (node (lf 122610245066955) (lf 1103492970789290026) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359035) (lf 8191264177221939052564) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3342701) (lf 909818394931970086) (lf 2483101701)) (node (lf 94569074278532) (lf 105557411561496) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768226848774) (lf 8486529196882861523002) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139051561) (lf 7010510420318724866056) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 774698310208405636) (lf 136347495104519) (lf 828755801064947750) (lf 774698310208405636)) (node (lf 130304007577741) (lf 125351439925272) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 9150620998433449492552) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007253) (lf 7969660049559096819724) (lf 2007253) (lf 2007253))) (node (node (lf 1946361877) (lf 954857688331354156) (lf 936857586492899398) (lf 1946361877)) (node (lf 12819308711) (lf 864793387331960872) (lf 12819308711) (lf 12819308711)) (node (lf 9003002018649834406036) (lf 972852294557827080) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211543) (lf 7010456383720266088468) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638229) (lf 119852807847947) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691389089) (lf 864785693569187884) (lf 106115691389089) (lf 106115691389089)) (node (lf 6376054815) (lf 1103500669115629636) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 87970997403670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 891820489096872004) (lf 13221666949)) (node (lf 57727112241189) (lf 1035922479140667416) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 1026926274868248640) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 7305703361494888349704) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433745) (lf 85771235721244) (lf 1071957877524906022) (lf 1433745)) (node (lf 4228243495) (lf 7379535384781250838556) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1117018059967332428) (lf 14027448523) (lf 14027448523)) (node (lf 1007725) (lf 765699906978791436) (lf 1007725) (lf 1007725))) (node (node (lf 10256524826167014998022) (lf 102263910137914) (lf 891817186803892286) (lf 10256524826167014998022)) (node (lf 11585104751532957909034) (lf 1116998268757737512) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526426882133) (lf 87970863341588) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490077) (lf 999887088139354132) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 1035944471588290644) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 8043735273822407524396) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 6272523563778688778248) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 7674728322658879438870) (lf 3244363) (lf 3244363)))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959367) (lf 999917875270238296) (lf 79791760605864921497911300)) (node (lf 90068884532267569981440010) (lf 981890277923356696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455614661) (lf 9150566950839874437184) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 7969876220142187741192) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 1116978477548142603) (lf 972878685991010346) (lf 3288473609)) (node (lf 26941055115281) (lf 9150485866255372320796) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396576851988690042896) (lf 1026940568519524438) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3187075) (lf 828753600296828940) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 1116994970222805003) (lf 972886378143219782) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 116554004594728) (lf 12685107357) (lf 12685107357)) (node (lf 136354006204616) (lf 16443179168) (lf 136354006204616) (lf 136354006204616)) (node (lf 3375405) (lf 7674611227969055965204) (lf 3375405) (lf 3375405))) (node (node (lf 88521290514576) (lf 1026940571136852058) (lf 88521290514576) (lf 88521290514576)) (node (lf 55530505183301) (lf 7822284280641524072506) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 828744803935240200) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359063) (lf 891800697484918810) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 6493992588950267789338) (lf 286725)) (node (lf 1335331) (lf 1117012563684425818) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 900822185156345914) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820014244) (lf 720660611901636616) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 900799099506311300) (lf 9060024344) (lf 828753601907441700) (lf 900799099506311300)) (node (lf 837765199746654346) (lf 954873077803057176) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 119310502125705) (lf 1116998268758081600) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040730801) (lf 8191246156226359771144) (lf 16040730801) (lf 16040730801))) (node (node (lf 11879456909) (lf 102263641554984) (lf 891806191687614506) (lf 11879456909)) (node (lf 11215908654132681310224) (lf 1116978477548535836) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5839167571) (lf 125351439925334) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 7674611223571009454092) (lf 3293443) (lf 3293443))) (node (node (lf 120407194837147) (lf 105558217064459) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 119852807929896) (lf 1564735) (lf 1564735)) (node (lf 136354006204616) (lf 16442982504) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522861) (lf 792714905257377812) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597575) (lf 3457381) (lf 972862188887408666) (lf 1597575)) (node (lf 8338730055520019054755) (lf 864776894657298456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 43435608825923) (lf 8043735281518988918842) (lf 43435608825923) (lf 43435608825923)) (node (lf 130857387704486) (lf 6272631650169745866760) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 80999653353768227677749252) (lf 116557561364504) (lf 8781442902787499622436) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1117009263874179096) (lf 97318390292645) (lf 97318390292645)) (node (lf 113263322349706) (lf 1035937872303800392) (lf 113263322349706) (lf 113263322349706)) (node (lf 679987) (lf 720657313635139596) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 9329000488) (lf 909823888732012592) (lf 12013707411)) (node (lf 1466515) (lf 837764092583575592) (lf 1466515) (lf 1466515)) (node (lf 1531270608053633044) (lf 134700912934920) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326221) (lf 7969903243938975268876) (lf 3326221) (lf 3326221))) (node (node (lf 156132597514252) (lf 109960223178824) (lf 156132597514252) (lf 156132597514252)) (node (lf 12819325103) (lf 7379535393577343860780) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 134703329247300) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522875) (lf 1071938082557460500) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 909820593955225642) (lf 2483200005)) (node (lf 125355869642884) (lf 119852807553048) (lf 125355869642884) (lf 125355869642884)) (node (lf 8486430125394151096454) (lf 900825483691229248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757367775272) (lf 7969741112153366380552) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 385041) (lf 85764591550475) (lf 7453277330577507614758) (lf 385041)) (node (lf 8707709976289488486540) (lf 774704900767809564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 116555346772044) (lf 1695823) (lf 1695823)) (node (lf 66528440295513) (lf 6051207673089068548108) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5704425477) (lf 1035922481624170540) (lf 936859785516154954) (lf 5704425477)) (node (lf 12819161239) (lf 1026922976333217832) (lf 12819161239) (lf 12819161239)) (node (lf 48934106488855) (lf 738667312957390860) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408153) (lf 738678309751390228) (lf 3408153) (lf 3408153))) (node (node (lf 121506572181645) (lf 7114162187) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 8412616112101741101100) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610177917086) (lf 972886379418288198) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162439) (lf 828753600967917590) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3375485) (lf 909835987118014534) (lf 319495)) (node (lf 57727649128485) (lf 102259682131992) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 8412670166292385923136) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941733) (lf 882806691161735176) (lf 1941733) (lf 1941733))) (node (node (lf 1302663) (lf 85767678558219) (lf 891803992664358950) (lf 1302663)) (node (lf 12819243183) (lf 7379562406379015110684) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1035944469373567060) (lf 14966972619) (lf 14966972619)) (node (lf 1941725) (lf 909815095054909452) (lf 1941725) (lf 1941725))) (node (node (lf 86871553228934) (lf 102263910219834) (lf 972881980096708670) (lf 86871553228934)) (node (lf 105015911276715) (lf 1026930672914726952) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882121) (lf 87970997559318) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227943) (lf 7453223277486374420500) (lf 3227943) (lf 3227943))) (node (node (lf 12819112095) (lf 1117009265149542484) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 8412697176895033917484) (lf 14161600707) (lf 14161600707)) (node (lf 1035953273856082082) (lf 7674476113383164837896) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490125) (lf 8191264178321450680342) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 7453250302382673575962) (lf 548875)) (node (lf 2886000675) (lf 1117018059967332359) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 8412616119798322495546) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 738678308946083848) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 109960827576452) (lf 102258473893895) (lf 6494019616045590200356) (lf 109960827576452)) (node (lf 26941055131685) (lf 109958276907032) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 1026930672914759752) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857723101360) (lf 7969903241739952013320) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14026940553) (lf 109960223064104) (lf 909820590197129258) (lf 14026940553)) (node (lf 12953460911) (lf 9150539909450900865052) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 8486529214475047567450) (lf 14698586323) (lf 14698586323)) (node (lf 3449251) (lf 7453277316283856453644) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776339) (lf 954868683447631936) (lf 102815008776339) (lf 102815008776339)) (node (lf 11732417495893935505438) (lf 136347495612456) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12765696389844703002698) (lf 134701181108260) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309873) (lf 7453340371076686266388) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3228009) (lf 101166076919844) (lf 1335443)) (node (lf 3020234789) (lf 85767678558232) (lf 3020234789) (lf 3020234789)) (node (lf 56630687899719) (lf 1026922976333447226) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 7453223270889304653832) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136196747268) (lf 119856096296984) (lf 7453340379872779288612) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 7114244120) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 8486484168583169130568) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 6493920523659648335884) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 837764098019508268) (lf 909831590682116158) (lf 14161207443)) (node (lf 20669939748) (lf 954857684640038952) (lf 20669939748) (lf 20669939748)) (node (lf 121510330785989) (lf 134702523547656) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260687) (lf 972854492306014220) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 1035937874518523976) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 837764095804915756) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 134704671424600) (lf 14832853149) (lf 14832853149)) (node (lf 3309887) (lf 792721505414152214) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3424627) (lf 108864000491590) (lf 10000343173)) (node (lf 10847144907794660253702) (lf 136347495235608) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 8412616123096857378880) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609034) (lf 6494019600652427411464) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 385031) (lf 837755301658050588) (lf 882806693175001126) (lf 385031)) (node (lf 3288719403) (lf 1026906483658653724) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 136347495612492) (lf 7449747535) (lf 7449747535)) (node (lf 206716307046488) (lf 7453160222693544607756) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 85771907383428) (lf 1116987274916986924) (lf 114361558171728) (lf 85771907383428)) (node (lf 104465954029718) (lf 900825483422728232) (lf 104465954029718) (lf 104465954029718)) (node (lf 52232641372183) (lf 891789700288266252) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195163) (lf 101165808386068) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939724) (lf 136348770959436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194036617376) (lf 954857684640301100) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 23623090256) (lf 1103503968992739416) (lf 23623090256) (lf 23623090256)) (node (lf 3293511) (lf 7453277321781414592534) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3473789) (lf 108862389420102) (lf 1368199)) (node (lf 1400875) (lf 1026922976333217816) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 981890277923536960) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076833871) (lf 972878683709308936) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695903) (lf 1026906486007955484) (lf 8781559997477323096102) (lf 1695903)) (node (lf 16040452267) (lf 864776897476165660) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 981901274113589332) (lf 16040845519) (lf 16040845519)) (node (lf 16040845503) (lf 6272631652368769122316) (lf 16040845503) (lf 16040845503))) (node (node (lf 48929945329673) (lf 1026922976333217803) (lf 7969930296323065118788) (lf 48929945329673)) (node (lf 855787295844221098) (lf 116553870311464) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 5973385241) (lf 134700241584150) (lf 5973385241) (lf 5973385241)) (node (lf 3375401) (lf 6494001592850987663380) (lf 3375401) (lf 3375401))) (node (node (lf 14966579355) (lf 126452897726550) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 8486529189186280128556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 828743704423596040) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 972859989864153110) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 972878684917268506) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 126452897759334) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 954865381221695546) (lf 125908377182341) (lf 125908377182341)) (node (lf 65428391780423) (lf 882793497022201864) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 352267) (lf 105562176487448) (lf 7969759141945038684196) (lf 352267)) (node (lf 26941055082509) (lf 125351037075480) (lf 26941055082509) (lf 26941055082509)) (node (lf 972891882211819656) (lf 954873077937373256) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 974947) (lf 7969930263337716285448) (lf 974947) (lf 974947))) (node (node (lf 7674638256168252833928) (lf 5771689991) (lf 101166881767472) (lf 7674638256168252833928)) (node (lf 12953460881) (lf 8412697168098940895260) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 9150621008329054142554) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 936849886958714892) (lf 3227913) (lf 3227913))) (node (node (lf 8043492070650799079562) (lf 981890280943468608) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 1117012562409111592) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610379350219) (lf 1103492970520854566) (lf 122610379350219) (lf 122610379350219)) (node (lf 3473717) (lf 7674737328758622568468) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3391851) (lf 792724804620124198) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1116978477548142616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 8486484160886587736122) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273269289) (lf 6272640657369000624136) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95118293049477) (lf 126453166161944) (lf 909817291662245924) (lf 95118293049477)) (node (lf 97318390243469) (lf 119853881704472) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1026930673317609544) (lf 42336231399437) (lf 42336231399437)) (node (lf 134155586912434) (lf 7305577262904345001996) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1220629) (lf 94563100622859) (lf 972885284000301124) (lf 1220629)) (node (lf 12819308723) (lf 1035922479140667432) (lf 12819308723) (lf 12819308723)) (node (lf 119311307415701) (lf 909801899774525448) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195157) (lf 7453160227091591118868) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186381) (lf 116553870311435) (lf 103914386186381) (lf 103914386186381)) (node (lf 21475369008) (lf 864785692227010604) (lf 21475369008) (lf 21475369008)) (node (lf 6376087639) (lf 1103500668712976446) (lf 6376087639) (lf 6376087639)) (node (lf 3440961) (lf 909815095725998102) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 891817190561988670) (lf 11074117765)) (node (lf 1035923583015338118) (lf 94563771711512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 954868679756578880) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 765686710423339016) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 900805692213133323) (lf 972878685722574886) (lf 1187979)) (node (lf 3154468903) (lf 7822194192156302082076) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1117012562409111628) (lf 6375989319) (lf 6375989319)) (node (lf 1007723) (lf 7453178237092054122508) (lf 1007723) (lf 1007723))) (node (node (lf 116558702747780) (lf 900822189115768890) (lf 7453367415764194721854) (lf 116558702747780)) (node (lf 1531963) (lf 981890277923356712) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1103512759985618956) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 909815095591780372) (lf 3375389) (lf 3375389))) (node (node (lf 2080595991) (lf 1026937272333533268) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1035922479140929580) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 720652915320127496) (lf 6913040483) (lf 6913040483)) (node (lf 3490121) (lf 101165136936982) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40134926082057) (lf 102263641554955) (lf 111061412675658) (lf 40134926082057)) (node (lf 90067113590792198824411146) (lf 900825483422728216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745161) (lf 1116998268757917760) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648378493358686254) (lf 7305793433487435923464) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1140957193) (lf 1035913685531148316) (lf 7969786166841337839658) (lf 1140957193)) (node (lf 1450033) (lf 8412616103305648078876) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 9150611997831264501844) (lf 5436465225) (lf 5436465225)) (node (lf 15973728446) (lf 7674584201973245181964) (lf 15973728446) (lf 15973728446))) (node (node (lf 32437673631771) (lf 102261695397899) (lf 7969930297422576746566) (lf 32437673631771)) (node (lf 855786745484361882) (lf 126450682921000) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901657) (lf 1103492969715548186) (lf 8120901657) (lf 8120901657)) (node (lf 3260715) (lf 747678908983590932) (lf 3260715) (lf 3260715))) (node (node (lf 106113677910173) (lf 136347495612427) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412128323) (lf 1116987273641803820) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134568224772871192612) (lf 666607518621007880) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3473749) (lf 101165808435226) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 7674755346455666966554) (lf 1335429)) (node (lf 12013854883) (lf 136348770959466) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 1035930175722324026) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 972865489569775624) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1400971) (lf 109960491499544) (lf 7305703376888051138596) (lf 1400971)) (node (lf 11068262641749675245580) (lf 116554004594712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99739700883462732043010058) (lf 954873079279550536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007699) (lf 999873891047030792) (lf 1007699) (lf 1007699))) (node (node (lf 1812127763) (lf 125351036780555) (lf 7674737344151785357360) (lf 1812127763)) (node (lf 417827) (lf 9150611967044938924060) (lf 417827) (lf 417827)) (node (lf 48933972254741) (lf 1117018059967381604) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 7674701295563557027852) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 105560230330379) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 126450951569448) (lf 12953575583) (lf 12953575583)) (node (lf 122610245066907) (lf 909820591472197674) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391803) (lf 909808495569223700) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 936839992696242214) (lf 4630585349)) (node (lf 125355869642914) (lf 109955994943512) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821735768159698950) (lf 1026922976736215098) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 7231871349203642138632) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 774704907479523466) (lf 136348502523928) (lf 7453250308979743342630) (lf 774704907479523466)) (node (lf 130303739076749) (lf 1117018059967332376) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1117002666804592712) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 981879286095626284) (lf 972886383511928902) (lf 46731190542357)) (node (lf 12819308695) (lf 900822184887795752) (lf 12819308695) (lf 12819308695)) (node (lf 9003002017000365523092) (lf 134699302060040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227927) (lf 7305604288900155785236) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682645) (lf 119856096297036) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691323553) (lf 900814488574951468) (lf 106115691323553) (lf 106115691323553)) (node (lf 52232909938767) (lf 1103503967650562116) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178821) (lf 1071944682311630870) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 909834887606386756) (lf 13221798021)) (node (lf 26940786663433) (lf 94565113888792) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745223) (lf 105560230428736) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693645) (lf 7453277314084833198088) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695889) (lf 954848891969896476) (lf 7453340380972290916390) (lf 1695889)) (node (lf 7449468967) (lf 837755297698627612) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 126450951569484) (lf 14027448519) (lf 14027448519)) (node (lf 25502367852) (lf 101165808320524) (lf 25502367852) (lf 25502367852))) (node (node (lf 84023517438318590189256710) (lf 954865384644313146) (lf 7674755366246876266558) (lf 84023517438318590189256710)) (node (lf 11585104751532957909018) (lf 109956263641128) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48934106603545) (lf 1103472078591655956) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522845) (lf 87970863185940) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 116555346771979) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 8412670155297269645356) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 6493884492663606050824) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 7453376400973216923670) (lf 3260747) (lf 3260747)))) (node (node (node (lf 79791760605869319544422404) (lf 136348502523915) (lf 118757994070104) (lf 79791760605869319544422404)) (node (lf 102816082665643) (lf 1026926274868150296) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125765) (lf 1026926275271098432) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958095) (lf 882780300735184904) (lf 1958095) (lf 1958095))) (node (node (lf 5435957257) (lf 1116978478823964700) (lf 101166479114282) (lf 5435957257)) (node (lf 35737416572945) (lf 85767678951452) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448521) (lf 1035947767908483158) (lf 14027448521) (lf 14027448521)) (node (lf 3195139) (lf 7453232280287582666764) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 1116994971498381370) (lf 999907975907491910) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 1026937269984591912) (lf 12953559213) (lf 12953559213)) (node (lf 14564360392) (lf 12349341819) (lf 14564360392) (lf 14564360392)) (node (lf 3391789) (lf 7969759133148945661972) (lf 3391789) (lf 3391789))) (node (node (lf 105563922088092) (lf 1035947767908483083) (lf 105563922088092) (lf 105563922088092)) (node (lf 55531042054213) (lf 864793388808405050) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260036) (lf 7305586267904576503816) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424599) (lf 909815095994433562) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p37422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa3418c5323823e075c04b835902f64bec9478750a4e7005c06a92730dfd4c864098778a63f01b40b381f1069149de04f9276a63b048c98dc06d03e6059a989c1d9012a4c4a98ac06d02464c523e1c8530f854c6610b82c6a62f01b498ac1e502cd1f463d887d0a6270e340bd87af2623204c3aa530fa4864b42943d28701a94c3602b82af2617085c11e472b8e56035293ac35901aa49d40bd5309878e0d52983c2e90d154c1697083b6a607041c18c52ff80c603dc97f53018d8a0d5297fc0a700f64bf638b8722a5f7047c0ae427786b209da97cc35506954bde28585b70b214bd604b8276a5e70bec1db479f90d61e7a978c8430eed4bbe03592ed809e493a975c31d248947f6035804f23f94ba63f787b10e4d111603884df07ba1112973c77910261c92972c107056e0c62971c09b020e0adc95752e190b21eda586d2e1027a050c58652e1954a051451a52df90261c1a96ec6cb25b71b7c42b886b10d11c4638887f8a5b348342e6480790d6201a96bd28f0ee9216642d8858a5ab1cc406a47f390d61fca969c31d06614b4618e832ea4ab041492a47378e6e219438a52cf823e4b02966c4e301e51d8e0818762a597043c34952c9877a042c0fd52bf863a4afa963c0d524e61dca3b8c8630ee14b16107861904a14b0e42987668e2f214c38b52b380ce097c95952c180ca03549468162a57f0cbc918835e8f3b21d43ce52bd8226080a95dc0a109514ae619792430d954a5e04d80bc8e434a5c39052b78ee64a5e94b8302a56b013c04352b3807601e2958c8650e41496692c8302a3471aa436f91a310954abe02b80b88e07035439687030ece093a94fc09700ce083c94f82790eca4ab64328772a557019c94f52a981aa02a4943c72910c61c7a56dc29706051d8e04d804d01711c3656d823516351c263e880d50e1a1cca37ec7630ed61bf438487130f9e4a1a953c72d01a91f2e06a87290e5a1bf438187130f964a1e943807ca54b035421c872d2547214c3e552a18ed6204c3e7529f841e092a94ec3d90a9e10fa94dc079000a057294cc0a706021c8494bc8650f1502160278084a52b0284949c4dd01e54a4694580d4a51f214c39f528d8e7e214c396528b8e5e47740ae5289860a1e3e384878ea50f002421c528580ae08f292ac09b0376495239dc8630e754a0e03c925781aa495c389528190861d4a93fc06724cb499406a527d813602ea934d2690ec549ee0eb815ca4f3218c3b1474f90ca1d3a93bc21705151f1e43187c6a4eb1d3c939c8650e5549969328730833302740cc527181b60c62937c10301091d063a088430ed149b60ae807924d71cec934c8630e25499e4328736848f027c12351cf8142473a932c24924c71c243b55261809a021241bc86b106d497e3b580d50e121cc2123c2ed050d08fe11f801f048d4976246808a833b02740ce525b841e09220cec12b0339496606a878924af218c394525580aa02e2045c06b0115494e03883dd089149460108033047946b602991ac90cf219c36f524f82160212926c09d0339492e33c86f2a46348c43ce5249843e088435b46d18d7215ec36847118e22217a923c17903494916198924390ae1e4e43587928e1f216438787b707611fa637e87e909f949060898200a47f1ae41a986d2a47b1b0c2178554a4671c4440d85cc8b9f1b7c2e7923310d148ee40d87110f720eca91cd1d3006948de10b8057048148d63f9923390d6205a3cac79507661c3c3db523190ea1e428eac3310dbe47543ca484f909e1aa2917c75b0feb216c3fa4805900a21d43ab522d90ea2012915c111063148a635c86d0a44f1aa4404885b109d1ff643a87fca44b0dc41b983290509488e90d86b6a4431d6c90fc85b0f29487618b830f01e5486e01780310bcd486611282ef0509485e1c086eca42b0bb4141521385d60a12908c6c9241f172c906c85910b62062905c55b2413141c2905207803a00c420d520586e20dd404f821705da0a12156c217055a0a0a901c4eb238148061cc8370a3ff01ac8fec10d010947ee093814ea3f3028427283e5095947de091814ea3eb47d474b845b1d0947d68f18e9b08be3a0a8f9c30323e31d8c4318788a3df0dec1ba51ed81b6037c2e351eb89d647a60f985c68f53218c3d451e786fe1bb28f2c0df01de07f28f1c47108b23a228f0c0710889021e035810b010d000600480050002132c22c8547086e057c8efc7cd23bb210c3a051db813e0dd44b151d981ca03ac01a51d78dbe20948eac85b10d9474e10c821b0d6d474603884e50889473e27384aca39b01ac089848f010d472e08591c983ca07ea8e3c4ef01e547160948518a38713848e0c1e90b8d46fe08591bd83ca07f28ddc10b237301ac04251b782160816035848d010d07fe10280db03fd1b5635c86d4a36b03b410051b380d6043404451b183d207f2252c0a107be12928d7c4df00e211f41ee8446a35b01ac087848b010d129626e84a4a357137c2428444a3531b7c1d8886910d61ed28d3c6d9093a196c8d2c58f0dbe20148d1c87510cd468617782868ca71b6432d849d0ca5467e36585f5233b215c411c86b1045466e15091998dbe1e0c424886ea32f07b41a551958db212742ca51938d8215a436651918266065a8c7c5110a2600d28c6c6cd23171a6c19751898db216dc285858ea30f158427c842f08f1) (ReplayFast.packedGroup 6 0x1b642c7417b812a05ea124c067049102ae04980aa815f024c0574279812e09e20bec09502f9060604a8180887701a421d443980d210e2053c093014d128604c84a0886f01a421b443f80d210fa21ec069087905fe04a817e849b019c126425180ce0942125c0670495093e033824e82c701940b1415f80ca057a0b0c06502c10576032815c893f026424f40a9812602a2056c093015909f604b827c86bb1b6c1ae45958db216522c8c6d90b210d8636d836086bf1b6c1af427b812e09ea042c06d010920fe42d884e8fff216c3ff47d590b61f523a4c85b0e91209642d8824907721ac42847e390d61f8a3bfc86b0efd1d6643587588e03214c380482f90a620ba3b0c8530ec11ce64298738903b218c99c46fb90c61bea3ecc863107d1ef643187d88f771ef43dd47a78f7a1e9a3cdc7bd0f351e1e3de87868ebf1ef43af474b8f7a1d2a40dc81d1035203640e880c8ff320743fc47e7903a1f9a3ebc81d0fad1d7640e875c906b212441d482d909220b23f2c8490fc9209e42488268e1721d438547b190ea20d2332c7b10cc921163d8884690671ec441948038f62200a3f7c7b10fdd1f163d887c49027204c4224831902620c237fc8650dfd1f0643287c08dbf21cc36f486990e21b7a428c8690dbd212e43786de907b21b436f46a990a21aa2385c84b0d51199641e8664802f1c2c00b47078e0e005a382c705002d1c0638080168dff1bfc00b46fb8df6005a9d8c35903b20b641c6535f80ce4d7a93dc11f00ca49ea99fc059267d4bde36c92f6a593079c9645219813e4862909c09f2425485604f9214a3f7016c8fd42ad813e0ab28d5c0712355030604d80c08c031aec30044a78142129a255c0a10955095e03782568517027c1454283813e0a0a142c09f05090a1e04f82868513027c144453d8d7a14f2223c071088d0236035808c8173026c05c40bf813602fa0b3c06d02cd17fe35d85fe8c0f1aec30346038d76180a302c6bb0c09150635e85408a771af429d453f8d7a14fa044c06b01111b4e35c86d2a32302748c84197813a065a0cac09d0329066e04e819a889301c4224444b80e2112a8e8c3e523a14ebe02891b2a36f014c8db524f80da493a9d6c28d04794eae6f981a11bc94ea63cb878390921e0a959c0fd25654d8e1bf82c28397041404d9363262107260e586eb03914e9e26684d72212121488253a58232048c98893a39dce06847ab4779812e0d6413e877910261c949888005014d1dce13c87730ef22194409878b0e4a0c0405383af26c94e86148828f1de94c4604b81d906b24c440bd525ba6fe3c7492d9399a6fa42ba92dc2d1012a083c14882790ee621943c580f904b20c0a927c04d249d47ce07c80670412096414b91f304911d9e107809700ce0b4c9cc8ed7052209e43ba88530ece496c12c91bb00a240229ccc1dd041e025c169835904fa4cee3b988650f560e42976c2d300d642fc8068fc91dfe025c0ec8359023e0a4413d877910261d540bd81a1207a4bb47ba52fb83b2019c97d40bb8136041405d40bd81360a3405e52af812a4e62421c097013609f413d820b051a4abc844473f823e076407e806306b2025c169873f030205ec0cf875321d640f408291b08ea716fc0b187430f5e0e422dfc5bf26751cfe03180970ea21d4c42988430e7e1ddc97d827b02d20a3481e92551ee94e7e04a819f037605ec08e8f36a73b01540a7443187a610c430484c7223a1136038844ca73706fc29a8156a7330604988c27d25e34bc43a947af90261eba3b5d3110ed54e5e37583c8a72b445412f8e6a8fc31ec43f0474d90c61d329c9c09301f20a5c02180a6a5bf005c96f876aa72300c4210538f813a07bc9b9538d83ca03ca9c5c03308414e2610a8242a70f08541205261821a4982952c45b25494b1e963827ca343027c8d0538580d60144044458d8b1a468a9c1c10504054e06270868e8e5f07cc1a840d58e5e03529bfc04d237549be026806b24dd4df602891baa6f701448ff5379809a47fa991c06726454dde08a84df01e54dd628391a2a6e704549b8c4e101e54dbe94380aa811f014c047536d81e600a40b3528b80c60354031928aa6d70a341815369875e080a3f4c7c70e251ca606a87e90e514d9e03180990e124d129b2c19f03f547c603191f0895302842545363833e02ea251c3d909454d861e38202a6bf0b5c92d535d822a4d6a3edc8650fb54d6e04f82e301e54d6608380f2a6af018c06a872910c61c4c03e800726694d5618a80f2a6a704440fe5351878e07ea946c0d5251a057a256c0a109594d3e03782e501e54b3e0ec8095259d12a626e84a8a69b17a4120534b807202aa398c0d50e624d2640988450ced4d1e38b87748f9703f426887caa3e3097c8f853458992018c1ec845d087147c68f8925aa68703f426b86130f951cb606a872d0e2e01f2942c2b725091cce39980d4a68314dc2c344a38c9a128a99fc0db01c202ea99ec7170fd91f2e135846300c61f2a3d6c8430f5a0e3299dc0d50e5e210c3d68390a6731ca406a533786b20e4299ad25f049547c68f88306909b21ac42686a8a6670f7429b841aa663016c0a7532f80c6096c01e8078a65b0c4c1e6532b8e2e1e32994c0ef01b6140a94dc063007e11bc03d526d80c64a6c409876b04920044003926ca537018c38d874325354c9e42187aca64b)) (q (ReplayFast.packedGroup 6 0xb3c9be93a1279d4f0e10782cf278637949f2c291279d4f869f093daa7c74b3c3ba53e1839649bc73593df820a4f5a9eec3d508714f6e9378e1aa7b319d474a53d783ce0ef410153d589be11329e9c1bb24f94f46026927ca79f09e43ba93cda5860922162cee727460b147ab53ab9bca4eac1628df2a7874df49e153cb9e2a4f2614893baa78f01040d080a6a78b0bd427680f2a787083c9d093ba858b010405342c1858a1ba4160473f841e0b3c147873ea783475c2fb53bfa6be1d0493d53bd841e4eee167873e817702ec81e53b9a45a163a9dbc057021249f29dac73b24f54ece91685b90b1d4eb60849296a6cf11d48765347841600f413c934700f14b9e021820b0e43029c973827881770b3c0e580bb1dfe0a4407c872126ce390c13590eca6ef0cfc7e4816924f54d9e9778f7503420104053871f0ee209e4105937d21111c8639090d29b3f044c0fe47219dfe367c84480f905220b3c1de937d1c8600e43904d9f81f20a441678d9ea6871b7c3dd83b281774d0c9b390891b2e015c08282bf01754dbe0e081c30dd94d9e132937f1c854d0e0e5934321a54d2e1f183e10d6d4d0e19f92a11f923dd49bf8e4301fa05a401d92b780f249ac93d5299a5320afe0e081c30dda015c15f529980ae02ea15fc2bf252d4466167828f1b3f082c39fd2b704f10bfe3b0877483971cfc0e582ff202243d4787904b2232083c1808f8305b20d6413e87752586092497784271cbd2b6e02d91fb23ee0d423b4c04f23710c060d0929e85ff0bfc18090468ecf21a440d85ca8c230b4412c80f900860a5c94c43018e7e083c16881cb06021dd4961824904c20bfc83b430184f218441488ed685ff1cfc17f830104b2097c84a937d1ca90c0639f82ff201e072c782876722020c0472a803901f2076404a82d100ce367c3b2926325621c6c96a807d098e113c56d90950ed202a427991092673044c2814adb81f249e43c482d115b54bfe3f388689b3f07641688249049e004410490950ed2367a8f9c12302cd367e01c80f9012a367c168806723e61cac958874f25fd47ce01c80f91b3e47cc38987150e9a4ac497fc17b014e0a6c976c83d24b7487c96851f3a5fe01f23b4c19f03424c447bd430186024df484a430181f20b440218209052e09243b2927925621e240538301033e0ebc8e54767a2020d3c7e687671caa097c07c82d103b2025408f87671caa49b40b48f7b007210ac104909500b605b48858207275a00e407c8769075e1c860ff819f0e42029a3b4c03901f20c0494c878d033e1c5c99c81fe8857019c124876924c6477438d92d502c6131c03e8707089e10ac1e992ec8ecf0b449be91f321290bfe39f82d10396083c3b382ff1dae0a4413c87752586092412c825f20124df470642ff841e0b4430887750eee4b0c993824904b2097c17f93991ce90bfe12f8259041e4ec41d782fb05fe496c6f28e2f0ef2067c9d5931182464cc292dd1cb2376067c02887791de91d9e39f820f05a2072c92d901b1dae3ea4148876704f238343ba825f259f4b0c9af525b841e0b4430887750eee4b0c993824904be4b3c92d8e74a59f0b441ac81d90721184613e827906b20a4478e41cb8e7e49bc0e59119202243d472f82d906b2083c13e877525860924213c263224d072e937873f0396403c72a904705a2097c07e92cf03ca041488081d9012a019c9508f7b023a00ec213820704260844104909500ae02ec0cf861102de43ec8859311049e498c38d8203267301f41a99335889e1612988c057020a03f498880bd24b14c460f280fd25fe01f438d878f04060ebc9d68300a5ff131c304844f085a112c88246118076047412f910103b20b4495987130e2a1d3493c926702f605f412781490a1218443c892d08c23367c3858611221d109e9508f7b007603f412f82d100ce09243b292630e364b54263807d0dfe113c1e9842725db478488252cfa20207647e6926d02d23dec950c055037602ea0e5c73f24de072c82c92a104be386a962c27d257f4ab43d552a1841e0b449af8765255a09f41ac8ffe8397083c1688105039639d412f935f0eca4ab413c828d051e4a8485741cb841e0b4495f825904be38bc7068057017606ec0e5811d1be54afe082820f05a24d7c3b292ad04fa09e41ac828d051e4024950c057252d4a7e08e88708f5b4a8421c473fa01a437c85f90c706b20b6439f8eff052203e413d877726424c9c39293b1075e40f43d68e430072029c94ec19f03fd1eb677f80f9217e0a4480692ed26fa472c844819f04161de239fd0df217e431c9378e43207a403439f8fc903ca07641ac87ad253a06ec7ba529da01a0d640ec873f1f92079494e87ad820a0b640fd8843075e1eb43bb529da01a0474082873f1f92079416c8359033e4da4989475383c21d4a2dfc1e10b7d1de616c8778a533024c94c51f181264dba8f1c06726691c0e03387028f9702643e551db85a24d0a43ac4d126cd21ce16891f08dfb01a437e487185b24c4213bc09704ed128e04c84a290df0b74967486d80d24b12435c4d32539219604992fe90c702748ed485b80e24dda429c0932695214616b929e909f1b6c95f484980b608f2423c47323c501f6031807c80f3018c03c407f80c601fa03dc06300f5020603180808cab1b5c32a46518dae1942327c6d70c9d164e36c85928b1f) (q (ReplayFast.packedGroup 6 0x509e9d18359010a09f476794258eea508e94792faa843067c3b18e1aa83f02ec8da830b078e3c543b18e6aa83b025c78e8f2d06b2076426792c6802340f405d8011283704449b3c3bf25cf079c10150ed8d121bb2421c2db254d0046008903c8f5303c42814011a5ce390c85f90df05b2210c77f80f7002200e480694150e2601ec38f80a7051a4d9c874844f03b2018c04a80bb022209ec07884c70632035499390ee84f704442814011a01a437c0ec90bf06b20b649738e4310863bfc07b803900c6025405d819f207a04443d4807b089e00448768319051a09ec95693210e561c94263885309e6140c87450ed817640f41e390d28023044486f806301da00443d5d0ef03f5004686f81d906b20b6404a87ab264e1d3c95680d504fa43b4008858903011ea681e811121be07641ac82d901ee018c04a87130e9a1dc43d4881d04fa09ec008828d03021624876831921df0ebc9d850ed898e0ba487784db238243aa421d2e71c8602ec083884321da438c84450ed84d243b2421c84320795066a0a871300f200140038870a82b0d6416c874d0ee2505c008827ca6ef015493e48439086434a942c10721c7015c88a4843a82a026c9738e43217e403405d884303763dd408e803b26ee1c4c03c807f01fe43a4942887121be0b9c0f3885b21c6118c8765285840e082c9429088a6ef403408e90bf0e761d34a0b937721bd505e1ac81d902f550560cf88438176041c80690bf25ce210c86f9401877e4ff60f381fa9087390c9719089007a041c16c835910861dd438b807f21a6041c1e390ed08de438499f81faa5cf403405d9123207a434c9778f751dfe043485f83c726fa4224105830121be0b9c8e3d2c9224f0c64892c3830cd20b22891d37901750e5e1cb80f2a2370b9c0fa9372a22b0adc94b4f8383ea3e0a17fc20b04f20bfc11b42bf87aa10da05dc0bb057e445287ac05f0835431e0b3803123c10afe05d82bf21f5412e1a286b6a02313ac2264fcf85a2183c3394f8385ea471a6d1c4eb08950afe05d82bf2029109e0f891f283970f7405ec4eb23c102ee0e580bd0176431c213904a88630a4c9734427a1ea083c80882d71e1e368c1de94151cbe03dc01c91231f060cfc7e781d7084e10c40b6912503fe067c0de81bf0e420a3414990a100b64ff488d912705ae11bca005123a82e05a48915417884e505a390c03901ee1c82a0bc03901ee5012a0ac3bd03ce4f360858202a56f0c741ae511d897602a205dc0bb05a202f40e5911d201e3b5c7ff820f052203e495b8e0d04be4eea95bd37d259240240cf92e6a23b02ec1688067017a072c15f8f05208e03e488e8e5504be4adc9e69333877a079c04a81d702d205b47bd910b257a3c1401c9109282a2074389807d089e11a422e9103220a01749995415899e133488886ef22194ade88e8e5504be03e495b93cd867e3f3295bc039256d447607c82d126fa4b2484a819f04120a5c12c8043014e4f3439140bba01a02ec85f40bd839649bc05e90c71cbe447482554138066090aa08c4df23c1503e3c9940d8f6a0ec2218c095023e0b5c107806700f21c4c93c881d0df610c49555123867e3f3a88ed0f5067e4a847e78f8302d200ec213911c8e0b057c8ee8704a23b448c89382d7223a502e9d5807ea23b04142278463223a502626f8502a247448c21380ff280b0b5c9d58078817b49bc0e580bd217e3954a028f7b2542411aa03c1c50dd9501601d900f01fa097c19f8fcd02d24ada0e3c109038e49f2a01c3dd23c150069d5807ca7fb14dc0a9802f048a17f437653e7806610729edc81d0e661c4c3e893daa7574ef438940bda75649bc05e825f057e38329edc07d2797002421b53c98d721bb29e1c6e90d2502f69d5820f059e49bc0e58387017a38347ff92a11e820cfc7d4816927ce4acc3898771109e09f2322c24b0eca1db43e087d11066101c21d855d0c894eae05d900ca743153c0b153958a3e052239fc4830b8e47841f385a8857f02ec0e580bd04c20afc83b826104be0964107873f25de3a4a94cc3dd08991cfe167873f1e2a3e2414880f903420104390473f859e4a6413c93210e4a1cfc07c8f2a8e7f4eac8dd937d259200dc39f8ef4a5330a449d0937d1bc90afe12f93db057e4dfc9ca4f29837607ea15fc25f04b20afa3b9c02504790afe1de810503ce49bc0fd8d35057e38ba05ec0bb041e4f0c07e80bd0ee64f247734773817a4f0c05d81cb0ee6044c07e820f279603f410782cf067e4f2403380971e4a3b3c0eb935f24c64b5426684cf25323ca29fcc33f1d9d4f5e03c80391e294ef610793e08ee702f49e180bb0396079c107877327ae3c5294cc6ef1e591dce07e82cf012e0a4401c87728e7f067c05340bda78603f405d8067059e025c0e5873f20a20cfc05e8fb70212075c838935f24c64a6496a40bd8e7e072c05d93c327f24ff47ab805501fa02f49de53ff86b6468a9fec1691f6e4fee19f9050a7f31cfc05d81cb27ef414419f93bf1f6d4fd6304844ca5e305ec978827ca7e7015c93e53dfa0e24a6626784cd20f21bbc83a473fa78602ec0e593df020a03f46d5873f253242a29f8d1d304894fbe38b807ca7db13b49f5c3dd088d4f9e07e82cf051e4d1a9f2c71327c349e412453c38176083c16793e127864f9477353c3a78603e49f38de4a7d31f4421c53e7841e) (ReplayFast.packedGroup 6 0x83c73a8e0125930d6497d92d704f947ae9f1827c8ec73c543b1828d04f21dd489794231fa1445633f86f0816f14242c74085810a004405b8a4d21c7098c88750b3833e411c08893469fd306847bd92ef208d10b62438088816f02ec0428e550022293405b833b84ba443a05bd37b2129021600880bb010a02dc19d92c906760b9c216825b201240541dd92e4885b0cec80a82e707764b9488a900886770b9c16b820f067607540eb90b304b610b47f490511e2a04441df8319051a4d943904fe98676075c859833f1fd110b621693eaa16747ac87190b2a3d7438c9f5911585ae4eac99750e38676075c16b93bd0e264cbc03c803927f210b61dd82e725ca0cfc7e2433b85ae083c19d842d04c6452c871811120ed438e1dd82e706320a347958721033e41dc1dd93fc885b0cec21690b385ae4ef438993d6885b0b5c19f93bd0e2601e49df80391d9d0cee173833b085a096c9e383bb20a110b616b842d0e26083c3b88279051a42cc87191eb1f11438e08380aca16710b438982d7041e1dc413c828d020e0b9c1dd8318885b041c173932f085a4f1c1dd90e3215110b6997810700f2020401b842d222a42a2216c44f020e0b9c16b820f012e019c1dd92e506320a3413c8851255a182439584c7085a112c859433b85ce0b5c1df833b0e264ef412d93c686770efc173932f278e0cea9f5d28521514f1e13193b3a5ca42da19dc1e7020e026c17391cb098e221c07940b7810a02dc05d801106764b229ccc02f029d4b26964826320454b269648ed68677041c19d8a4ca6230f04376433b84b6438c80440b7810a004405d80b7020e044408a833b1e3a4b2413191649e4300e423484bb00f613de97e80a8867750a416b820f012e019c1ac827d0eea1ddc9568f210e2e4a3c940872b04b64bec9889417000a01ec9cc833b09ee451a9ccc4f71fc94c469d193111f6d02de05d80b703aa0764a149361225d02de0428011016e098c9cc916486770cec1bb8a72a623067c9889032a73300449a8c2d7041e448e1ac91229fd3098c7f45159a2b23c529a3c1e526a14cee77a83011ecd42c676783011e6d02de0428011017642c40ec933b03b250a416b80b724aa47ac7c750b18022021416b820f21623c8413e835926773c74964c03928093c8616b809700ce1dd4956871725861cac03c80812556131c01f8039089e10b43048f2127d63c8a858c0bb0022021485882d7016e47ac0568f8ea3d700eca0250b185ae083c04b806706b2506413e819f0eea4ab4971871725861cac997807901024aac263803f089e10b430490b127d642ca8acc3011f114096304844d22b102de14682b7268e42ba056c055252d021600880bb010a02b4706810d05ce02da0bfc4db099a4094343901e816f3ffc1df9015259246ec8e380b7063102b60bf80ad0f571eac700833f1cd51eae69b8e1a8ef31de439542bb85760c62056c7ab23d64fec8f58067041e0b5c93f905101460b9c04b83bb0ed20c649d1828d04f24ab4990872b0e4a029c0568041008a13d47c991ad1f3547ae05191c7077e0b9c16b820f25de0c64146827926421c949e38f88a38f0efc173937d238d1eae3d5937923d51eae16b820f24de3b3c78a82e707761eaa93fc1d71f6d47ae19f8f14a3970b5c107809724fd47269bf8ece9a6f0efc17382d7041e1eae93d873d0ef30c6495682bb851a09e2042c0bb010a05fe08681111c35021600880bb010a38349bc8ed702fe0b5c107829304f21dd4961935f04ba408a0bfd37b201104861e39014810b004416b820f012e019c05d82bb0f5650a48e480851a6e39d41ac88710ef209f409082950eee4ab4940872b10ce4ecc0bf408585ae10c4042937b215d021616b8431041e0c0499191cb010a4dec7b351cba6f63f128e4c0a305ae083c9d18e1b20b20d6413e8775251e4bec0428fb68f570b5c10785b90f5639d41ac81d922474cec13e4e9585d20c623d5c2d708624e64107830126f64bbc7b345b985ae083c0cf81a10b7239d41ac827d0eea1ddc947932725f643bc8e48e008b7316e49778f8e8b730b5c107835904fa1dd43bb928f264e4bec2dc90ef239516e69778f368577004416b820f012e019c05d82bb0f5650a48918e751bca0d64991809b04fa38043bb92ad00da4a04395817f098e16242dc8e9103e647ac0798e8105d2136474a51238022083c89194208f570aec00882d7041e509c73a8de506b221c4991827d023a38043bb8df303ca4c9c0dd87aaa84f0aec008820f26fe508678e88712646047476780851d71507e897820f10e204747c442bb8176004416b820f012e019c15d941f2852508473a8de506b2026c13e8775255a4a3c39592fb098e380403680f303e63a4426684db1d1a1a1c74a542185ae083ca1094271e3950860cf93d0a83f0aec0cf801105ae083c04b8067283e39d46f2835903b2026c13e8775255a4a3c39592fb098e38049c6c06d2719507e00882d7041e025c03380bb00d64dfc78e835903b209f43ba92ad251e1cac97d84c71d9e07948e580f3112a0f141b94f2583b2075c7ec42bb833e004405d941f1e4a39d46f2835928420aeca0ec37314e53c96a1482e905ae083c04b80671e4a50ac78e8f2d27460d64027827d255a1cac26c8f23090a0222792c2e905ae083c033942b283a3c92a15c19f061a1d8aa14c1d920b1)))) (q (q (ReplayFast.packedGroup 6 0x47f47ff937b05ae083c162926f274642ba162d37b021a01ac93093a315b6365c17383bb06320a3413c93210e4a0b12748c08505ae083c05d81111eea4bbc7068d3521c243ac16b820f00ce025c0ea81e703ca07a473a8e011d2244ee1ac811f0ea64aba7bac111041e3dd4706913b033e4d9c927513b885239aa844c16b1d1d3dd616b937b1eea4024844819f08624dfc76b5089885240527bad37b02220b5c1079089033e3dd49b3941e9eeb04449bf91c71ee942260888429211144d69379322a1d707ec0cf81bb037e06f46f284311c5e43a637682b90cce08fa870c3bf1cea437e1ac92c521dd42be78a843121514226937940126453f2626687789eeb2b6c6cbcf1d086242ba56dc871267604742188eb8810b021481e421b87d20f9c35b4085810a390c6cb80110176086c07f80f721d23bfc7e48f7524aa06ec02a82bd038e45940ff421ba1a602ec00880851c863f247ba8111201a0f1c85b8eff00722b6c8748429033e086c97390de8437365c16c941508621c7c84480a700b60a34424823f005e086c8e9868902a614c42ff4adb810a390c05d8011201a018c7e48f75216e3bfc01c83c702224b9c85b8eff078e04446cb90df21d6422402d8adb033e505438f80a701520a3425d884921c200bc8e9853102a543ae0ec82d9041610c40e2819f099a07ec0f490eaa16f0f1c812c1bb03fd3f26088816921a634dc7e445b9812e0b6493a4085817647f404241c5812e0b641ac92c6810b40f405d937b21123dd4806820b021a4dfc77f830121be471c86940118176004404280f5018e07142dc8e5501fe03dc82391091e0a3f7c8078d9d204a455c84a50259ef600ec04d820904b6409417381e710b6441488784630c2601fc858d2690495409612d8209220240947e68d3721f5409697d8741049116e60e2904700220714526833ba6fa0cec84a4345838649f20e2c085018a03d400880bb0b7203dc0e28fff1dae0d147a08fdf80aa4f4a1a2c34504b64a148044345868a35b67d490151a6f07949b0434582364d7c3a0815c838b02142dc80f7018e03d400880bb038a3b9c1a28d6d1e3a3c5419f8d371d9d35b6107835904fa1dd494792fb262a3b3a1a2ceb9023a0d149b38f1c90a30efc1014345841e0d64438827d033e1dd494792fb21624d1c8ac41c5810a16e407f80c701ea004405d83451ada0714950907120a201549eb81c71b020b9c1dd92e5206600f4a0388509adb096c1318fdf24aa0adc85b41c5868a0214008820f018e35b482c835904fa1dd494792fb1f6e048c9ce81c506e628ea6b6c20f24aa0a349e74429878e07fa1a2c0850b72004405d8429068a096c1318d6d1fbf4a148194d6d85ce0efc9d94345868a4fda428c2e720ee502c3d5c09b08de118c82f9067267e216a1a2c0ff018e03d43d58f89228e0b9c0f3809b10b6031c9de8713007601fc227811d0e6a03d4428819f1a6e05247e88dab2276146c22b8345204a44d2428c1e7077e03d410047aba77a1cd4389833f0f5600ec03f88511ada067ca004d6d85ce079c04d885b089e00ec08e8d37029235b47ef851b08ae3f6c19b902580b23f169a5841a90a30cfc69b8fe48f5734dc79b4429810a16e407f8011041e030c06280c700ce02ec3d590591eae41c41ac811d007609f49788775033e1c5c961870125c60f4c819825b00fe4aac22784290c12407483347ab8b7200441078085018a031c07a80bb0f56096c428912f1f1242a41ac811d25c6067c978485190a204747e29285215d3f16107835904fa1dd494792fb10e2067c97193471f8921469428f668f5702142dc80ff0186031c07a801101761eac4288f89023a00ec812912ea2cb0f143765025841e019c1ac827d0eea1c5c961870100fe4aac1e9844f0852182480e913a90a303d41e3885120470794101485181ea031c07f87ab0186214408e803b204636d481290af22af4b8c02b93d726dd40961e380c3018e03d49df802100b2455c8b2820f00ce11bc2f7807f05fe1c4c14692790df60c6495583d501e240929dfcdb501ea4f5c9b780f524f9408e107806706b209f43ba8717251e4b0c380807f25f64aac1e9844f085218247ef901d89be111a428d3bf1e6d1eae107915f1f360d6408e827d10e21dd40cf928f25f63f949a391468b73021400880bb0b72383407a93791dae03ec80f8fff0e0f4df40469009090a0a4c80e90230c26097442845b9810a03d400880bb0b721c1c8fe87aaa7d7054c2d881cea7b3120c2254f2983ce3ca29ebc2bd252d1c1e07a93d70f561c1c9ec9050a7c73b9c07d9070a7b303d49b3470785ce083c06380f500ce0eec8e3831927463d5c146811d04f21dd499087390e4a030c77380fb008202bc83881490e0e0fdc8d6905ea7af49bc07a87aa8ec7032406388410d0e4f622dcc0bb0b721d8c9e3d1fd1c351d8e2dc80bb002202143b19365a5de39aa3b1c0c701ea47f473a936506b24d1c0de941c8b7300441078085018e03d405d85b90ec64eae7ab811d10e24162991d12f041e45623b1c011041e02ec04280f5018e16e49278763259346ec0f2801d02cd493e73a929f1be51d8e063936526fe4df45268763215e09748b24763841e4c8c85845b98b724e8c9bc8e1a8b73067c2dc92c90ec63c549278e6a8ec7083c3b19364a593083c9a3936526fe3c749648ecea6cb) (q (ReplayFast.packedGroup 6 0x7493e42b983d604ac0ca427b8b3e46420e3c1dd02b9048609281e3035a065205dc0fb008a12ec0554085832a066409985a2802302ec0088085217e0484823417f8e2601f2090d0fb024239541e381c704f6438c0bf427b81ee4094782417f838e04440908e55201e367415d8f0500720ae47e6833f268e42cc88081bf037a0b748749095041209240bf876524c6131c958871b015201f422784f304f6442215cc1211caa403c0e382bb1e0a00e41e38111012a019c6ce81d7023e05b488582b9060244040f3933303f60b7c0df81bd0ef24442180c2dd08550ae66ce82070412425402d884927360ae415a86ec85770f1c088809524aa06ec79482b7268e440484a8fcd1e4a0b74104803d023e10aa0e3c1211caa3dec0b48fcd022234da0e2c059252d0486823806b038a442409080fb24c23c120e2d00f21f64dec84a91ad2206012c086833b04120254033937f23fa471c7bd808d2202047424282dd221e441430983d525be092a090d00f2212048487d417f812a019c16e81d924c90486086806b012a019c9bf91bb1e0a471c00d803700a63fa4046910122060b740ec84bb01521c7c40e84c7274e133c886911103d216fa042c0110176021409080f5038a01d407f80f7057641c47739051041e05fc02a81c727ae3604a03927c82ff3ffc0bf8f5706020cfc82c4301823a04f443842bb8576405415d83011f3a3c52180c2bb24ea0794162912f22ca080a162c1e510a10aee1e382bb1dae42dc7a0816920463ea215dc3c705ae083c15d90b7058a3b3c19f8f1d06b247aa162c11f040607fc0f3819f10e23c7215dc20f2046080c0ff81e7033e3a4479b929f1fb107160e28fff038a048404280bb05764f1c16b820f00ce386c82891ad26f601ac07a809724c24e8c7ab81c923724eac08e803705ce0eec18c828d0d1209e43038775163a2c1438083f920bd0aee0e28121057602ea0e2c1c5058a4d920e2c2c5202a0b1409080f5010a004405d8301085207140f28851226a39aa214d3671cd64734026932286030484162873f058a49bc73542c58242021416280f51c1a4dfc76b80fb0e0e407a162c0bb078e048407a90230f56048406280f5010a083c00880bb078e0b149778d351ada079c0fd8e93037e06f48748e2f0ec6097496742c5878e0c04162820303fe079c0cf924f084f123c04643019c023cdc213937f238e0c047ec42c5823e0b1421488711b6a471c747816b1be510a60cf84289b6b3e3c0b59160858b028c9bf908905891eae09080bb0576048404280bb0f5639ac937873e8f57031407a83c70f5603b40f38d6d26f64dfc89384289adb0b5c10791231ce91eae1e380f504051de634286ec8e7f451c07d8f14886315140b14427a3923802162cdf326fe3ae215dce1b26f24f8a0e2d1491f1205ac7e8412182423ffc09082c5010a004405d81c5057610c439f842724fe0b5c107809720ea41dc131868720f2136c30791e28e7f4c7493f8fb70ef205b483984e103ea1bbc83c84d920ce1cfc24185350afd10c6090843101091c862c485c685770b5c107806708621eac06d81d503ea0b9c04b872120a24b541dd82ba8f5707143d591f324fe1c848e5826320ed1eae0e2931d086249fc9ef877985ae025c03392d510261bbc33a90788ea7187435b4431a0b250a49a841c582fe4144218833f05ae083c033905906b209f43ba8717038a03b47ab811d00760c0443890771dce067c13187ab00f90716a149059038a131c1ac811502fe01b47ab83011dce1d4c04d907501e6136c17490788ea74c6c2e381190b124aba218c067041e0b5c828817f067e05fca149059038a10c40f98721a0e2133483a4431898e05fc0368431060241c477384cf0136041c83c85bf85d203ca218c4c702fe01b47cd8431099e3e8498d82e900524d649d24431a1d63e6a0bfcfb702d23d5a090c2c5010a0b5c00880bb0b7e1c847a081210862044407681e703ca07a480d8fa9204205fc16b820f00ce025c0ee8778886335dc08881fb033e06ec0df81bd21d23b5c21890088e4304440b48d6c8b7f02ec08880851fbe4b9c05d8011010a0b147ba8fdf0b7e044416b820f1b2e03b40ea81e503d21d4c0ff819f03763c7499287208ea7083c03381c50ea63f9c26d86871fd51d4e10782d706b209f43ba92c300ce025c08f92af26be1d4c6da4fdf85ae083c1df8fde8b7f02ec0088085058a3dd4a0d85bea15f179c35b4fc9877e365e08882028b7f437c08882d7041e019c04b8d9701da07540f281e90b7e457c7e4916285774c8415d45bf85ae083c033809706b2071413e8775251e4b0c857811f02c64abc9af85bf1b6b098c8c04d9782220b5c0fd819f037606fc0de913b1b6a43a46cb513b85ae083c1ac81d904fa1ddc99382d70721437e16b820f1fbf0f1c86f912e9f3b04447ef4f7582223e7493a81e510a23e7493a81e522ae044416b820f00ce44bc1ac81d9038a09f42638777250245949638f7522b13e7608883c725ce0f1c0888203041e07540f281e91f3a04740b48fd9253a21c27cec2d7041e019c04b8f8f1e6e44ec7ce52c782224b160768202a4eb455c7e85165841e0b5c86f515782d23e22875c4cd1f394386374868aa15f3f942668fe69eeb026c0fd80f300da4e7a748c11f02d221c47c742c59d220b1470d4adb8b621bb2162c0bb010a) (ReplayFast.packedGroup 6 0xdc2a40c1eb02cd51fe2d781d2a8fb0f542298436a8f70824a3cc2df04954fbe9f787ec8ef701343bd525d80a64972a3bc4c9095e127c20194758f861f72a39d04d04be410aa38c0ef01be080aa37c3df095951b62cf924ca8d7162c0c0546983c20b841c8546783ae047c0b1546580ca077c96a546387da1adaa30c01f029d517e2d091f8a8bb0b5c128545b80ba10742108537092d51660ee81628ef7040c04446738ce61db213cc2790ef619ce422867294332864367545789d20fb42535455909620d432746538ca6514e41a880aa8a31ec43c8507382ce0d42584c37920e52a865508a3102862c22550c13d028a2a82440c881028a229246fc13d0286237a48ec235045e24729b6c06d26d9513e0378257005603caa26c857104617ca402c591100a069aa25c3790dd9512633c86f0a88f1afc36453d5892a4f5424c5445809e022aa21c5d90be54e7e34c869b273d51061cd86f4a87f079c881451d8d4614742fb543d8dd21b9c0e780ad815a0732a1dc5dd0bfd50e6206841500694e4600e9390a86f016406054359c76433c22b90d0a86742f4869864d21b950c641e921f065d42c6858807ca85f1b5c4bc542d8cf21a2a9d5c13f27554e9e117892a9fbb0a5c7814ed18cb64e9a766cfdd1da212bc7664fdd896612dc7ee542ba2161732354c6a928531fe42905427813600a400d809d02a60742a11c5c70ded272633189c8a84319b4a0fc3870de55076a038938a8330cc4a05c79b10c21b32a03c65b1295501604d801b013e00ac12182c8a803026c04f82c7058219ac99f53fd904e1e5a9aac37f0136027c1899354a7f704dc0e853f98f264b429fbc22f046a24829f5c5d90be94f8e139934d813e4d349f181a11e954f8e04d809f1db9272632e89c8a7bf127432753d3893a163a9e7c56f0a12148a9e3c0a1013a4efe2d6937ea77b4ef409e8145114d4ef6442814311c54ece06b80e103f94eae283855f0a454e9e2ec8273274b127432a539f8a464e76198939b8f361fea9cac09b0052006c04e93eb03914dfe28785a8a6e3006c015823ca6cf16d42c85365813a3fca9acc42905914d5633482c6a6a3212c41385f2a69b027c04e8ff4a68f0b2499fc01b0056090a4b9c9730ca14abe36d883a9ff31b6c9574ee19dc23fe241fc5db107d3b867a881a11dc14cf618e91d4a67700e403d92fd10a54cce2b689e08e231c442914f299e5220f2991cfe90a414bee41192f190761a742fa501783423baa78ccf8b202e068478c52e785d6087412b52e188de09a42f78b66a5bf4a6c935815ca59f0b9493f52c796fe2dbc1fe8b60853b1e4c41d829d06694abe32e827310ce1e741ae529f8446089435b529d8d6e08941ba528d8b6e416293fc21504ad49d69d6838324f91bee03382090df5499608883c70631498613590daa49f0b740f092a6a42b041c1549296a3fb07b41b58194a3d704448e4c1e701e5471e088918d83d203ca8c0c4ed089545961718284a2c70a349a65161842e0a0a8afc7b50f6e1e4c42c918ca2b3467436551578bb217da89dc4b3095e3ad289acebd02da3a8a897c113020a3aea893c64d2231448e01c84b30151444602d8152a21f0b9c18c510da67a13f2885c81b10d144260249394a20b193433a5103813e0bb4079473788da147c39b807aa203046c08f8ea48e6f1cdc0a450fb8cd24a5a875c131249943a637f8714a1c7019494650df8522083c97a50bf80be00d285bc5e30d6d42ce26c860d087140862729020a1130dac90a42bd857a041c94b5079a43e1eda83ac3cb037e1bb2839c39306460dba838c5d70be9419e28385590a45055e092819482a3055c00e8150a0bf1d6440b4fcd8cbe3f3282cc80720a3205c2e650258a1e14ea810c3e5088d407e4128838a0371d746ce50158cce1a4a7f5c6670dd9108e35c83830cd21bb220cc4190042108a7f4c7f910d13f9e0a285289fbf16b4287853c9fb319646f94fd18fe6208c2f986a30a413f3620084c49f6f143c29f4fa9909620d432a43e18d6218042ff805f07c2106a7d0c7b10ef93e767ba8f8f8f42487c9694f898d4e0cc27bdc5b50b493dd604a80971c353cb62d78f2c9e6f1d744344f2d831a1692794c7f50a453c962028f238f821faa78ec5e10bbe00d278ac50f0b453a4e18693549b030dec3764d358d0203ca50cd2e1076528260a281a893ff15746da4973906a212a2cac9730b2927161c383b292e7286432d89c491eb1e743ab459594321b5c04a8099012e25cc36f886910ce1d7c40687b10caa1a8c2ca89ff0b5e23d24b9ca190dae34d404a8099012e1b7c433875f0f4e1ec432a8df30d4a28241b086bb12e636043764e918dbe1a5436648f59b3a23d2747c6db10ce0c743ce83609ceb4b6c3644e558fca202a70dc31d06c134d632b8d350f62286436b88669c1b0bbc700c217050937ce04c809710e136d696d86cc9b3b025404981a69b030254049837d034e23d26b6d2f7101234de42c86cc9a6b026404b866714122864438c5d90ca921ae284859490a3019c3e792a324c64a9c006824a8f57026c08280f28ec7007411e473f87ba11fc8f0470780b249f2344c4390fd201f22dfc4eb03c6167c2e344f383d2044c9b8442b80ca153c43591df02c510a635d824287f300fc07e826b08de01f219dc03f08ae10e43f4807a86033cb430c8f228577))) (q (ReplayFast.packedGroup 6 0x3e5c73b54b79bea39fc2288e9a9f2f3a0c2338e889beb116ca6e45259bea11bc2348525089e01c4a48917a81570a5c0554df58a4a084c03894f71be345a423a916c9263199ca1d49238a9e22a2292c46308ba115c109844f01d6036428191708427248c22780eb01b2009c00c8931083614dc109806b089e009c00c841b0a6e03ac06c85251be924c6038806b29ee52dc7cb89311be1540e0d7927ca96f52dc491550186fa065a899c79b0669399e7338e6908da44ca733c46108a6399aa7fc6c10d99248e49194f729fe53b4038806b1d06172474254ffa9d201c47cc54fda48a1b2aa7dc0fd04be0b4440e90e30e26001403c54f988be11ac73b54f7889e52428a6c45d229953d6239913ca9db01c403594e923ea53b422c8e9aa9e753cc8b5847722d953ce236846f22f953c6a778dc508da36e2a77c45708c611848b954ed80e201ac8fa8e9ca6c3039c06c9360a9d7083c8f154e988c2118c22e9182a5570b5c95554e7856a2122a72c1dd24d9538e74484531cfd53862279340a9bf008c00c86bd02a53a3674684b71bcd502ea0592d2a96f14dca5b5341804e006420d4fa38d360cc27cccf9908e611d48be4f99a2ee11dc8bd493188ea3e62109c45d1f45084610982110e15248e22780eb01b201ac4988923268237d62818df4a683248c498844f00e201ac9a094911d05537622a8e7aa937176432c85f49cc717743004e4b9cc6392a9a0c44f01d60364491850312620ed4035934129363a5a9a0c06b1262113c1da93411cf6115474d43c18dda0f041aa54db8fb61d92a64c2dd24d9248e4918931089e03ac06c807129b6532423b846f29ba0ed40389341292245a2a6ec50322ed532622783b529365322a6dc44f076a115c231846129b616148b954db88c2118c4918931089e0ed407580d92682140c8c149239262113c07580d912463e8e23185031f453dce3c9833492470ed4038806f1ee63e6413194db2932248aa6dc6331251536607380d90405535e01380191fd61072975cffd03423b92498c93108ea11cc975844f29930ed4038858522f93fae35d8feaa96301c40368fb502d23d52498c3b51262526e2b9856113e924c603892eb00d624c474252eb876a01ac22d845d08b24cd474e52358d6a0d42828c3d9093d3efe42b8fb38f260cba703c23325a1375e97586ce935f37a44d6cdd70342381a498c44f076a161237ec79525a51496038806b1bee116c6f843b581ce48fc06c949b040648a403789ad135e1bf40b483b50af62604a588537121e24c419a87930f6a0edc17b826b28e50ed637e949b1f6626bc0b480e7247e036410192290aae0ed4278807100d6008c00c857f09260fc429281531f0e244a292c50720a214927d9c9af29361bf40b489ad2452155c1da84f100e201ac4d3857b092627441f885cd246a14a2344c015000e1a2237ec3b5135e03fc4d680e7247e0364101807100de01b47dd8fbd1f6a3eb413184cb0c261bf412782df05ba3efc3778fb2935f26b4073923f01b2526c101922900d6388c0388e1900de38443099499004600644d789230af627740a981431f0d26b691f949b076a01c4037806d299226b4314862b0d66381637783509bff01c4036806b1c0a116c6ff49ad81ce0364101807129ae2464491842f135a5332a6bc0e701b2080c03b94cd80e201ac711845b1c31526e1da94cd29ad26b623a906e926308a4119822f135a526c49854d7a452155c1da84f100e201ac44e857b092622a445283f10a0e1484828c7f320a1535633385fea9a700fc03d840529a31f0438a54cf86fe0c4c1e854cd89f22282a65c66b23cd5326038806b298e45fc23a8e86a98f117422d8e9ea98b19ac37654c3828614a219dc3d50675398612c825b1cc153069fe832ea6574cac18154bfa97e15942ba89a6a97f22742b088a8a97b1f0420143b5876a48a2a5dcf4f02d23ec2a58c0711eaa3d7c7c394b0a97309443a08162a96f008c00c8152a96b039c06c94b384060e040fe54b188c6243aa56c06b1c41507e1a982029cc709647314991a43e20621dac6d30aae26441a983b4a07f184c6f543b5876a52c2709c07100de118c13190e49337098471443b581ce0364101807100de01ac1da8981112e01dc70c8e111c46184c31e899b292e26621dad03f0ba2207c3dd806f00d6384c7119043295a097c1da4e1380de01aca0f8e1104c20ed4709541f84d652ac1dac3b50d0e507aa58c0e701b2080c038806b121e524470e906908c641ea4c8c6d30aae15ec4c888871232244c2e888170fe6523aa57ce1104c2384aa56c06f00d651cc71154ab84c609ac81b54a9a0823884131908093230d4c4c854a78732237e1bc83cc9103237c4404941845e08cc4a04991804600640a980e701b2080ca4f8f872952529c4c8898aa953257c0a18890a94f01ac2e88817103e1e4c3dd92d1076e099c1328e22a94b16bc3764f8780de01ac7af8f4904c637a26f6cf871bda098c7b749919322225c4a894a38286523ca50d39b25a5527e037806d074a0c8c1a8503f80de01ac70e903f04c641eaa4ec25f04b6426aa4dc66b0c0d5266038806f0cf218aaa4bc07100de52562ee8628a92701bc036839b069d524607580d90a05523e0a19066a91b1bcc1dd86d2a6b31b949ac548b8dfa092aa44c6b10d6a089aa43c28b050a5216191948386f6) (q (ReplayFast.packedGroup 6 0x51caa3bcf890a4551ce2ec8fa8a8d74b6c367542f8ac636d22dcc1d90b711d863168760a6b31b849ac5407821602329ebc3d728ed4d06a559472a49f019c927442b83be10aa99bc2d9266d21d607f887490e703f443952758d664d02661c6591985484e2789212858b044416240ab808602aa6fac4631be947aea7794f2a2b7076ca35443183be10c287dc10921f5447607d911ca2af0b9c8f54f2181f63c8213bc2d904ed128e26884a290db0b6c4364865807221924e3c5ad138d437e26490dea09f07bc82750478cb2455a81ec12b290140ce0849274a05707a4920500d82124f5a1a2c1050689214e07b8852a0130de4900500583de456a156c2ed05593bbe33194069be71b6ca1749f383de09ea4d8cf0f1be64a5a49bc9f3126e024c04c86690cce26c411f8ef49363199c33489b09cbf4aec253850f07be14fa49bc93713e6024c04b86690cce08fc4d88eee9be7007c010828501e2129a49bc6691fda24dc72f80f105de129c1f28df29cbf3fb41428033094e13a42728df38dae195c04c80970c5652442ca4a018c321a224f9c9f31402041408380dd0cd2026404b8e5f0162411c06e89371fda0a1410b8df29cbf026404b80c1003e0a148234a018cd2199c94b8057017e26c404a8099201206bc81949f39402037c2538033004219a478780c10cce09144f94a018cd202fc94b801f0042015c25380f1050a27ce04a80970cce26c480281af205526c672f8233045e250a49bc9370dce195c04c8093012e51e43338a0d046a0a8c3c0877d0f0a216491687e7098a0fc420083fd13be26c44f9853b0a1e28024f9c57b143a27cc8c988b89e1f037406f82851c2700cc2534df38cce02640498df31c263c3c77a4df38cce195c04a8099020637cc0604f0f9e1e096472f4e2f89de0bbc0794df39be640348048e2f1cbd37ce04c8093012e06bc81e8e2f123e240c6f98e5f923e08d44814e2f9cbe38bc12f90a09cbf096412d8e5ea923176c7d4548b89d61cfaa3cc6691291280604c89f323122802a36c2350545517642c86ca938f063488549378cce270433486570126025c49b8235138e37ce1518fa11be551361918348a7a30e6c379536b8c6208c43309070a6c300bc00e8242a6830dc41bb837b24314cd61e38d9688770f5421d532f821202fa344c68929154c96107945ca567016c0aa5017a296455432690fe998710048ab4bdd9986198c5ee5003a02e400a909c45d07e547d62ee86249f333e648fa520586ea0a9c90248479f323a6c4238e9ca3e3326c0a28af69f3353a47cc515d88020ffc5af515b826651b288fc10327a1442e28785a4a1cb179401a50df87ae12bc24f4fed843a484a56cc04b08ce17bc2024ac7958e08bc1198ad8958f2b1c11a8ace9c8b19a418c4e0385ca095a6ffc3d5099612ec02280bb23e21c8c0ad92a3086d248e01091e08ee7197c2f947618d7e175ca2686ca84271864a3c40b980da01ac10980b9089e03ac06c87610ee6140c7014773842637fa3b0c06d08ba118ca7b8fec846f1c8c3b082368427084c3b9816912451dce3b980b9089e01aca4894b693bb14242904773a1be113c3b980b9042603ac06c806b124605a44ee8e450a063872722c533089e43924eec0270032107ca4b806f00d6442c4ee8613292239124eec14313b9442e03594911d35248e05c8923266a1dca491c923076937c62848df0a1bf02e43b994e10a66113c86f90e5a96a535a86fc45d29991c3e38786cea0af442c2e9504f8b42065a156c363055940c611e86049fc71af47f0c6b90af9384e04980991dfd37c63f985209223146435b487b90361ee23b9c0b9089e5244a76452583be153c0af40b98a4a01c405c844f01d603648a184750a0644f23b8d41f094902e622782130a4a02e4a4893610ee205a43b98775877a53623b9c77100e201bc3b990e722f644848ae82d101fe097ca72477380e201bc23a8e1321ca447c8ad82d101fa53923b8c07100da3f821f9cdf108d211bc8bd40b98a4a084c038806f209e40ec05c904907e61dc415b903104b60364038844f01d6244428184f920d11dc606c8019252d0fce038806d1f6a046c037903b026e52c401d844f00c2009c00c8ee5012603dc3ba87710e46029c054828d0ee640c499782090e2a1bfc93383f30292417428d841a8ee301c477280f700de40ec09b94b100761dc23bac0711dca03dc0368fb5023601bc81d8137296200ec07480e701b2008c0cf92eb032a0d5c43d905703ba0b740e3926d0e86096c3d79031071a0ebc18c828d054e1dd4822487b8046039c0ca835701d2036403883bb23fa4114992877580de01c481d820f05ae03dc97a87750ee31c5c03c83f584c641ba05cc21300e201b47da811b00de40ec09b85252962039c01192b305a21c4c3b8873b038e415c1fa819f01723b9497591fd032a41141ab90de8173084c292807107ea067c09b94b100de40ec959871b0f1e0b4412f80fd01b200649b580b887eb01c40368fb5023604dca58806f20764acc389871524ce4ac407e803b089e01840a4851b268241741fd83f5015252fc7729045261a40c443d86fa9fc33f8423a8fe28ee700643b954bf812e083c37f541f9fbe106a7cbc6b10a7d149603580711cd201ac038844f01ce0364a5f8e850b0a507c70c4213889e03ac06c850304261494038806b296e) (ReplayFast.packedGroup 6 0x598e7f69661867a0dbab2fc02f00661462ac6c1432b19597628285a8a44b0e64912565b89ce129ab2cc3fb2415595e1f894d4acab050c9e756538cfe13fc3455651842e4592b27c5712b5127fe36089feac9b16d437a564b8cce398ab24c509093a15ac1fd84f90a4213043f287f6ac8f199c30355858cce5612907d20f0d995916b2286630cb62f82b22ccc70cba2f3ab21c01f0066106ab0fc37d2bf206141d295571be31bcc33f85c6970337c45c0560f8d76177435b4e919d221e6cb0f832e9703583c32d865d17a52d865c086330c6a2d825c0cc9d0c7e2e02b20c2fb076157fe07095feac7f58ac1b75491a9222a24553856519d558f60b3834eac774aecb1cc4e709d21bc2b1bc5850a7558d61b88373013e58aab19ca610aca2f92b18c09d013e0dcab17c4ef238158b655c85651a052a262bb85630ae62a22aecc0d701c2080c9ca418986fa57e40c4837d2bf257640c28166ac570ca41958034ac53027404d81d0ac4f080c0e7522586e6027c9125625955e127454a5383839a4e0c0e85623870e1bd2b10c6d90dae3462748c8611d21587e350869b1b6948961cc922506e60bbc37955d986460e94aec8350ac3b03c42e3561b86de486435b561990ce48b48ca561787be129ab0ac6bb0652178435b4f899f121642b09d6130cb619745ed561397ee198c671561183f20f32b07cbeb0cc63352b06c31b065d582e2959228ac130e4c1919072ac0f08bc197560584a6580e31486272c0313b48f055ff81da07d4912552baa5614faafed1d3047957ee0a281a4a7f7028c9fd55f986460e941b855f786460e941b755ad8db256b2afac7b5076d57ceaf581aa8c0717743014d47814a351a404c29706691ffe1ef84aa8aab15543ff8808a9c3538434a86a128313ece8cf88570d4a3ecaaf8c69b298157be32f8868abdb19a46c055eb8eb61d7c90f86df0d420cc2af4c4dd2ac9579e9fe9070abcb158c2b98ca8abc7142c2c755e185ca1a32aefc5e50d6d577611a82331675576e03b8172abb33fb41b755d786ea0dc41768284abab13e42e555d3846a2cca8b4c47108d6117c8b455d187321bd2a70cdb5107a1a6ca704f9984523e62ad1c6592b45573e2d6850f2b9b017c02d853ea063199c81855cb89560fac1f695c4ab93199c34555c78cb6196466255c58d720c8c35b55c38d16391434855c186460dda8acc65922b2510aadfc50b19d550a6a148828ab7b141c68155bb846a08cc59455b9a3ae510aadbc1430a4556d60a19536ab671e6c8c555b1904a1edaad7c6bf1b6956b628493229fa310047e855aba9ee4aeaad4c1432a31569e05281aaab4b08d4a9f55a38cba2ee2ad0c54f1d7d567e17d9595ab2a1b7aacec857027a3dcaacdd39d0a51566641887ceab2f08bc5c155958f760eda983d3070d25564e2bf9228a36b04448da8318ab1f563c4345591828628a2ac7c7f9291d56369ce948eab170cd419886a70d36149c2f786caa8ab19b4a2a555d8d7e5572ac4c2f70d21561e253946387d6518a899d1330dbd56161148e62aafb1964abe50318066008481844c5814a1312ac1c115063156061be818d0b4a1ab4376555b85ee556a900c379064648025ecd5810cc2197c5ec558197e2198c66d557f846a330aabec65d0cb62f52a5bc28505c652daabdc0a523320a8a818c3ed07be40c2abcc1452a3155de2b18ce8aaeb13c42615573a7fa0ccaab8c1450ada54669cf9518aadf0b0c163805724fa0424349556d8ab2333aab5c65b0cb23372580c65b0cb22c02ab4c4a709ba13a43455567a9ee129aab2d51f094d558e1ef91d9094d53de26e94f6aac308cc838555f89ba129aaaec62d0d95556e2788692aab31e643cd87f90dbe1a7c29347618cbe1d82aabc3a50de955567c48526aaa7155c914550f8cb6543a7f4cfe90a5155460a28f28aa9f141c794554d8cbe50aaaa5c4010cbe4c8aaa4c3e509ca129aaa3c49100a6125aaa2c6591075550e284850719f95506119953f8dae176432c953da3ae17d2a9dc6d70bb21964a2a48f591ea3dd2917d22f20cd54e631f8633173154de7cc86ccaa6b02848c7853b0a7a0f7c0a58034aa6715cc2bb8a8aa41b173490686c8aa6304940a749b3817226ca4c0c0b9130150be360942e90f721ec1db552fa312342aa96c0310042054aa95c137066154a617b83b6a60b4c1436655278ac63392438c65910e154962ac8d08aa470d546c555158dae176c35f884d2a2948c691892b6a67b1b6c99e55218ff220a2a8ec4e905de5472a8fc3ed07be17fa112c225042e1802a8ec28b006612b2a8dc1eb0256065aa8cc6cd28ef215c3c987f328ed545e35385229f7f3efc36754e58dae5392a8ac8570d95544e42b86ce9f4720ec41e8857243e3e8c36555119fd2149aa87c5db1f513e667b98856908f3e644234a27828a050c513550d84662e8aa85d079076d54268dc8492aa0f040439448158ba248b440a55058042090aa7bc4e90d1d53ce18882ca9c37386c91892d0a9df03a401a54ed8f360cc2a74c23b0c0953960a286df1f521e6c3528330a9c3487c19854dd83c603ca7d4c6d71f5153669108334a9af0514a66c529297f4e6c19a4d378d8234daa5bc2ef0d19417e2e9905f034952c610e82eb051552ae0a28f5aa92f120c31554918ad615b42ac8caaa903158c54f547983c60802a39c6d70cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x217c40d85d102020edabbac3872d9525060c6837d06e124064a0890091df1e7cba748c591de08cc46249ed8172269c1f884110ec227b2ba7c31d06bd4fa62bb974e8c2b197ca1740178f260c7496892d3109a00f409c861507b64fa400b577388ae45c290bc5b1242d5dc620894d4aedf43442a790d8aedb05a471146fb8db60c74385417f807a1bec0bf50e9a1d201f2388c7110d915dae33483130d195da63f99208aecf01c4037806d0c525d9635983509f2f19ac7cb8604aec7199cbb0c41128755cee31196eaa66f076499b56bd8cb25af2b48c6592d21510e32c9442815703e405556cd8b5e5b32afac66b2e7540962d690249bff01946ff529180ca4a4283ac38120e9542e234803f00f52026028923886230a6c188429daa164b4a14dc6dd05360a74afa4311907620f43da921f10120eda185c311061603cabafc399079a0c4491245e38bc64782baec6f105ea1bd2badd2072db15d660278088aeaf199cbaad6a524955d4e02e841aa59b044c9665751a48e4884969574f827a506269ac67f1a695d3617491c69fa70e7c1ce80f29f173e2c73781691fa55d2e5848393054e0f32a79c0b529e53c4604e809b1e215d2604e80a10b513a168f58e7d1d0a3a72ba3c09d0136035c07096ceae8b19f4348574382064a5aba0c5df081e17fab9fcf090b515c2eb858606a9df038ca774b8190ae2e04b22573d8a1e144c926573b8bc208e43005739a9625ce43134225844a0a2ab9cc67d05154b1606e92c4ae6f078c92657358bc25c82b99d0b91d3a096c878573185920b2c186828aae5f09cc150572d81b649c4b7454bba9763852b92c2732dee5146a288650ac8308bcb2057158db64bb2b13c6630cba308287bc22925a143ce968828f256d425e331865d18bd425613792b686eb027404f83749deb3bd4850829121293f768798fdd21213c4606b80e12c4d3c2605097149df33be487b8f110526428a77ccef9051e0a5c7844ef99df20a4484b54f78cce53dcb92572b80a2022ab94c0d701c60c62b93c5b50b995b360c596ccae4b40c4253571f81e25c7a1aec27306b95c8e029808aa4e303b493857218cce1802b8fc0df06314476022911cae3b085c14456738d660864b39519b84e6466ab70c0dd01e25b82b8dc1ed24995c661398e1a8ec700bc3b1571780be17fab8ac3df00695c4e2b68b60adf315b4b7c44ab8956177c1ef8604ae23387c7ad570f8236057ab86c3130595387e7dc81691c3d5c2e20d85df0c015c2618982c3079a5c1e176828aa63f4c7c1a656378b6258dab82c2fb172d1e563ca832eae070bc412b4183830607340f28134ac835bf4b204e8588aa3a12b80c35522a547662d7851703164764adfd65b0b5147662d796d10b4a129c0c591d8ab7b56fcade8cf0adff061c2d256fda7f21ed2b7dd6ef0d6d527633182a49cb33964715949d210d5be62b98c08adef08bc96856f5869a5bce09786b6a30b45fca639184ade3116c23a8e6885ff00f412d82feaddf0c94b7756df80b24eb272cd6df1cb15bbe1938034addb138428156e9add21a4ab75c2f304ad5ba628184e30d195b9e889916706b2409aa7dc06729f55b4eb699382adcb13e42e956e3831616a2b70c5030d1d592632d9648adbf099412c8e3aad8712249144c6398c65b0ab6ece71222e097c86d56db8b62463c01a814b0a793966861949d1cb15b6602e8152adaf1bbc0f9834e8253049c09486b6adab0c9c1a456c9ad92430c1318e58ada707a40e656d18b5e168ab67c20303915b3628b85a4ad970d54b1e56c984c209ac71d56c7816a0b1a1cbc395072d5b0eb618c6c98c7318c2ae8c630ae229eab62c4eb092d55de2b6957698c7318c2b48a78ad8731dc2af8a828acf15b464f856719d15b065f2855f14c15afe14282ef05c61a42856c355069942a684890ad0c9a42a2b5ec5d90c9d5aee1d2924aac531004b5d55ff8036054cb14418586fa0614aff5669acd2219ab5dc3ff19290e9e1d396b98d021bcaadfc5092b7d5ade2d8853cad67158cb5956b5a5b2464ab59c5771555549e2b69526aae708d4ab99046ad63158c2bb8a56a8a7193ca298592ac331b5cb0c55f1abe217d2872c5e321c95306a609046ad27209490f8335065e04dc35296930a7d467632c919c9adb158c6b656af8ac615dc55456ad831a4802b55c6610cb22fdab54c10109f95a9e11a8e90ad4b19e4a24868d22361a2ab0fd61f2d470df4b50c18d2bf14fae330865917c14676364919d27d55a7eb348790ad3b1a0490e969bac2203ca72ad5211985130672a84c0a7734ee4410569989d618aab4bcdf10de9574e11995d28faf1f5c4145695904a206282cc56520b24622a8bc56f028620f48ea87f52a2d5a4e1f885f6a51b159494692f6ad23176432855b98dae56e2b47c2a30f0e20aab46c2352d1753049f556898db21b5c68856878216074a83cc3b320f20cc23a3c7930e8d5a1637984ef0de95a0e27385c6ad0313a4b3fd463095959f6a29864eaafb08d4a1850718c5e41c29bfc5b1031a4dfa4e2c5b5138a1bd25ecd57d17b159ee349937b092559e610d844cacef1b5c8eb8cc2aceb01540a956738bfe59c602f823c9adb1b046b6566f8cda16d43784815902a163ab36c4e7257559ae93387c8acd348b42c856678b6e50aa9e7c6d90dae33529cec143273a4f3ab32d4390bfd) (ReplayFast.packedGroup 6 0x42c81148b1a70607940e648ad809e054a454c01d0111229627283e5089920ce307947b0eda20cc32148a190a210e444ec00f002a478a44bc3df2cb5224633493628fa71f4c7d986ca911703f4995807c910f16dc2e648818cf21892426c84d17b624d449c8b2d0c6a18ec5eb975717a921fe26484fc909b2f444268bcf14a6157ca51948f17521fcc40b8879ae4e555a426c6d1177e21345eb8b2d0c7a2f5443bc5dd2c9624c4928805f2c06094c11e484d977e18dc59647d38d2e57c21f6c6b10b4a16a41f6965a8eeb1fec3f987bb102e0edcaad85d28e6f463c29d472d86fe4cb2385c05f1e1117e691485570ba320eca1587b5138916ee13782931de91546334944a8a9b347c32f8ce28a93078c04e8113252510ce031872c87eb555c17784e91c260a2a1edc09f01360b0448243b5895e2b62196c1df0a8a5c3a14ec4d728f908b6265854728f906ce04f82eb01e505fe26883d9086d05c623e81ca82b300ec39b413983ae057a075c1df2741039e08484dd24fa008425640b991de1ed2036c5ad221500663f987d2802f005c07380d900de01ac00c806d0406415470a903904c62462036d4930033005c45480b913ea15dc07580e700de01b40ac801907361bd42e383512ece0c6c4f786bf28324fa40a188e513a216bc09c4019802e22a405c89f50aee008c00c814f02a6537c1c085b10dda195c09b94e082b302e41aa413980de01b41a897670d6a27bc29f89ed137502e600b80b9134e22a41da85b50dea48a4a56857b13a2050c36987751f0e2462074c5af2791031e96980c3a736419a030c3872c99009607e807c802f030c07380eb002e171c2da83b5004a036410180610b02143c2d68585293e031c4d089510d821b6c2e88411130a18544cc40c78aae039c0378023018e25ec36d831d01d214fc09b977520f103a620889cb2a9a2842063d19310c21eecbba83b28187039c07580170b8e16d41da802501b2080c03085810b5a527c43b889080c30184a4f80c680c301b403585651c3e527c2b2806112f64b4c919879880c31594b5a4025802e16d407380eb0b8e00941da949f018e01bc036839b06a20c6c35a80b900c2255c4bd91930d824fa442b88cf0fe616bca4780c312bd0186a4f80c700de01b41cd83510d5e528c07489b31252278c030902481d3159407380d900da01ac8c9888110ae04dc70f81430f263f7ca5a81fd25a2244c2d78233045e1bb44eb866b1275031e45f884d1121009600b85b5076a039c07585c70aae16042c285ad004a22fca4f86c129fe22444438857063a17443c9832f082208cc458402581ce03ac00b85c70b6a0ed42c0850f0b5a161401280c38d7a01bc036949f073625ec1a8890723261b0418d885727d2208c3c988cf07021bb432b952b07e210444b6863b046617e2012c0e701d6005c2e385b5076a160428785ad0b0a009449486db0d7a008c00c80610a7e04dc0a792d30702487c37686571079018636d841113962844119865f25d9009618e85ad0d7a464c36093e90ba2215c208879325a2247446283810dda19a44804017a88205fc43f888b01b2039c10180251302527c4a88061002e15eca51898a80c301c4036806b1bf2153c70c40178db6260443c85b7132e03640738203112e15942dd80b900e201b40308581134216b48c986c11102174442b816908221e4c7da899925a215241168016804b05fc06c80e70406225c43f888b0aca16dc2de80b900e201ac0118019018615442a781591c3205a47aa814f02a614dc82e803f07ea031ca4f802501fa4c1414e897a804b067c038806b1c3203a4012807d0e261c543a69279256205f49af8ffd208a06cc1418ee5051a029a063d4ad121d030e0bf80d901ce080c44b806d00d637e406182631f79030e0bf80d901ce080c038806d1f6a15242a6806b1bf2359c43f88970aca02e4030962307661edc3d98749042205c40a08139018601f4389927904920934066843321d1030e0368d67042201ac6fc80711f6a03a403080c7018603f407b82491f5e3b143b292e50dfe3eac1ed832d0e15225e038806f00da3eb42a7903a9117159407380d900e201b4a2082031f72153c83548818d82502a43fc17f0b6e22b4a4f889110fe213491488be909b0c7436d85630d8253fca058857026e1e4c3f98fdf25a22294114850713fe482442686570be20fc42ea8605116121fea4f889102fe16dc456887f0b0216b443b487fa93e224436d9441112e02e444e86f50af60e1c1d987b50f2620ec96988810b5e1ae432b86ed0706222cb20888690ef1b6c05c889d117e1604360942f0ba21044450865f116117462ab86c52816160409b8fb682ff0ed40bf88bf0a97158c190d2d929fd05fe07380d90aca05fc7ea907d04060ef437a417f876a02e407380d900e201bc036806b00c216040bf887f2882527c4d0820322a225ec09b85370db60a747dd8e21208241b483192d304be03f42a581590aa600fc1ea8791042243a20bfc56529fe1b0442b87930172039c06c807100de01aca20949f0406450409b85372816254443b85d106620cd49828e21208241b4831832104ca0f540bf5779882219aca1d57778f861012a56c023003215ec0a9514180da45028a8c0e701b201b41019141a95a3d740b48fba9fab01c40368fd522a2151c8a05221a44206922e8c8610f76)) (q (ReplayFast.packedGroup 6 0x22dc50d8e530b8238a413a88b7143624ac492897f143e00ac07182570142026c04f809d1c4e377c1398261139e253c721899b093a2f447458e3d140e1bbc2d348b78cce24940708029003648fc4ce869324524af44ac88b713db026c014801b005602740e48e2d1092054c29b8606935b0c8c1ba42759c52038c07080d70052006c13a923f133a0c646cb887d12b238b445bc14f135a23dc45b813d1bd126b600d8029029e00ac0718257135a27b46fd4e2d87064e524f6c09b0052006c04e86d102a607244d693bd11c6031c47449599be625d44bc8909112a18dc4ac86d112ce258c4ae865b2b1d21f604f809d10f909d607180d7013e0274716831904ea25fc43ec32323dd09d67168355143e24ac17b8e291c5a268c0718e4904ea286c31b887d0056095c04e89ed21a2404c12e8359281e4b424f6c0a10136024404e860d0c263bf4869900b21ba13441ac868713da435437780fb096643640ed8728935b026c04e89ad207e3892729c0d70136006c04e91bb0ed2072447f8e250c264d947a48e4d83423b6a724ce29143600ac071825701ae026c00d809f013a389c8dd8769269a072447f4e2d9c52286c50f802b01c6095c06b801b013e0274900935512fe253c13991b91c4d38a62e0867923e9389e72986131c6d38969758f549bbf39743098e389bbb026c04f8dd99bba38946ec828f1bbd389614882931c51382e1c182c69c13199c3464dfb919223dc31b88d89bc719a41bd82c6846f026c04e81c901423d9c7c985ef046e3ae24e8c09b227627426edcea90bde3ad24e8c09b013e3da47be8ebb13a23e522e0c99d0b81282e07180d72b85267606b801b2371249604f809d1249170604f809d0b8224961d295c08b8338b46f189250b8241aa4cdc09f013a38dc1ac8e0a8b83183430980e30136006c04f802b013a1b4c12b82431c4a38dc7058ddb1c9a082c14985c11c7a4cdc95f82768b830cfc3778dfb0b823922492c0e30036027c015809d1416286c4ba923f133a095c492824304664b447048e271c4a1e4c1ac8261281920464cd8e248b83027470581d70142390c1ec84d1005a006c2a7858b0b8220449518437089e115420e8e3e9d1738dc3268e4c9d031b442104e7380d203ec9524e6b813e02747284e2d9c5a492a728c37906e538b671686d3143e028404f8e511cd619e43268e729c9f249c1ed8273121138b633c833d0c5537766ee8e27052e393a6f1cedf1bc619e404f8e5301423a04745864d143d378e04d80e10036027c015923f048638b46f182c11b2e38626f1c09b1bc6027c72982932e5224141338e5c9dbf3b7c83580e101ae48fc1018e18a0d72854318892a9dbf2494071801b0056095c720825d048638b2698c669279134b62d88d2b87023faa694c6d70cb620ea693d44322b220ac34d94ec9a4b18ec76f430b87060c2a672c66b082e53a254fc5a1238126ce32f87d282c3046c0b0424d8412096c126480199ee08cc5c246a58d4a0cba392c7c71001050654f8ce50aee05bc0b5813720d6050c0a091e30e4a26ca691d38b048526ce37186e51a4e074a392c3af0d7a1ae435d8cf7170a08cc37292111a5e34a41de83c71a621c940d7930d1a4a26cc69547259a5a0b4c35d86bd0d7233dc5c282331a5208fc146819f1a4603e405392890e4948469be8d8ea3c71ae41aa8d691afa22fc697506b828641aa693d26f1a4d2a7e35c8ab10d7a15b454f430b86165a6a3f4c7e902fd454696d955c9deb198477a51418f8e1efa896c47d1b81442e2eb9350a1d303fca8550cb842e1c2a846c6592b7141f62bb8aa2a0db08d455f506b8d721af4553813d161d418e0a18b0ea08b38cc3454ce5a08a1ae435e8ce519d5411635c856d02862ac2820c5010d2540ee0a18ac299cb1aec35e8ce50c762df2811c6e30d5a03947fed7490b8d3fee32d849d28a53fde18e827306c13f5633395c91bf21a327ddd6392ac93ee60f193529f6b07a4ae84fb386da27ccb0d40b5816a0b2a7d7c6bd07062b6a7d6c3ad02cd0fae1f5859d09593eae1a4834d03e25bd40b34f8787320f2277ac2350fa53b8e00f93e6909f05e44274edf84661f4a762c66b0c01392e08581fc9c6713bcba64e218d764dbc33581c49c3f387c7258e329c3f387c12f825b2149387e84682652195239607e826b11c9384e35e85ad0dd937e6378911b0de5359e9bd860697ab1b042db921097a31b9c37582c68e6f16c439b4bcf87ae1284a3a840495b30134ba14a118a1217642008773093a4ee2500c05d0a7527fe28593d2930b261476f49f58b6214fa4f7c09f05de4b324f6d12d0c2643324f1c2dd049d275e26c8a0093a30a4c25b884c939703dc03e49bb85de0a2a4d9c26f02ea0d641b98c2c934f137c22549a1934242ac88b825921b526864d0826704ba430a4d0d09b04c2421a4cccfd30de9265e1fe877293173fec0d08ee2930b06847fb4981942a08d44a7497b927a08d44ed423791e62514149934c8087010c14b82370155247601e891c92db09ac040495fa492095a4abc039014d2546094814e92770e040e74935a53e0a0a494c4e728dd247613280789233098c3098688888b11f4222491387b2134421c490f807201ea483c4dd2c2d24060528a6091df025c04a8ed491cb0b3c18347c58f8a1c9a213c10f084d233e0288243047a231633585fe917f) (q (ReplayFast.packedGroup 6 0x258a49ec92f269a192ca70492f8142026c04e93a31e81246e13a809b013a006c014815303924ef40c4891b13c226e432d94e0923754640c448d9827a538245ac8b50ae2276a469c6d90db625aa13ac0e101ae07f4b0f827501c2035c10193550e1109d607080d704064d54015801b047a234c6f981fd070209d40c488d927ee245431d92ed12e12456976890891b337cc35d86672c961bb42d888d912362224484891512430c749ce48d9831218d411792ed12e9234e0c489050c7618d44a2964b128d233604d809f2249226e11e964a8e132724777884c84eb4ecc2d780e100524f1c06b88d30405062607080d70052062413a8a07278e1c24466889b03fa16bc469c3812bfd226e46193c713ce15bc44d93c70052006c0a948cd91864f1c4f3856f01c2035c014801b0406054c44dc09b013a07247ad813f11fd1c269e3858084eb062444d88cd12fe23fc36c809b013a0c7413a81c9272a38b409b8381129e268c83c83110e1109d60c4889b119a25fc36c80e101ae080c469827505ee4d544a7865d10961e0c9d3972e84eb038406b820326aa062407080d7040609d400d802b129e4f448dd892b2e7608f46ef8ddc91a7062450f48cd91fe0df44d6489b8312038406b819f03fa226c0cf88c30052006c04e814f027a3cea44dc8c301c2035c0cf81fd1136162407280290036162c0a7813d0b8e3d7244dc19f0142026c014801b013a3ffc0a793a290c7127432d967d0b1d1876498866702e21a2a0c4c27501ca00b40c4844c846f098c1358f6e83130394016827523c248fc368818901c2035c101809b013a006c014815303924ef4050889b046e218c18e88cd0c3a25e211bc0e101ae080c00d802902a6026c04e81c9277a357411b831d12ce258cac788949137265444d898f29462552431c09b013a006c014815303924ef419887990f261d743da8863119b221447488e32946234a431c0a1269a06947ab83b30c960d644bc461da69a192c7ab41898312162413a802d0052218c30e92290af61464ae2423781c2035c101809b013a006c014815303924ef48ea4189846e19e443e80e101ae0284014801b127e06244a593c704020554466893d028a4d347ab864d1ec108de13a80e501c2035c04d8029003600ac04e828d10c6187491484830af61cfc101815303924ef4a6a8245046e27444e188a311ba08d4497486390c609d245bc29305223d92431d229090643844d647098136027c04e8ed306b23b721f9c6b30c490dd671e86f48633118c1f9427584ea038c07080d7013600a400d809f005622dc91f837504c609a446c8319280239149e482c90da648a41218d97272a053c3848863277a3d22431c37504c648fc06b80e311b20c64a0086d301c2365c9ca801b0052053c1348e45279248a4015809f01360b24121870926ca26b4a4a8959013a4f1c2bd8dfb1c4a05e423189aa8e13006c0149395029e155c07180a101360244015809d04ae0ce41a0833d0c1247d4498868707e214cc9de870910c624847528f411e7a3d0c79f8f3109a20f640ee82d91ce524867218863813e3d2a384d4cd10c50c661ba923f01ae038c18c826904d6018c050809b0122006c04f802b013a08f4713909b2142401c84f8ef1211e095c1a0833d09a20f6423180f70c123f0c84e843903ae0b6438448d986ea09a4135923f01c6035c00d809f00560274369892111b20c6411e8e27200e423c19e83592139236607080d7070607ec72482b5245209a413592d10f321fe446c801b0052053c914809b013a389423189ed027a3d32724c0e101ae07ec7244e4f9db23fc40d08f469c9348a413492d10f321fe472488d9910a01dc46c857b11d2523c4714e49803600a40a79229013602747128463125e27b644f857b11564ef483388a6925f04f47a3492184d209ac07080d70052006c490887d070622540a781fb11a604f47a682b51e8d2486134826b00c6038c06b80a10136024400d809f0056027418c823d1c4e401c84f8ef1211e42841a0833d09a20f6407b80391f86570484e897903ae047c49782d904e249ca1bac375124a24221bac6b9247e2484369833d066e48a41ba8889070e038406b80a101360244014801b013a0d5c4f683831192053c0fd813d1c4a4d3479d8ea71eae3d24268817701ee184c16b870293db1ba407180e101ae006c0158319120a08f41c28e4f040627b21bac38701c6035c00d802b06ea242472486e71c8a394c482823d1fd6393e484831d27ee0cbc3c8879d1c9e4ada729c09b0036027c015866b04860b02724c31d121a026c04f86ed1c920b245e8822905ee503c1974e49863a24147fc8926924348fc04e809f2b82242436d80e101ae00a400d831d1c9204dc0a783312bb21e6c10186e9070648a448286df13da19844904e499112038406b809b013a3924b6788c89c93038406b809f013a067c09e81fb1e763d2c721c3591ea138f607280e11c534f1c2e34e2781c6035c00d802b063208f46efc26304d609a484248b784ea24ac134826b04c6038c06b801b013e00ac04e88b712fe377cae0887d063208f4842833d2135377e04e9200916f24ac13a826904d622da4cdc65d2e5e496c3c045918a16164245bc8b713465bf41db48b7943e22dc32e9355129d22de50f86db26aa466c4a745c18db6565213ac0e300561704714827504ae) (ReplayFast.packedGroup 6 0x88625d84af1d7107ee07f93ef1a65060e2578bce828300cc1109721084101ce18981fb1a5e1ae418983550d5a1aec35e83131afa35849bd8d8b00e636bc8db842724de37ac6a48db31b5a17bc25d8cc502862a5a039c6ad1ac235f4035807302824c5c6be86af1ad20d2c2a3854503ce36a46d884eb03051ab603986ac94670f5485949ed89da5cec311803308991ab635e88ac83f71ae4189835503f61ab403986bd062659d46dc8d9b10cb36bc393c6b90d7a16020fdc3131bd628cc0fd831506260a34432819f0d721af41aa81510e4e36e20fdc9ed01fe28cc356803d0d720c54189828d06aa37ac0fd80a70e461c5c03e82691b6507ee35c83550d7a067c0fd81511b7205a46be81e51ad127b651986ad007a1ae435e8313051a27b41aa8deb1b5a03dc6d9826913961c5495880a7033e05446dc8dbb02de36ba4f6ca330d721af418a8313051a0d546f58865033e27b40a88db893db352c432819f0e4f06846be94791ae51ab65198dc9062637ac3568dc91a6e0a9c69f86bb267e27b40398315061a0c4c1468ddf0e4e12ec6a4c6b91b4d1c9e07f86b90d7a4cec429872706aa44446dc87ef02d213f46b484c727191ab66e48d37054e34fc35d86bd1bba1ab250bc0f726751ab65198dc91a6e0a9c69f89ed1b56354c356955f1aa11ab63438d57054e1aac6aa8d490d764cfc186864d1bda216c6a686250c1a4b3c50b86ad09fe060a6f6c1e70de536ae189807313da34dc6f6828d01ee36ac99d4ded8d721af41aa91111b7236b40b48dc31ad136ae6e483131b5637ae35c83551a9536ae6e48d37054e34fc35c83131bd636ac25b8da786aa369a6d5c6b906aa36aa6f5c6b92abe0d546d64ddf8d761af46eec05f0841373602e81549a6f0c4c69b4dc986260adc69bc6b92a4527b618989ec9a6712bc43f49ed8d7227b23d6c4d910da18643d646ad8d761ae469b8cbd16d218ec65a441f85be098c9ab41838d761b9418a86691d264d6c04d934680e71ae4189835500e60c5418982031af901ce07780730246008c014818322ae35f20c1c6af069501ce01180290d5e1ae43568315061a0c4c1aa8dc9026a01cc8cb80f280e734cc18986b906aa36e435d93611b16060c6d78dbb0062007435e8073083e369c9708db29b931ae418983551afa07941898315040536ee18986b906aa28cc6d982691b7605a46b48d7d1b87079495e4dbb8d76292451f85ef0912369a039cd3300e600c400e86bb0d7a19a46dd8421092536ee276868a9b731ae41aa8d6083070c5418981829ab7290c0a28a2083071b8c35786e50d5a356c101818303fd366e40081409ab71aec9b086b91ab62004a914d33803a0c541898d3290031aec35c86bd0ab2158c4004d5b8282356a6cac4ed089934e6685863b171534de69b860f0c26372269bcd9b0c1a3652699d1b91a5d2c2e97484fc94670c542278b0b1a6e37745198dcd1b76370c231808f1a7128ce69b8ddd146637046dc845f08c636f42138d329467113c5194ddd9bba34dc585844f0d761af420c8dba9bbb113c18a94089a6f1ae418983551a6e11bc6d94d37862634dc697c6b906aa34ba69fc03300424d6269bc44f11d92c2e2278b0b08ce11a44768d3e9617113c35d86bd0832113c6e0847511da34ca519c6bb0d7a10620fdc1fb13db0d546be49e185b644124edc013086d274e4e890ab21b6096c73849d193a2098c12e8e2a93a3421c1348e3a938728cc0a18b0a93735b24b6e4995a68252bc711497bace608fa4b8c1092dd925664ac902904c6383a4acc26904ba38424a5c1130786251e0f48202846f37b411b8df704be3dda49ec131032908de11b82611bd5204670f893d1bbe20424a2c10f2eb124feadd8b58927b387c133826904ba38e2497c65f177d249e644891b8cbe20ea43dc87b0b9923ee22e84511cfd23de086808e91e7119c8bb48ed821a0232474d60b0afd238e02e812302a5237674c846322f1226e00d802b1135232632d96188c3b177433c94490c3a189245ac50b26cd228eaba8690910b15b42b189d2910334dc40c46658d6222022b4c5070aba148a293c0a1013e02741b983770dd61ad42d44295813602740e488c9120a4f8c4934275a0063d6a0c4c2750052006c29393c70ad2067c0a78709110a15a409e81890a4e006c014819f029e09d438488a3269a035c04d88b529c23a9c14a84b911ba19943938853237237a246ec01b005617a42f682431e8d22d609e893d0311228e9e381890aee221645788a3093a22ea384c0a1013602749d18ffe8ad309d40c4809b013a22d42b481c91c5a4e5409b837d1be6221444a831d0e124752442c1890aee22d22b4c8850ad223a245ac527278e09d40c4809b013a22d447181c911da23ec46e86d90cb63a44ad782292c9623da471c275031200a400d8137029e38b447148b584ea026c04e88b5039238b409b818911c71c24a7048b5831223cc31d88c88a4f09d40c4809b0052006c04e815303924ef4293888511c615c4a8c4527803600a40a9852704ea026c04e81c9277a06249a6892f123622d499986d70c9620ec43491d5107a215c3fc831d243e562c4b1833510fa25ea293c91b031209d400d802902a6026c04e81c9277a4ccc29388850ae2238a293c92f269a199c36b864b10d2475441e87f90d4e0c7490f83350452181c1f88527124a)))) (q (q (ReplayFast.packedGroup 6 0x229475c4ef181fa376e753804b1ba935ce0f38ea6843f36c410f8ddd1d85087e75180ed043e5cec75b80871baa3a9c75881e303d2079c75291011d7e3acc6ed80ea843f036c00f91b91baa3a9c6b982151d5200f410e8ead012e087c77881d51d4e078c0f38ea506ee3acc1ac82d91e621a1c7608ebb08ea03fc26684329e633ab47548eaf05820a3c5934ddb8e7a1d1495687d11bb6081c10a821d1d523ab413b828d051e49947574ddb84ae5cec3048eb71d82135c2318dda9247248c0444ef19c2203b40438dd51e62377403b8ec31d4e3bc40f181e9042a49fc8808ebf2e76182475b80eb0a9e135c3a287d108793cc67608dd503aa03b46a08f2304d209ac75f8ea91d623abc1a0833d06723a8c7598ea703c649947529101054e49ec756873d0e860d643a787af22b60604a348eb90b125a047614f2383d23a9a778cea904d23b026f5cdeb22693bbe26c84cf09aa3adc75d8eb91dbf120c8e84edd9d4637ae0f28ea69bbb3a9c0f381e90cda1bda6edc54f087936ee99b8eac801f003c756843f0c124b9a6d7c6871d5d34fe038818901e6440c16682f105ce3ab47558eaf041e3b7c125876d108a3f3c3268833aa923ae2322c0ff086519068dc8dd487eb36ac75940879d4e012e1fa80871d6e00dc760804b1d7a377475d91ad1d6a0f54758937d2376376c00f83411d46151c32096eb1b5e3b0a320c60317110fd60438eb7006e36ac760818900d64df475482671bd63abc75d82e50d0e13cc37c40879d82042c0438eb126fa0234754848704ce3abc1e3922906a9021e760803700d6042c0438ebf03d2062427580f305e64d3c04684850d21021e0258ebd0216172475d8485281100de7558ec10216021c76180371d5e4dec04691b91d52113c029825d07e900de01b8eb71d820984085808d26fa113c24084319d520fd66ed8832810f3aac760810b07ea3abc01b8eb7010e02349be84811bb6591c32040379d8209840258ebd1bba3aec8d68eb507aa117c30982d1021646e49be80371d52376c104864480973b040858427011a4df475d84871d52012c75b43f59d82042c2188427011a3aec24383f51d6d10c67558d3f078e0efc2184d3f9d7a01ac76081891c663afc174810b24561a1c1468ebb07ea3adc276808722ae390c9c68ead1d66078c751820f1d4a151469f4431a5920d3a025c04b1bba36ea043c4ed021601ac04f943f05de3acc079938d05ba07a40f18ea31d7e4404043874324c63b74104824904ba3b02043c4311d7a121c04380212c013b7e0c486130c1e3adc9e28ec29dbb4df47544edb80160034a5c4ed984a21d04a334ec79d8e3a8a769c2cf051e0c0a765c12d2de53b1e1a38eb29d3349a403e4e8b9d72229475b4e73a25e3a9a729c36b296139260c48ec09c8701ac08680f29c73025c16c92a69c57032406884cb099213342678eb71d723afc76180a1114a38cc4f18eae9c4f0b4416b8eaf26ba3ab270fc3e5235538569a590be9c233ac41a08ea29c1f3a8c6fdd03d1d4937b62288eb500a6113c0454db9887236b63098ec08c833ab47548eaf05820a3c1338b34876b0074043404b87aa372426581890c820fd42f78eaf020236b43098eab05e6012c21b8db909d23ae46998f23076936e6085806b271a03cc75181e92b41012e2f7804b07aa1f243e083b51b723ae26f5c26904ce37541fa8eae9b731f4438e87cf106237246ef8dd50c820fd42748eaf1b72190a6efc0ff00f936e63068ec30c263aac179806f0fa21c749518189099601a408083f91b72375408580f303aa079c95382d31d6536b66d6843887eb3ac46ee8ebd236e3ad49bd8ea90096190403581891c663afc1ea8dc9099601a41e38d9703c607947528ea3012a047c2a784370f921f0437f83b504163ae41fa8eac8c83377475e91b71d6a0f546e48ec3001218348598eaf0f9e4dec4188ddb0c821b149848eb09bbb042c21284f10aae3774248808c9bbb014c8dd4dc988ba11642288dd51b773af48db8eb49b73025475280991d72025c7568d410012184c7618eab09d252c495d8fed0b3657b26d8c3411d6136be3068eb51bb611548598dadab32190a13cc2db04f10fae27383ea9b570cf47584da9a3a23ada6d3c481011d366e04b94ea9b1709847604d7d82020b7c12f845d13ad35ce0f48ebe9ad3517c75c441f8c1e355420f4d6183c2076475f85a11d49355e75d860905a235549ab84cb099e133475b8ec31d7e278c7534d558006003485849e38c1207a427580710c463aac76082d104c2062433e84f301e63aec0858dd508ea35544f18eb89aab0264264935693c73b040858dd50c463aac13086090dde3acc6aa8eb513c649a41fc4d5587ba596a417cea3226a49b2004c00904d6099c6ea8ea926fa3a9a004c60d08b60b54265800908724d243e7400985aa18342658009108219da004c3d51d6a005400482d502023554181828d0c1a116c38b92c3105e01f412586431baa3aac2f48053270e3aa41478fed1d59355630682d509961e243ec86769aa73b0412e937b1d5135367c7974e9a9703cc69a938122292f3e36b8bce930b26147a74d49a0a638540b68fb09a7f09dc96b94669a6f34dc149828f1d9534de76382911f852b5e69b813d02862b5a69bca55028a288a697c5af2dfd2f3e36c86db18711ab689d8f94844308847cd84b71d75) (q (ReplayFast.packedGroup 6 0xc4011802902ba021c2268dd50c1244d42418ea71d763b048ab87291c56084a3a0c44f00ce3a8c06681190062008c0ee815d089a18240438dd5226a120c7538ebb1d8238ac39481c70427084c75586438c461a42109c2631aaa1c0a0e3c0671d46019406681190062190c17482e505ce0b8c7618eab1d663ab40ee809704264a9c3948ebb23c2120c760860f264a498c24287431baa44d40e346f98e824c92321c023005200dc320c27d01e516fe0338ea3005e35040ef81d71d7e3a9c75285bf026237b412b443190b63b0c311825684fb04447534213a5864fd4992412d9baa03561fc8ec080eb1d543d793210ea24b0c107827704920bec9d84067806201d4761812d0df2035403a8ec305e63aac03382ef1d5a007406e82e91d5e05c69af825f0c81019e06a80751d860bcc755806702563a9417a8eb305de3ab41ac82e91d5e3bc44eb80f1012a033408c80310eca4b0c3a78ed9254d04b606a80751d860bcc75582ef1d5a083c1748eaf1de20bd475980f102563a94097812d019a350430487531d6e3b041308edd0ed6092a03ac0d502e23abc17182e51d5a3aac13e876500ea18249558d531ae6375203ac27d0eca03540b88eaf05ca3aac033812b1d4a0b9c75982e31d5a0d64107812d06ee275c04a80cd0eee1cac2188eb70c32084c6a98dd500ea29c2218c0d501e200c4226427d82563a9406a81711d5e0b9c75982e31d5a0d641728eab041e275c07880cd023200c4956874f04fa06043268e8a82e305c46d88eaa82e3362c77881711d7e136c79d441f883e3b020b8cef1019a00c400e802f1e7e133c26c84d50eee3aec75b8eb90c1250440b88e1f089e3ad46ea8ec107f210c438d878f10620c0c8b186429e7f3bc479dcddb13ae04ac7528095019a035407880311e763adc30c87029e7711348f08609089e4d5a4ebc0d501e203740958ea5019a008c01480c501a2076c0ec8ebf1d4e3acc7c1804b22ae0bc47618dd51d5e3aac12f8d3f1d6e275c6be844f2dda3aea69fc0371a7e3b02798ceb90c122292791c589095936ee6dd8ec081ab0354759833f1d613b760ec80cd023200c41ac8d9b1db306042688e8b8b1212b475c4dbb806e09841318eaf1c86375206ac12b1d4a04b406a9327070e00bc6fd8dba8df3365475b40d58df21f7c0958ea503b236c47558067012a04bc09680cd1a82035474584cb09923adc75c875311493a2e37c812b1d4a076404a80cd1b623aac03387df01aa00a40118037098e389e73980f28fbf008c014803701ea1ca407984e31d751be60958ea503b20e1c0968119004600a401780371d861be407a872901e63aec26f84e109ba3adc75f8eb90b16389c3ef84a31bf63ab2713c7291d76138475f84dd1d72162c940817d033e47947534e0f8c1e3b023bbc4d909aa3a2a37ccec302563a940ec83871b623aac0338095025a033408c8031005e37ec756820f06b21ddc13e864d1d72383c06a9281030216248e786f89c1f00c426384a68eef025406681190eee4ab4940872b0302136426a85891d6e47e475c4dfb8516520c1424ded8c421ada6dcc3570515033e0178256819b03340678ec305c20fd20b1c16323be05fa1b1c45d1bda3752067c0cd059a00bc067828b1d5a0b641fa40cf80520b3401180cd006200740178d412c56033c12b82df8c3e1ada067c2cd005e04cc06742d78dde3afa069d4831fda0dda067c3a5290e5702066c2cd004600a401780371d560b4416b8eaf1d5a03347498284819b3aac16b8ead059a00bc14582df1d8613a475c84ed1d6e0f642778ebf004637ec75d82d71d5a0b4475782dd1d66034c06780cd023200c400e802906ae58ac1b583631d4a456c3a892a3240a3aa41048701007a37546f68db89bf70b7c761803709c6389a6f5c1df03b6383a6eec1671d45248e16f854f0c323b6242dc4cf09b2135475d8eb71d72028442d48a188ea3b02437c4cf05c24a9a419ceb303ba3a8c0ec8dfa843f00dc0b3402584be009209cce43092500de09c8dd5006e113c4378eb701de036c4914139806e228475d886f1d6e03bc23984691e463af201bc8a11d7600dc4378eb7099220ca01bcea711423aec3948139043e3aac0ea803703c6079c6ea8ea51d66025416e93571ae7098c760472981fe376a09ccddb0c1221bc75b88a11d76087c755806703aa03bc6b98139088e40841ee8eb9013244ec3944d73843e35cc75541398c12087c7558ddd1d7a37ac76082630272000c79f4ddd90de3adc10f8eab03aa11fc7608eb504c600fc21980991e6136be22882be90df3b7475388a11d76132c10f8eab006e078c0f481e71baa3a9475f8eb301fe153c43748a19bb63b0445080fd1d5e37743438ec291433cec10f8eab04c607546d78eb70c26118c4508d7385ba35cc7594f41a4d602026d7c21f1d56098c79d81d51b5e3ae404c8f411bba3b0c6b98eb305ba1c0c30491809e471cfc75a4139843e3aac1318f231d7e11dc09c4f419b5e3ae404c821f1d56098c7918ebf1e76113c2418ebd1bd604e604087130e2e1cec9278eb303e207b47518ea50a8a440409c4daf843e3aac1318f3b03aa4744227848308fa3ad401f841f1d863cfc1688dae9e7f37ac10f8eab00ce075494180951d4a07ac417441f84c60b7c20f4f3da53e0a2a79dc0ef1e463afc26b84d31d6e3ae41f284a69e63) (ReplayFast.packedGroup 6 0x9ac778803700123b0c2748eb9268a1f3c3c78ea704060ebc47283091d5a0a347f6424d83163aba10fc64d04f107ee01f81fa842711746ef41fb88d207ea108c24d007a3a620d9c4630d11062e01b8eb1266a3a9a0c0c053237105ee265845127b905c67578ef109da13947618eb904ae085410e8ea91d5a099c89340cf83be078476340cd85a21c5c9618740819313c412f8ef11aad01de75181dd105d01d6244850280cf003c10f404b88c642ca011c03700de06cc75687130fb2062407982f31d8613544f0400f8062032475b80751d4a003c26384d709a2084475f400f819e3aac0078ebf01923adc01b80231de201dc75780f105d20b8c2e38ec31d5a186499294db0301008e0648eb700ce3a8c0678eab001e3afc03a8ea5004600a406681dd1d4e3acc02586ef1baa3b0c0b884f31d7635f475791c7077e51c20b8c0dd01e247041ce818b28f103360648eb7019e3aac0078ebf02e2084c761817b09de36b406680cf1d5600a46dd8702842705c40678eab001e3afc03a8ea501923adc0338ea300ca0334011861905ae4a9c38192a32586362c1288eaf002a08249c784391d523aec22e937b1ba905c60078ebf00ea3a9401880f102e20264108c2131d7105c61088eaf01ba033c75580671d460194066801d254e4b0c1278ec305de05c4756424f81923adc06686191b16093a108c0cf1d56032475b80671d46019406682e905c63b0c7568619012e497c99240cf801e3afc06782eb1d5a0bcc7618097019a0b947578ef100ce3a8c03282f11d66077439987e1030203c401b85c6830301d475280c91d6e16242d084a31d71033e0c0821101923adc0338ea30232021c6ea845d019e182421e87cd23ba51641fa41818422003c75f80751d4a032475b80671d460334017838d02b6021c6ea8ea706c63ae40c08874871b376c0338ea3001e3afc03b80cd02320b5c94581dd07e90d8e2738a9e85af003c75f80751d4a00c404c8eb904db139c109c5a1095908460078ebf004600a475d84f31d4d01de0118029006e03d439480f309c23aea007c0771d56003c17880671d46077c0648eb70a9e01d475280cd0232084496080971ca63ab2108c02f071a06063048256801f3acc0648eb70232019c75180eb0e8a1f4494780771d56077c2a78065019a06049608e39001d060603a8ea5026635047788eaf05ca257c304838c80ef01dc75780c91d6e060476186190422019c75181df0a9e033408c838d1db64b02108c0c91d6e019c751811905c63ab437c80ea830301dc75780671d46077c0648eb70a9e033408c82e90fbe4b040bdc0751d4a00c4017809701323ab40bd8eb880ef376c77880671d46077c0648eb70a9e033412f8dad00ed05ee274828b032612b203bc851113a10fa03ac07500ee3b0c0118029006e0ba43ef864100ee3b0c0338ea303ae02540648eb700ca033426384e909de138c3998eb91d7e3aec3e883d90a9e0d8c21b40759d5e01d40648eb7004600a401b83f31d5e05ec7598ef100ee3b0c0338ea303ae02540648eb7019a0464960854f05ad05ee03a8ef1005e060438c817b1b723ab20c0c0c91d6e008c014803707e501d677880771d86084c75580671d46075c0648eb7019a046401880f105ea0bbc7598ead06b201d476c871880ef06047578ef100ed060610880f101923adc1098eab00ce3a8c0eb8119006e0b8c1738ead1d66083c1ac892310da3afc3b2874f0e42060203bc0c91d6e13640338ea303ae033404a80650e661f4496a926304263aac30c811925221c0c1288d8b002a082475784391d52113c03b93af1ba908460648eb709b2084c755861900ce05d475181d7012a01940668119004600a401b8d43064e04d4282838d25aa1ccc94892c10e06498c3e8854f0aa6362c1288ebf1d5e0054104821126e610e43b78ebb00ee116c136438d81923adc0338ea30232008c014803701ea1ca40798ebb09c2137475f842b1d71084e0178213071a3bc47018eae871b0e341c882eb05e23ab438c8eb28723084c067438d81923adc0118029006e13642658ec31d760bcc9668ea6842736ac109417b80ce3a8c04a81d70232033403292d50f5e1cac3a7838d072205ea38cc0671d4602540eb8119019a019496a87af0e561d3ca0b93b10723067c1d781ff1d4d084e759817501923adc0338023005200dc10982f307220fce26384cb1c4d0e4603380c902ea084c17987df1d46075c04a8065019a4b543d7933707223ab41ab94b084270fcc31286b10269071e01f81fb1ad103260338ea300ca033408c80310192131c27584e509be3afc75c8ebb03be0264394873325821fbc2a28ebd038e1124227847f1a663ad20e3c0c909d63afc0338ea3098e077c26f8ebb0e5203342728eb90132019496a881309da3b0c3048676819300c48f08067089e084c8ee8719010e37540648eab038e3abc3aa913508fe035606a8eb48eab3bc44b68ec08863120c23e91351d824a6c75a41c7805e00dc0e382e5086103260438dd50426477438c874324c6113c06687410eaa3abc06481c68eab113c0668d730b7e01f23a0c25f004a16fe00382488427019c75187411d66084c06881d7038e3a9c7528eaf009604c40998dd50b7e3aac12f80cd0062350422686090ea6093c761876d108a19da2dfc2f10b7d084e3a08eb3089e019c75180cd0232))) (q (ReplayFast.packedGroup 6 0x53ec38992c3000e0204125844f085e18242258eb6804b019c751800501ea021c6ea80cb24d9002e00280df01ba035c6dd40098e7e3ada001ceb3000a00247558025006e3ad4739800f012e3ab410e80991d72001406c870b1d520254752800b0006019c75181dd01ea037c0438dd509e2062c757811700e244d403b87130e761cfc75b80eb06c63afa03bc0871baa099400280f5114201f2038c15d24d6247201bc005006e09f47574037804a026475c80971d5a001407a80871baa00dc38d878f1d8209ac181828d1e1d00de043812c804b019c75181dd000a03d40438dd500c6207438980270316009406a8eae804f39cc002402580ce3a8c0ee80871baa001407a80d901ae003c6a0818b1d5e3ac419c80231d5200f413288a10865008e10a8e148013019c7518eb303ba001407a80871baa00246b994c88013019c7518eb303ba001407a80df010e375489a8ea7225e0444757825f00463ad439f8eb708ba0024001800d27ca0092011c03f019211a42198713001a4f82002c0231d6e009c00284eb1bd63afa002c02700463adc03880051d5609340438dd5006e019c75181dd1d663a9c8818ead26d221ca013c0771d76009c0118eb7049a001475582d1010e375412f8ef1019a3ad401f84690866355404c8f30819b056c756809f004e008c75b8071049a001475582d1010e375412f8ef100c600dc1ee80cd254e026475c84e501e60bbc76181630c1235540b8c44f23a1058e0028eab1c1e1652066c0231d6e03348f080cd00463adc2728eb901321124304816282b7009c12680051d56021c6ea825f1de2472a066c0871baa09340028eab089e0332064c03f08d2377a03bc02700463adc038824d000a3aac16880871baa097c7788063006e137c03b8ec1031203cc1778ead012e03249538d9b0e2e18241fc91af1d69032603b80231d6e01c426f80371d82062407982f5106501de06480231d6e05c403b8eb91d86008c75b84df006e01c406481b302b6440c756864d000a3aac013824d05a2021c6ea825f0ce64aaa0d9c0771d7202640b180231d6e03240b8c609134d058e013824d000a3aac16880871baa097c778870282b73acc0f08ebf2496368a064cec3004e09340028eab05a2021c6ea844f019a3b04420860f0ced01de00280231d6e093476180771d66009c75580871baa3bc4064844f083e35848fc40c9804636a203bc0231d6e137c01380871baa09340028eab04be34fa013c0231d6e01c412680051d560b440438dd504be3bc401b84c700ce009c03b91351d66440c75680c91d76056c0b18ec3235e3ad401f80790e263b0493c860f255503260648ebf049a001475582d11de2021c6ea825f00ce009c03b8eb300463adc03884cf09923b0c75c80a11f05058e01b80231d6e01c40ad8ec309aa3ae4263824d000a3aac1688ef1010e375412f8067004e01dc75991031d5a182495591d124f21c4c218415b81923afc12680051d560b4477880871baa097c033802700ee3acc0118eb700e239247c140c9849a001475582d11de2021c6ea825f00ce009c03b8eb300463adc0388037099a136c2698ebb1d863ae417a9294804f008c75b8071006e3bbc76180271d7e13342698ebb1d72120c94a867d2041009e7778ec301a2008c75b824d1de2522c75a80271d76120c75389e32301009e0438dd501a2008c75b824d000a3aac26484691d7203244524023801e00dc01380d10045033e007803702b63772013c0051d5636b40438dd5049a097c1688ef103663b02011c167049a001475582d1010e375412f8ef11d62009c3048ec103661f2c26b8eb91d7e3a9c0118ebb23860d8c2cb894b03a246c2013c24d000a3aac16880871baa097c77880271d86186426c85950e05009e0118ebb049a001475582d1010e375412f8ef1006e3b04271861308c616543e591db1d723afc75380271d5a4aac93c871301020fe489a80751d69009e4f780272cb5008e12680051d560b440438dd504be3bc422e84cb1b5a1a22004c063254e10cc96185be800b0014179824d2b12001412680871baa00240b182cd05e63b0c1758ead05e23acc0118ef1006e033c0b88789060e3a9c1d792bc82e31f6433a40cf859a0bcc76182eb1d5a0bc47598023010e375477884d909aa136c75b8eb91d7e11f47608eb507f21c4c38d878f060e3a9c1d7902b033e50541b18ea48047021c6ea8ef1089e025c031864d1d72241c75a803f00fa1c4c75883411d46077440e84d92a923ada004c00505d63ab41798ec3049a3bc40438dd51d8209ac0048ea922323b4c326878d1d721c5c48383f91d69002612680051d82021c6ea826b059a03c40378ef1001e0854004870b1d6a0fe438d878f06060a3492884a68013085412680871baa09ac00282eb1d5a0bcc76180f101c601bc0078eb90c9a008c1fc8eb500be00d41ee8eb708c62daa002c06f006e001475d92951d72033c0048eb682c709ac76040cf800a3aec037803709be033a004c0051d7601bc01b80091d7e1384067ce4901e500260028ebb00de3b0412680871baa00dc0c480f309c63b0c30682d51bd61f2a002c06f049a0bdc0438dd5006e3b040c4826b08ea03cc12781711d6e002476184ef09d23afc75c80cf1c22153c0b1817f000a1f4438e8212849f3b0412684f105ee093c3218eb6849f18240438dd5049a) (q (ReplayFast.packedGroup 6 0x488c0ca4de7863a08cc6a14c578d660c9cb324adfaaf22b7a574cc572af22ba26eecae3028a30aa3aac3550ea9376e57b9571197137560ba8f7a89731abc35a8f3c85ff198c32f865b002212e42588f071e3e379c7808ef705ba0bfa6e4c6b30d6a4a7cb9c4dbb8d66189c1a186f29b73066c2d44db18a1615544ff406f8b6e13e40374daf8cbe3f423e7c1130f9d0c0e193830291f7116c47d4dad870258426d5c65d2e5d36a626796a89a7f00bc69f4d9b870253ca575caeb2495362e12f926093c7134482846ab8906278a21cc6ab087135f62658dae9ae70abc91b490f81ee243a448c313112135a60709022939700e44e5432d82d60cb214ec54305392a7e3348a9e928b16b478a48ef891e2512404c09311dd06760f5819c8e0f0424383406b80d620226b0c6692e11355e2288dfe9aab0c9cb7a4d538cd25cc26a1c6592d15350632f96769a7f00748ec4d3786fe5d2a67fc65d2d193356330946c95d75264b524adbad5e58b2551c5b12a692a7e1bf970c95270de49124a33864a577a4f5c5af2b0127a631c953893c7137c99c49e1820a1c1a4ebc47d2811270e082950282c716840b1496d80b648e24acc14f02a2017481249578522255a4a5c05907be1072491c45514651cc60f0873088731acc21c491d829a052c87248e58c5a32ea450c5050d62595c29047d78fae461a44ec6691f5d220635a95d10b3e402243ac8810b9521ce1bc975e90db095c96785e10c01216e18b88518cce4102422c67927a121062e191149067126494c8496905f4dacad892f2844f094c11348138a1648f23f0c1792cd11f7e09f87108fb31aeca6247cf89c6003a3e5c62f0bae197c8eb89968f8b573c9f840d986fe03623c6c6b506460c940ca973e8beb55749578856866717d49fe83328f1319643308bbc8eef02948cc82a481d30df4074476f8bca0a2a3b6c2cb05820dec4dd476ba08a1a4a2f9c5f31a6e3b22199c31d06651d9692586790da60cf4313475586960d34178895e87970f2c37a4741a4925baa39cc2330d491ca61bc8f868e43011420187c501511a9642586df104e1e6c35247198cc208d497d46a58d4a17d2385c0270c4d1c0e2b194fe8df3156403b46898b62074c0e4837d2e7919de28386c10e2119d63598327064a50e4a6a4673827a050c575464d8496179c90d94608c8718b435f92b887970f2c1e48e330de5066e0ca819b03de168a320ce7b096639e230ccecd1fb514a6294855316e917ce0518d371f820a5c7e545bf81460a447ee4597843647822a9d2c70a520fec5b34529a2ba4b1a276c9c3028a04f455144d384d217bc03f94d1080d056608e815884ef073c02a81cc841f083ca128276898f035c0708200898320f434e85f280e30dfc03844ad9e6e491a251ceed096e4192225c1e3032d10e610d8448886304f40d2442d83fe414a215c6630cbe2f9a20fccd70cc62fb21fac66928790fce0fa924a8723197c32c8cd4871b256481a8e2304b6410a183c3992d090c0e9008b09072604ac973835085d719a4189869285af10043b942b18d3a467a127c6c10d7e27a467f89eb049e5d5c67e424f8d82093c69286591a010ab609e91d484fb54041b742518cd21a4a127c6c1170d093609f8f28849700c4010814e836715dc0d942498ada41f2104c0a109ce46320e3c5b720b1001e0038f131df60a3c78541b38aca15bc675418b83c6392a096c12d154e1564558416383de5a0a0adcf8b02b63cd40b78dfc82b705b40b58dee825b15b4a4040eb952615b454e40d986260f2206ad03d069501be32d849d098227fa011c06f0045033e18e8659046a3fdc139946d03420cca066c145294214a2065c6632af503263358604810f1ce40a440818f26561496840798aba01de28384010a4101c63348e1280cf46b49bd8692806f0df435e8ada804f1acc1a44025a07a5702007c2f523910036035848d2db5002e1c083cc8013013c2164007800e43e414990a4800f0a5c1489098800b016478440039d4e00140888eaf00060b4c75982d11b563aaa001c00504fa000c01384f1000a03640438e2b022d000e0038eab1b56000a003c00b000e3aa410493e5000e3aa40438dd5007a002c033800501ea037c03c91351d4e44bc064821300123ad2003c00b000a03640438dd5001e0094753912f001a1c4c0648eb5000e1db496192630fa200dc04b80991d5a432c75c4037810e375400280671d463a9c89780c91d6a44d407a8063254e51940678ebf29163adc22e93cb0425001e0058005010e3754753912f001a1c4c0648eb500be09240438dd501923ad400280d901ae003c1038007006a084c1ee8eb6801b000c0438dd500ce3a8c753800b000a03d4031800f1a8249e4006881d03ae09249af8ea5040e3ab48fe9089055a06c415886ec801b0034124402583163abc005800300ce3a8c00280871baa009401b81df1d7e3a9c89780770e2649e40388eb71afa1bbc7614071800a019c7518ea7225e077c75f81d71d4a002c06f80d901ae021c6ea800f00e202040e38eb48103017c1ee8035040e092c304929880e300140338ea31d4e44bc0ef8ebf010e3754234847300e23ad203bc00500ce3a8c753912f03be3afc07a80871baa542c0408eb51b9211cc75b8071a9163af201bc18b1d5e002c0338ea3000a03d406f80871baa018c40e92a72506) (ReplayFast.packedGroup 6 0x15f44978dbc938f0ca465c8c8f196e196ca178ca48c2b18543308329107a4c8c7f48825046a147230ac329179a2efc30a8bc2925f524419489c70802322c18e892f285d1bf609e86fc978302142d34b65992a1be46554a119422303c6038c090652197c20092290aae4c8c2838c0a9423303c60a8c09180e5be46d7863b167d24be2f885eb1f7d239614589bb05da1bca405c661125d1f563ea949a86b70d6c6038c8f19262d7c32c860a8fab3b4c415460b865220f490f8e0686b70d6c64c8c9b193e182c3ea849d1dba1bc21adc01706b6202c20088e5142226ac6588b65195e48a4baa924b0aae19a41c38bc5178214843538ff897831fdc413957e96cb2844658840116ca18c48464a118802197c7a849a5820e073a472cc0d1eb2304a405ccad0a12202ca2485b5234e32da405ccad0a1232d465b85db10161f54378480b893a196c194945486b70d6c6448c8f192a324c32c8f471cea18ec5af46c784522242305c50b192d159e31d862d16d10d6e194835b195a3264659865f107a1fd403c8ca286b73d5c7ad865f06b6327c4d28ca1093a17647d4827317823d743348aeb19390d6e1ad94490b6a1424200865f0652159c24e86c70b1e26d44058aeb106a19a47688bcc8acf32fc2b395ac86b714241948a1111ca32fc65e85d9093a197c7d4953b11920d6c30591a29dbb19b4a9d48e58cbe0ca436388e49423100432f8f61142259bc76e4f618652442c65d4edd893a3b727aec32922a13d6e7ab8329193632e42848cb70cb6127446491a70b6a512465a86bf0bb64ffca874df9802e37e27abcc0f182a303460484010cbe3d5cad64f59893a100428492290aae27743fb87f1106a48b4b5e966f0b1d3d1e3608c8a8d8f176424e850908024c8c84688c928e61b1c9ff4daf9b5e544a73ac3291e8e39d27a8d5532b593d1e2ae8c8a9b0b1afc96e4afb818250dc02a853e86530ca436b8c9f0d4232a4ac68a8e95470df4a5249c7994258a465c43298dae2a3c7ac83291fbe155c2d68f5b1e8e2a8c09e8afb06fa0634b6989c686530ca42ab813715473d6c36b86a11ea2314a194c0171eb216b428786bd1e8e14ec02e8d8506fa06349bf8aa306524a726c2cf5b03fe1b5c5478ca90aca361270fc2d72a4201da572ce1f15c93d6e91f86d7197e3d6c2da86d7195257941904f5baaae3d1a7acc6d70db232c27abcc0b0aba30227a8cea706613d362c28fde9e8f1b6c36b8c129e8748ec2e94f418db2469279fc2530c4d378676581668c8319046f047118d2a1a7c3884f0f8cbe3c3a79dc65b27bd3cde1cd83509e6b16b47db4f318cd63eba78fc1cd2066072278ac38305853c4e32d92dc9e1f1b6441e4f0b818a01ea723c5372db124d61328e46819f2084415879d0f0e1e6c06741eb857204ac0f5960886db1adc1b689349d9316dc7644f099fa60f2a783cf071e12347431e8cbc9e1318dc3188cb89e0f2db45ce862f174123ee47d8e9b2ee645ea780ccb71ff22f1a77dc2ed097123ee90988fb1d113bde973944c9de3556419886a10d4e54422a0c5b10a813bbe35e81290a6225b2776c5e1042a1802774c4b310a53b76a21901f2d793b6e77481a11eb13b6604e94dc9daf035c0444ed38f0e36aa767c28f1de523ce22a88f29d9b45cc8be845123053b2628587e082f712ec022845107aa05ec8a084049d8f024c04c8ed6887b136421e44a3894641da096c1b30259101e28f8049080d3b0e35b88cf8a2e145401a46199d9a18647648ece80cf01448dc80dd24fe019c10a8ec30c3e233a761cec300a246e406e8ec724fd3b2625d8fe49d8701448dc80dd24fe019c10a8621119d019e76185fd00cd3b1e10a91f504853b0e02893889b9b4acc6e686049d83015c1214ebf8cbe3a3a75ec53702a13aee0b68f4102bd3ae60a2913284fb09f41bb4e2f813e38ba75bd30f0d913ad61bc836e9d674c6c1a84eb1a0f6172483f48b7916e000a757c6f31c661bd2755ceab03913ab60e481d30b5e5c6a755d47f0339387e544856515212bc63358e1f2bea50e2572ca89156215d46554997ad562fcc32e8d1e8ab708cc70386312bcd11e61258e5e8033156c905801908f102061c1837b15ca2c540408b0f294628da40cc62f0bae265a3eac5b5234d11ee3188d4281030e0c1bd8ae50db62c1c0408b1f0cbe1b7c3cd8e0715a902061c18b0706f62b9418e86db162a1bac372808116461b0c75587bb0f361e9c23d86b10baa1acc592865b2346142c58c83ed02ea0ae4ba783870de61d041a8447b87060204591837f15e20dec5728b152ee22b5457e86370ac210bc27c92d1076e5b9413288190faa11ea755c383160e0dec57286db0dbe196c592408187060dec5728b150dd25d8457e8561160e020440b95d51d5316d4a244ea78f2639e2752c13d2ea13a8e0f781988e8f04f496987471d3315d4aed4e8b95ce04f453b4e79902e1ed4739ce7307652be657c8635159139ce03085cc817302e41d94e5386aa414a56ecadd027a2992725c7070ed9392604d82c09c57095c97382e50581387e70f85fe9c4f00c401081549c3f3c7411d86069c2357d4b324e0f82f25a7c9694e03834a1d6c3ab921f245a3e226ffc1452bd657ea6fecdfd027a418a6fecaa7028a28da6f7c6db28d5093609e824d0d4e47526f4cf5f1bd209ac7a64deb9ebe5db47de493d927a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a2e1a1924a8a5314a436294490b0a1af4362818906aa2a24216891d1f6e189248ec5b10d62247429e40d58646513406a80d28bc718ac31384eb0bc5160e1618ec1058d14a636294910b0610643628355226e14a431d863f1516593c64d4a01940214f25e3cbd910752e9e4b6853e96c719ec221862a967f40f493a47c58a1e1f12595c4df0b2d2bde0fa80f28eef510427793d08e17198c3bb42e985ce0ba43854a93a07a0d42532c2530c5124ce69f80348f8b1af43e2480ba2be0ec23efc6d7187d1f562b887de86bf1b9c346433386be48fc199447988f2596a183c30706b70e64ae88927238207bc3968a9286670d7c1ad8333074e0e94aab924b0c160c8c1d286bd2d2e143cae2921b02ce18564af83508c170c8c0f981ef01a60d4223dd51b06a10cce1ad835f0c16143c19986bd108216b430a880b0faa11ea405c679249636ec369833d14c91f564058af716561f543188bc9197608d4b4982fb0f0236aa3eac93304620bec3ea882f19752cae4058b2b16d60c7411a82730f2a5a4c1c388390de619b4b484af7967e2e9c4178c108c170d7c30a833316c6182c23dcbf918a22d3cadd8c53063a11ea305c80b0c162bda5b1c6792892492c1f986d3067a5a642e3460b9016182c51f8b630aca3ca257bc329167e567c5d34add8cc2567a532c5970c5524ce6f38bca8c2b0ccc6278c0f178e2d9c17d83b70f6a1e4cb7b433386b619a444e893314222994194833315ba08cc30a92ec95bb0ca45af8a3f16c6197c7bd4a6597f22cfc56e8a65181608cc2b28ea706692846a248e3d15d50cce6288b4f188e3a2c2eb86310466197c199493386b622746278c0f15ee3294545813d0aca3e3a1afc35b0d7a2844647835e8efb587c1b0ca9307320de4a208cad27a10d7e1af893315fa32d45e68c1519720d6c64a8eef197e0c7405286610bb209cc15187a10efa0d843d8817502f21954659849b277d24ce65a8a1127a2468449947a18bb219843d087a3104a1e0c41a85f719aa12dc32a4cb586be305465c8a1106b60ca4038889d19662bf464a865f1d9232aa1afca1106b61af41af8c8f86f20e64647961f28824f449008cad9f662c22647cc8914210d7e1af861514220ca4a2085b510d2206c57285cc92674f44340867f07360d6c35e85b107021de400581f70f563b7411f8189000e24ca644d3d10d020e6ca20866926aa1cb43b5c4f30ed50d7e644835e91b31af490b435f981e28441af8af715163e2446c435f86be2f1c18e835b065216c465b8c8f04e63a3c7808175070e492c65a86bf2a1e176c24d849d23465974656435f863a0d6c19480710cd20dfc189889d195a2bdc0bc88671d1e1e74137835f11220b1c1c393f3020a0f32508ca111f362a427dbc4eb0b2d32266448c8e9f6316d42a543218ac60c827d4c329285e329a7cdca1115163e6c32f8a849f37349451f4f958c6a32d2729c5b52aad2846508819f03fe2b942c28e529f1f3a9c9694f8b84e65a42573c66d14531bcc1c392b69423284457b8ae714520ca47c785d094230d6c44e8a1110163e2c5e34a1195ca0d6c7ca889d065220ec42b8a111e523152508d19314213e5619485d1189d3e3e32f8af29f17198c647482190421ec4b484a2995fa15dc5144f89aa6632e27c1c9bb058d39460fc81f7238238bc0c68e5099ff0c7467f4e8da00a3e0a6f2c3bf1d5d19063208e8d095e12ec6f24f839f061bd27c3c6f52c5e1bca7c1c9452e353df61f885409ef715942e84f2986521742777c235179906161cc8e6b06f23b740fb872d0309154e0a2959086b70d6c2a98df18732492c497c39906462c24a20830325ce3aca493c3991be257422a9c9270aae48a42a9892e98931b0496e49278aa6312464d89271cf1302608380be938f0b4ca8349278652249a2a9c9c72aa63bbc79483290c2a20f441d88250fea205c2a98f6f18125c9ca244f6f8c6255822a9cac916be154c7f34f298652329464791f10a0e32247944eefac3e0d6a00bc0171ddd38be00b8e2e9db3005c76c4f09802e3c22761c0171d85233e00b88ce92db005c4b64eaf802e3aba578c01715e1384600b8e1098af005c62b491d802e24723c6c0170f191f3e00b87ce8797005c1e5476b802e1daa33ac0170ce9082600b82089ed3005c8724005802e001270ac0171c29003e00b800e9a97005c6a5430b802e0c2a7b3c0172df53c7600b8f1c9333005c4cc4f65802e5d5a7b0c0171fa91cde00b873693df005c4f74f5d802e58fa7adc0171fa53d5e00b92cc8a93005c2a44d35802e34d2719c0171c650e5e00b83969ea3005cb6d4f47802e5bba76ec0172d393b4e00b962a9da3005cb1a4e93802e50e273ac017287d381e00b935a9bb7005c8e34cbd802e455a651c0171d251eae00b87aa89e7005c2794c9f802e446a64ec01726e5326600b921c81e7005c0794035802e00d25b2c017231d271ea4889c71932322c32f840116c9326619485071932325430a942e99335244194954a992f19a45754c898cb632da190c5b706410d6eac9835a94235a9c5e1435b86b624be64d8c890cbe3284194942f192d0d6e508835b1bb652444978b650cbe3254ab88af296cb0ca441e93230fea1a646da8b649813324437c8ca68c2b197c32c8c9286b728444e3835b292224bc30a435b86b628444e385af0cd20e0c37684192922) (ReplayFast.packedGroup 6 0x199c35d81891a5a16c41aa8ba700464c7a128c18700d6199cba086c50b0a2a24647866716c219fc0c48f65073651048f48cde818301ac0c386bb0d8a062430186672e422d8465c86b10d66178433f96eb018222743aa816504a2328c72540c1830e01ac301866719721b1435d97210d661ac42f08b612dd61d540b28123207a19fcb23841707e25d040c4858515123f7c7a88b9f0b8e030457c944106aa3c6251fc6bb0bf638f233dc5ad0cf617ec5d3480b8db61b5c5d7478d87061f623b6cd9520221bc231fd2e71f2914661148e90847b1d8c928823d0a32474a185ceb3288104e60c48f650d76199c5b0867f2cf23e6c37a878d147e07cc9b68b6302722142035c1870cce2d8433f8f9b03123d9431f822900d6017c185876d147e0e1c1d688c90d26094417b8e431066155c4058fb71d2128fe35d85fb031219d435b8f9b1eca1bd43c6812f26351e3693f83508edb062433a866716c219fc7b28cad10e90c2e31f806b00be061c2fd866716c219fc0c48f650d761b141f096431f8a08f418586f5075a412c19b8d3504a2043c99c857d1a9228fa185c06b030e1aec31f805f03123d941858fc52c8608f43338f29240e1db41918f9b09722d8433f81891a6a094465185c702122f44705878c8edb061c3338b610d8a0d54b6b406b830e199c5b0867f1f3606247b286bb0d8a535435985e12cf23ca403588750eda0eb446481390d251db63b694d480d7061c31f866716c20c2c03586ef16ed2d860c486358d1637e4346406b8c7e06240c38f6516c25c4c185866707c22ddc1d686f11a6a44547cd83a5044a535421c86c50afa01ac3b182511946043c0848e85058e0e0cabc8af880d706240c38f6529aa10e42ef86b30d76474c65b806b04763a1465d86351f512dde0c481871eca53547cd86c50ed918d65e4865b0cc618d459c430b9f3606247b286670d761ddc1cd944107c2474c794830b1d4e1adc928832309720dfc06c872d06260b1c9b78d1a861706243598f01194a3acc0f987630616346c396463f8d8a061c0c48f651f365c8433385e11e5218fc359965310ea1db44648693075a03cc08681870cce594c0c48f650d8a313a43acf9b10b60e6ca20872f01e51db61aa8f008c7f061c0c48f652c8e5c4c33386c52e16481c02c8fbd1f5a06240c38f652e42178433386f30dea19fc2da81f30c7e32ec7d486630cb61db45e5463f8c7e18cc5bb887517153ea619495af1f513ef633381891eca5c842f08f290d661ac435d87549f6f425c426865b17793cde36d86d718091d5679b87549f370eacb5c4f89881e3e22708c66b1c213e5612b82e50585313e2c08832951715b454546038bba06243018417081e58146274f898bba105c6274cbb96be18d46484bc9997619745e44ba7ae821aec0c485ff0d622e9a725d5f51c96181a7bdc1891d263c742ff4f2984ae5bacaf04f018bc2095c0134eef8ac6309212ac67d04aa189a764c48100ce5252760cd950d153a9e3338e8ba9aa43d43004e3d8a561ada6f6d65b2aad36ee99492409a734fcc1634d1b878e479499c901496ef18fc31984f916ed337e0c48ca529aa017c7a38cad06a1329633386b319490d2e359834a973f18fc3198b9f17162e4c0378b76997306243038601082e3c7261ec6b3187932de35d81891e3a3854a6a4cb5ae565c8c3034a3f947e18d431f8a8c947f28fc3198a4a995b199c77696eb2ed608f2652c5e106a25bac967868c991f0d542164c3dace618025b3d76b05d61f3c06c434b869a2d9c1a54b7585ca257a5b3ceed2e052d2690d812892a3197c32c8cde8c771384345434788163d420c3c187068e159c0c48c8f074a555c37983a70b6a13bc3058b6304a218ec5a486351a3625445f74b4997362cd44a8c6d70cba50aa31dc62d0c762d9c5cf86d72855061e1a38187169218d461e89511a352d261a38b471736254636d89510cb650bc5ba4187868e18b431d8b49173e1b6c32c8186991f323c316863b0aee292a647c577191d090601980210481326e973927f05851f7e36d87de830f50bc0c34c8f949218d455d4b75971218d46824b678c5a18ec3308b3693d301b42738c5092a3336431a8b748c9b19344a841878d8a18b469c40ad83ee0e042d781870159159e4f4856713d23e545b340ad815a24ea628c50f0b5a311e6dc81250b512fe61c9872c868f21141a348c9875a0eac5b1467b8d7a143c35b461f82f223221a3c679068d14a601084a684a306246518250868f1b141aa85290cf60624a248c470d220bdc925838703ea0b9c6cb8c510c5618941a3861f0aae2bac1d286570dce19a4722971f021a171c24983ed0a6e05d4a5d8c8f29fe2fe42e08a6a991f215c430879f0f760ec4ba78a6298a31af422084430b8e143c2d68dbb094e37b42d4903d0699311e0c484ff0a02311c9254c4f8d7a2d947b34b6389fe14040794a8b8ac62df233dc5290d8a2a2c27f867b08862d8c31285810c3d2a2e6278a8b0d8a16040968c4f2892314412a818906aa19e43488ddb20a531463628c4f04aa512429481890a02311c07981f325f1313ea2486c50312492c0fa867915d636ec2e386270dce0fb481e90ac988f07d4608c3ab01e51db6651876c8c43516c249461f8c42187c24b954723fe1a421d0c3a1074603ca607c6e10d252fe65aa863b18e114a633c8dbb0a51)) (q (ReplayFast.packedGroup 6 0x11761948d3d1b8e11746e54fa98dd60b2a7cac1ef01e53e4e34a945c88f711eca414df5a5ce5982174c2e92c4e37d27b4c13909260cca124c24928d53d5e070809f01ae038c072944f23723d5a78bd34b1e2d0f6e04d893507b53d8e04f8f5692133c747614295852a24221edcef907b53d5e0c4809b1ead09266c282489ebb308c24e8c3a9d673acc37a4f57800e20441ed4f55ad6258ca312c6790c4930461d68c1082cb0eb40b283509ea749bc7a947cf9df224d43e74f53a6f60b1a7a4cab9093a2a727a0c4e309c21bda79fcecd149e15945c74ad595aa2dec0528b3a9e4f2d8c4194f1999ba344c24e8d1e97ab2f54258918890432084a4d4f17a3a642ba783cc2d0ab230ca5c4d42f17113ad61398ff9284225ca5b0ceb51a3d02d633480b48c4b1bc4379862503ea2d826abcb5916a2355c5a9454daad61532780d29f11c93326ab68cc8846308c4a9e4b998bb2176c5cc4a2f8aee28ba77dd52519ed3bbe2bb856314d53b76686855919f51c4603586db0dae1c446154ecd8aee158c5224b8595162e3c2ac8b849d8f04542814b779e3a2dda1afcd3519320d7a75acd210c622e8a74fc5b71e810ef61de91c10de93a768338d029d375b144194e7f9cfe347a4c5c98b1ea53a5e36d86d718893a1e27c8f42848f468412386f28827104c79a4199833239de0f681ef0de934be2e28d2e842739dc60d403d807a084a742c8b71ec524469a5891095771afc55d4d058d821afc68246418856334230cc2210c8205a430c45f38be605a46ec4e7f988209cc5f9451d90963fa499188270a3939f6010803301423b0c95d48dd91ba11d4a638e8691e723cc8b48e7d22e211648b648f39d9a23cc8b7845b22d539f6232845322f50fee73e83fb19ed27264e4941c87f70fec1ff8cdc9cfb0ff41ff8cc89cf7253c139897e9cdf16942d586e72ad139b636c86db1875221644289e70ab227e2734d3ed108d2f2e7d28bcb1d39399e052949c88e741ec22e906e87a311cc1e8847708d611c473d4e319d0a47aca7c8ec6935f18dc56a46ad9c4a26bc22b898b1c61088611086ad1f2538c67a984571ea911ce1e8847308da119474d44739cfe11cc8b847cfa8d62cea1e8ce3107a2119c2348e9c87a33a5c237918287930d7c1e887cf0791398633385e10c092d9e7348e6e95cb2d9ca6746459cc238ea309cae5151239b20b6d0d702da3f1a307ce671d3d10ce322843301ee3c5a306c60d0c1e184c8a2460da1a2183486e4e6fa27e45347374e61a1a2117486a4891912226ecbb54e31a2e645bc23a8e7c850b0c3c1dd82851d6924d649a8e611c62097c8514935a19224d48454b67a6aa2d9a768c0dd01da07f2153c2a72ca123ee01d8039000504e609c88fa9d8f47aca7140c181823b1a736c5750ac22ac2734ced11cda11647344ed188c253d2763ce71229e11748a14ea79b4646043784e9fa26e39bc22b913e869b5c0c1a6401987f600623ecc5af0fb13a3620b814d1e693a0e2898e8c9cef16dc60c4e4d8a1e29e41ef85a89c9742dc7b48f6698e71afc3608c729c7b12bc25d8f2689831b2c42b885910461302164c09f01360b22710c65d28d5382e3349404919b196c62e40b5919a328c05a80f286cf26ec1b386f29beb196c5d44dd58cb651aa6e4c5cd1baa06926d8cd2918b936be2d695ec94f3143cadf806c94a7197432d8a52945f158c5174173827a0cd41328172944f02343bd94452d0d19ce513867314f135860a6814b1e392ece32d8bb28c372ff41398bb4886b176c33784350c35182e217910685d3589c5d7418f8052063a172c2e505d10e8e1d1860a9aaf15b46d745678ace3c1a69fc6af1b91255e07b895685631a541584141842a05025eac56317a934e62f28f3e928f044c4a34d1b806234fa66fc0951d8d0d9e1b38efa997706fc29a8150997301a49ed4cb786d63eca3f0c6db0fc125ce36b8972895b1b6c2564cad87023b72269c03d09a50036029800c994b0dfc6b04c9381f6355a48cc463123121b6172886c85631b7415845bf85ee16fa0acc16f02b1050600f81408423096c1084c8f820a38822ddc0a30b753146b188f5c8ae33bbc2ae857114d527a68ba917f08ae3a7a0abcc51094e03bc0ab89e8989f01ac5e7946a80bb4d2c02e8420985f1adc9a585312ea52f2e0b48fee979316048a947d580d61b6c34a869f0dae2b8c61587d514e502b606d80ac977f16dc6d84397872e063a5d3c4112c8d087e26a821e83e307cc0f886f484ff19a4346418f86f600c400e8f5d1da209fc0c780f2875319a40c48ca31a6a1a321cfc62d15550dde06d839f03ee0fd400581ef0d0a1bda195c32b0752063c1bb4b9f9c4a184c5c5cf491c9a3fca5a5c6db0dae2d2a5bbce9329a91cc661f8c1d185e27fc61a44db89b61cc23c4c7892b4631fa5b0c4430b8d2be65b186908eab4fac5ef865d19e919ee9948f568c0734e4161431998a23f7a0c3c187177e196c5e541878cba198c6494139863237d473b84671d050306b788e6d08c644f2035c06b030e04e4060425181da587209cc4110312199c7b28b610cea591cba08d952cf6232409c40c180d6061c35d86c503120304301866b2bea08ecba0867b1e8e00d45b286b7113a3ca42fd875502463cd4128467b8bba0624ba085ff2c06094c7c446038182061c333806b0d8a1d8cb39867b04a2) (q (ReplayFast.packedGroup 6 0x1a643608b8d168a2b3430f8b8683ef01ac32f8d25098210041e181f68f1701ac0fb44c189821a5c34a93508e23029424e8f2a8cef08d46a343679f461a5435094fc830b19fc0c2422384460d9a325c5ad1c9918fe2d68a78886b1b0c21a4165864e05920f5c5e503d518462778e5088f3139c23c44db85c2136a2c3c67f19590c2e1cd830a89a708d43d0440b864a315a16cc46f09a50036205800c84eb006c7ab41f7951651aa056c06b04ea0e041cd87771f3602b439681f7016902b6005806b04ea1ddc9e89441030a21141cd819f0d8a0ebc8d080ad0b0e1844656837703de07cc46c812d0b023fbcb73902722ce444c08f82d9262518465e78bd91a4a241411a89148b0f2f3c0058bd928d64b742bb8aba815b0e0405685af195a4f1ca1342758b0e2a7c1cd94410eee3e6c13a872c8b0f161c0058bd90c0b349477a8b3116721b5c62445878016161c4228bd90fbe2e245ec87df25ba1b7c34d86bf0f36581c5f74587a8824f4436283791612480465b86bd2a4e054455085811ac515a628587e08973155c7be44ab84665c52075c57701d50ef62b18577155d0bbe04e80a10b4d03261c094a4804f0e0c3ec400bac96009c00582ef077a0e0c25584112bb20322255c6c5025a002c03586c506aa2f221dec2ef174e591c177841507e2009c005806b2e425cd435886b309560ef42ab97210cce105479484b92e523d8c24590148973199cb2986b31f363c740b280f310a2043479343bdac3e0ef2255c6bb1a3616bcba48908879f47b471742ef95121b14005835500d60bba1dec6cf1702313a1b8c32315260dc2013c027079e0ef21e3c6c10d7e27c21dec3bd001601ac1e343bd804e0ef41e7cba715110ef603586cf10c21eec42f881b0cae009c00586bb0d8a2e9c7cd8585077a0efc1e7835504920a1425591490c9643f425c828b25ce17847d543dba3da34d21e7ce73059d0f1e0ff86c528d60d546bf43bf90c21eec42f881b1ce6317a1dec65b2dca39cc62943058b5a064c72642cfa12e2ecc5de424986f60e9477b95f6804f0c1435d82492e6a3e6c12b83bd078601ac16783bf004d0f0e36d86d718550efe2b18cc10cb633a2167c6bb04925cd47cd8257077a01ac16780270db61b5c6ee8710859f002c03582cf07771b3c42f886110361eec73943058ada0c1218cc6db0dae30c2182c6bb04925cd47cd8257077a01ac18c83050d821b2442b87f30ad251ac36d86d71bb90c166f7830486331aec12497351f36095c1de866b00d60c64367885710aa1fcc1dd86c10a0e48241f886050baa1bea1dec32306f60e94afc95572bda166423d43bb8776196cab88afe87773ecc589435f8cb6322a1a7c5070df50c6618286771bba196c56f43059f662b82167cae90cb62bbc7d98c6a849301ac3628581025a0b3c124830382a21b5c5868d64859f591416795a91f6628aa167c65b0cc656a452f4027a5ba1b0435f8b111b96339a005d64b00162e9c01341238d6235844fa4027859e009cb0f97351121009e16783810016009c1c9830507760efc9ca83810cce216cb2397350606071474981231d55009e18282cf00160e04333972110b6591cb9a80272c3e3ca435981c5078e0d444718eaa860b0b3c0cf800b00d61b142c0812d075e199c42d96472e6a3ca489490f1217207143088f2e859f0e6c0058ba7059e0bfe362812c859f0b3c2ee8e631d8a195c05987d51f590b3e00587772882199cb90885b2e6a3e6c3598f2906a207cc9b640278cce5c84b9a8f29004d002e544800a852b105c01a428586323f7c81283df02ad002e14283811f6e002c18982850016587c1cd83810cce592cb9a83171e520b3cb239721078e0714bad86b31d560d42142d64b05090a260948dcc850b002c1898289001601ac35d8667062e02341cd94410eee591cb90886d082e1acc2f0802706a20a141e3931123ee07cc1af85332e660a52177c58522a50a26b23964305120b3e1cd93d12dd60b3a144d2072c86002c1dd830f04ae0a22167c0272e410a2675986b32e41002eb25800a844f34f479a41eb864a089a059c32307262c249008fed03d60d42005c00b1a5a02cc335837f05860b2c1cd93d128821ddc1e682ef04eb07a43d540b380161b140598729073651043bb9397079e11e40f482750b8d02ce005806b0d761b1433394f706c20a247cd839b28821ddc17f83c304ea2f3c0cc85850b8e47b499481f3017e023477c82cf0166257c12b85311cc10bfe3bb839b0cce384c1de83cc859f3be43e7893505fe2cb2144c28723425b8213ac585063102ce13a97111445002e0598381001619ac165866b0d765cd45fc400b8166587c36285870cce5cd41448f9b0736510412b8dad001607a46a5808d07b502ce167866b06fe0b0c16580b306090b3e16797351f360e6ca20825706975b5498d834e859f0b3c1918379072648046fa8a92860b5cd46528ed105150c0e1a58600859f199c3628587075e5cd414482cf286e181a167c15100d63be456b80031ed63dfc7c2820b059e03e4182878b255a375c97a40b396120a04335830306f226b41c983230d7618fc23d8351121202cc8de872c9f7b0e6c1e54f978dae2e52064c5b1019235847cb4fb78b623faa5fcd36f17f13ece0a2939f28ee1b225fccbf919493eb6035946a9b9705147d14dc7821a0b2a69ec24b02ad) (ReplayFast.packedGroup 6 0x124c66083e929a92a963fd8abd0cce15ec5528aaf0aae1dd490447fb8b1e19e4560857b154a2abc2ab8a9b0bae387c3188a4c8b1f15ec55288bb155e155c7b087fb0b1e2a6a40ac57b154a22ec55785570a022a6c69a8f610ff6163e03b8abc896b15ec55283ad155e155c37a85b50b8a2adc36c8ce5096a163c65544b58db2141c27885cb102a1d9c54d8817096a5da2672c657285532aea9486928b1f1b6428387b50fe6201c41d92090b1e12d454d47fb8aae1bcc1c386f10b6a1fcc40b87fb0f76172c278869105ee52341d88a8099533c8c0be4af789c22bda09ac6b10d6604d2653c6691e29112628584488be717cc45bc8b71d09322e00f93989087025c421447388e6322c231845b1c39322e83484751c31312e2598f1a981757745e1cb9d045e2fca5dcc229001529e636f95b325b926b691892d28adf050c2b78e790fc31e4c3f989ac86bf0d7c625923f195601ac3f08ca70d7e51042da8a89241928ce32e972486bf0ca46548a3319560d7c2fc4a3399521f8465383290d7e01ac1af92dc935b0cc435395b693531974139945125a524fe17d87ce91f7215c11493f891230c8c6fa83708fc30ccc2ee87e1178619ac76295f50bfe08a411d8c8b1352224460597150cb632a2448c6bb1f120c8c7e247e1851a21da3e9c4f120ad1f3e1178dab27525bda33ec01b1dad152e11d8239006914ee47d807a88e711cc71142638cce3eea12fc26304be3a241308e4084bf09ac12f90e684c7448472e826321890b4626b82d08a6315845c7452d8cce547c253965b09d21bda288d54929aa177caaf8492898312bc69983d71e4912e6034809909a24a9a1a4c1d3039e0494456428fab7624fc1178bb884f33b24a1d400d80d60032129c05f00b25cc2006c89d0bd22f64006825304f21b5c26084b928d509e66928a7884a717a45ec87d2801b00341c081bd0d8a022e1aa9054801b052c0a686bd0bd21b1412985310fc214441aa800d1466090cab186092156022c69f8348811745548a584d521fe405c1058ef504f1003636285e904a614c428883550d7a05340a587e107e204dc2d8867d14661de479e8243001a42ac87f91171ce20a3c10580fd04ca349c9dd400d829a46e404580d7001914460a586bd0f9d094e2f486c50a5a094c056889d047d094e2d8853b0a22053435e83551122094c7888f508a5b17a433c854b0a5a16c4788452d829a14b40a586bd1c960c6c2ab8137248a1b3a2a5c54b01591f864d687e08f9f02b499f87ce850f587c1434ccb910e2fb2660cec1092532de1e8901d1c6132b6b0f971c98a7314c22a846f1c313296530827314e9317e02b9033276e43eca52491983e63782168c0fd05a224621b4c36921d5276e39d87c70a9e135c4ed852498bb597c8e94c5783ce07a437a421b84361db2595c3d1165638c2629d05d08c6385a627c6871bf13126a31955e95a318bc5684bf9a3da5bb2431c1d310c607425f7d26f1b8e02323d4c0dd0f5110b6309858508590c9e193922297930e6c1a59440943741b453049b5a1a2135c86c460b81ca00b42268189013e286c4fc89b50c162ede73d8a1e9767027c80b8a1e8e17159c003428195fa2f3417d870a83d70a040f54b898822048c2ff4b819db640025b2d7032dd61bca1b7d2e72e060dba588c6b119ca2d92431c1e31b2d11262db886287cf368c452844907ce168a574c5db10c52b9e32e831d04e63fe4a10865092e7176c4b948dd91ba4612570c43924a617fa56fc2572cbe257a569c3f127811a3e10a868e959b0decafc4249ad76092255dc79d15cd2a4e592814519f50b5e16b95210df12a2e1198a788a3b2eec2178bb687ff0ffc28e4a79846a2ce245bc003116e0a5c7bc4a239482100452149f1846a08cc51c49359bc2486c0b349158eee171ca204905adaa58f2209c14d0825238e36d86d714e5224635886b51f551f5e1fe87d71031033e11a80ce90db1eac16346a98a0e1b0c354451d8a3a1a7434f94290bed21466678b071846335c2db85688fc30c8c72544d384e6134c7fb468fadd64b3c3474349ae0e52c41a447d9874a513239bc09f1c910d1e1a387368fab12248a947cf8f4225b23dbd2d1175d1e86019950481d71b14075478b847e02b2118c66104611a661198ad28c3f574c3e946058eba06a22a5d76b047d033e067949a877f02b400583bf0c0a31740358ccb0ac6152c0308a188c0b18141df800b00d6187c36092dd0d421b5c58e93e91579187e00580ad077e181430f806b0d320ecc1c38d070dae4b749258d048c3f01ac6388c490dae31fa302c65b077e002c3028d07074a3ec437a460580160efc32d8c3f00d6341c58e831d0d8253f409e8abc877f18140fb83bf1a4a01ac260836707e204dc79a93cf0c3d1a663da87b71f2620ea30fc06b25ba1b045b843bf83ee02b432c8ccd0e06158c1df460583ee01ac30286d70cb24234a358d2506ce147c5b74605960a55c466345f1828a0cd42f8955483ef187c0fb83a50646197c03584c107e234941b381371e6a1814a4181750d3250bc6b68f968d33197c03584c107e20d9c09b8f350d321b6436b8d008d33197c03584c107e20d9c09b8f351a4a4b744338699245a2e348ca8b868c0b197c03586048c3f01ac32f8d25098210045c186d70f1507de0fb865f00d634941b384c1026e0fc479a8bcf25ba)))) (q (q (ReplayFast.packedGroup 6 0x402c08f816f21b213342dc90bd05c60aac143416f81f6024c01e948b21a2132c2dc90bd05c638bc10490dd21a60b849439122817740e402781e5058a2412027c03d002a433c0c08e3b009e02ae23a90da809f013c0cf8efd007a005486781811c7600e486180ab210e39649c992fd1bbd02ae027819f1dfa00f400a90cf030238ec01c90c301f6017c67387152562255c05390bd051a4c2a027d0db007a005486781811c76430c77e80fb20725b24027847519ce2b2438d871d0f1e1fbc8d890d9099a13f405281ff075e0c22027c44f218600548678efd012613c481c803d1c765b2401c804f236211fc4da81fd03aa079c21982d32199013e71d9039008b435c0b6816f262a3dc2021c0fb161602a200ac03d002a113c234808d1c75005677e84bb20720054021804f01c2506c0228d96809f40e410c84bb01f6013c1468b0b0175013e81c8219097603ec027819f16164472027d039043212ec07d84fd0fd61fbc958911d207246d41e28d912836433471d806301264d4c7dc81d503ca402c399816d03420b847b890dd19761de2022d0cd013a027c735900b217a0d644ae4043802a38ec8618efd008612ec39187ed10a602ac6d4828d0522421c5fa90dc8087430c6748e3a802b3bf425d804503f6006c00e8051009e421c7b890db0bde028c0bd90c3134202ac0218723002a5dda0bdc4bb008a05ec0c590d10f86121c204851f21ad062e81c8723223a067c0d0818b201505ee25d8045207210941ea817b080a18343df8e330f8e43646be854f05074c5c7e34219899e133486e8e3321b107ee01e91b8822f12ec3904111a4de3bf2051c08d007b338481c803d0d66036c6c8810b1c76044486780a31bc23f1c0b681691ee214dc07ac6d30b01028e08890cf01ae037c06e8ddb2186036c3d58efd021638ec5d090d5014612cc44b90d2814732ac4878715256200e401e86b501ea037406b8d91142e02ac054828d0522028c843819f217a402c10c805f27e20a0c0d08ed3081e389c7b8411181ae037c06e8ddb2186036c3d58efd021638ec01e86b519562e8486a80f51b2212ec088900b022e3c8450b81a1051a0a5c7b89087024e016c4b693f107a617a4a69411781b6037406f87ab1dfa042c71d80d71bb6430c01e86b31b2237847e381691ee2045c14682970522421c85e8cad23f5045e5d090d5097632ac4298ce90e45044606d80dd01be1eac77e8ba121aa12ec06b8ddb2186042c71d80a310a61c7c3de91ed02c6162408840a3807a1acc35a80dd1b220a3414880a28223437c86940a386da42f201ec03d02223bf201ec11701ae037c67080dd2072376c86180a31c7632ac01e8ce5142d045e08b8ce0807b028c71d803d21ae05b40b78f7101b647ca01ec03d0147042c81c403d82223bf45d090d50146434467080df01ba035c71d90391bb607ec01e9039174243542658cab01ea2c2c06b80df01ba376c861803901ea214c054828d0522067c85e81ff0e52458201ed0c3210e00f497e80aa83f733840888efd022f2e8486a84b321a612ec44b90ce8223041481c40a399c232ac5d090d52916433c86d80a31dfa040c0838e3b1372430c1fc871b03f620c486988a50c1201ac32340a38146430c088903881473384a4590cf1742435425d80a31b22037c17b8597090e38ec08b89b919f247040fd84cf21a64374452859d0ea533865d090d501be036c06e90d9099a40e408587ab022238ec77e90c319c233e66558ba121aa03d48868ce699c333e486880db01ba037c5d090d521b240e43d58efd0b92435c25d8ce099f3036c06e80df21b240e43d58efd1a0a434c67c80db01ba037c81c87ab1dfa04448618ce501b6037406f8ba121aa40e43d58efd021638ec2668cab01ea2c2c4294d059742435481c81112186036c06e80df0f563bf40858e3b099a32ac1ec84b31a0a3ba4391871f25461ef40bf85b7093d341606e8ce499f32e8486a80df0976585c8674ce98e2e339a01ece3b1cb200f48434ce79b16272a672c28d052e0a448438e01217932ae5d090d501be113c65590d708ca1164867940321a132ae5d090d501be32ac86d846719c31cfc8674cab97424354868845b21b5321671d90d11887118c86d4bf59c1a42f25d0c11320712c8e805903d1f8d2bd60358ef49597233cb7180349587315c1014a87959604f45214a399eda37dc12d8f76925f522446744ab925e310c5438b2309562a9467c8a391bfe2abe0ba8acc954b2a9468b86d919c2348432d849d10ce48b4a974aa58d7a12ac4978daf188512ae5d08bf50956321417d83b717ea08bc2558c8505f62a1c59187b50efe399c6704a87925e587c621492f9a42338432d8a8716460c7436d892f23a92a7e36d86df0f4e5c5411491a9256e0bdc1378ca6950f2a1c2558c85113a33e42b78ac2950f2fd42558c85174224fc690492f827a2b0a255c4ab147224ba540c3770b0d24be497933d188512ae561892f18861b6c2558d171a161594b338a3999c2196c69044ab99c204dc81d8cf91e6a3f7c4978c430b0a2e842088d1d0cbe12aa45dd4b11f36088c3bb944111ca091c1a881f3042e1cb43d58a9e8aa306c42a84815965e563451c47fb830e4b6a2a9c55315ea04f4543458f9cd20f4225ac4b5247e2a0225ac8bb096a20542c786790d0219fc3fd8abd202a199c7218aa507e2) (q (ReplayFast.packedGroup 6 0x10400a808f21ae010c86784650a3e447408b87230026021a021c08f21ae43540048f71008202ac86984b30992010c23890da8157023c86b90d5017640e4055817107ba00f40dd80f58142005448791f904da16240d6900a8157023c86b90d500123dc402090d108b2132c02184b321a60f7cb2d90d50176435a047c0ab21aa03ec0048f71008203d4868848723a2434c25980a90e3e1ef4047848723a2434c86a8015219e437c2c4816f21b216dc54a416f9b4613ac1f985c681eb43540048f710082132c07a90cf0976114402140f58156023e01e848d011d02ae86a80091ee2010400a8e3b1e42433c055890f01ea1c4c25990d301420b14868816f21b2058c494900b0b1206b481c416f802a276c81c816f1f8d0b1623f91d0815743540558e3a8557024c0048f71002a00f408d81df21c60b3476c9038835b00247b881a1023a1c4c38a874d256206b40be404b80123dc480581a11c7603dc08e8015219e3c840ac90d521ae3b7c868943507aa243c86d87130e2a1f1c3a692b1009606b486e817d0d061a1c2c495aa835b00247b881a1007a076c0ec90d9219a139c73a8cbd035905be0f2803d02dd090601e94092dda5dba0fec52924f901d626e803d00e907ee8fc90d080a70f7c029848b0ee1079e2c484a483a30a74b359108837f40549d79720811b121c046416b85ca01ac0b541bd80d62a9a0ddcda71c7506b685e8957218505ee00a93b481eb243c07b84f6801305ec00480f4834738ec00a807f121e26e44e992e31df905ee86b80090daa04b20afc7c70e7610dc009815e81df435c05ec5c921a902ee2e490d8807353640d1400981de43440bd83dd0176435400490d70072172405e90d882f702ec86a800921ae03bc868902500a903be00490d70176435422c8039035a0d7a01cd0db0312002486b80bb21aa00f40bd84110376120436a80390886172481c90d903d2080ca598f088073436c86b801510663a6c01c80ef21b247cc2a28fc68377436c00490d7002a43440d686d500d62ac20d6c5430a8e436498e8fc682f7435c86a9025092201562e4903924064362004c537219e02ec86a851b002a0024227805521a20f540d681bb1c7600fc0bd90e8837700f43b441ad8a6e433c25d8efd254240e202ac57b0a6e433c86d8055095e55248694055802a01ac54e40098a6e433c05d90d50a36005401e805521a200248e88e3b21a611a401f818ba1d212bc1eb817a80ab14dc867853501764354228805482f752f438a4055802a00f4542858509763bf402a937708464a5a05dc03d0176036628196ed09c61bc205dc0bb01b2434c0bd902521ae433c00a86d5031606b477e84b70ac62a720d6c03d00aa4ddc44e93ac83175894554417b8176433c06c90d307ae146c00a88ef0af638ec86d82d9210e434c00a8d9100d62a7456284b7093a3bf462f8ab881b3557c06c90d711de38ec00a851b0176433c01e84dd0a06436c24190d107aa0b64843805b0a22504a06cc0bb0aae409425440bb807a275c06c848b0a6e02ea0b6c7250af102ee86d806b002a1b5405d868702d726e452740d9807a275c29b850309c602ee86d86d50c5618340358aa4814f11842a380458fd2243a01ccaad073e2ac200ad03901b238ec02280bb1dfa036471d80f700c6024c00a90d5207200f401c81fd236207540f381e521b243347e380a7089e120c24490d1136a433c2a783d5086e4a8c95382e105a6437434390c2814f40e401e801521aa00e499481fc8073005486a80d91c76436c01c846f08c6433c22290d0807300e481c801521aa029c35590dd21b6062405d8efd01b238ec07b80630126005486a90390c5618345b489b92836433426d90d9128e0c3c27940a7802a435481c84e3267100e605d8efd01b238ec01c801521aa40e401e844f0906122486d818909fe029c343800f218626e486682d311160a341488297217a32b484340a7802a435486790d121b6113c0cf80bb1dfa036471d803901ee437449187c90fa24ac438e80a9014e272c25b828d13a2434c28882412abd036600a90d5084e40e406c92ef1ee1036686b801521aa46b48679039007a04dc0b58fc703ca46fc45f94b30a8203640b690d30142137464c83c882db435c05d8efd096e15dc36a8cc881b304dc81c90d702d63f1c8df803d03ca52cc05d903d03a102ee00a90d5207202ec0dd8f7101b238ec0b48fc71792370a06cd039017606bc0dd8f710382070c00a90d50ef62b6424790d702d63f1c57288b0817740e401e81fd24de38ec81c81e51f8e05a405d4015802a49bc81c803d02da07f40f28fc703ce07fc00a8e3b02d23dc406c925482db005481c803d03763dc40b68e3b02d23f1c0f2816f9792080a0b6d26f002902ee9508f70809f32f43484015802a433c05d816f01de062c71d816d0e7e3bf481c816f03d243640c580bb1f8e00548678e3b02da05a47b8853703ce4334027806501f6024c6c890db02f605440de81bf0ef1062e00a90cf007a06020b7c0bb1f8e013c00a90cf1dfa40e40b790d702da05ac71d8f71256a436c227848103163f24866418ba1a2151c0c4806501f6024c0ee85c921b238cc86e860d10de4a8c21e417ba1ba183426d416f809e40e46cb804f207202ec7e38d91007a0054867925d1c7605a47b8941b219a07740328efd01f607f40cf81ad20ea) (ReplayFast.packedGroup 6 0x40e400a8d910002435402290cf096e3bf40269435010e436427091c10da6317c843964721b6274c2f7806b1739014e3e687d123ba1c74785970e809b00247b8811b000a434c2689039002a013488f89c3239a067c80590d703ae114c2a3910902be1cd2022cfc700024354868803d011e3bf40228e3b09165bb486c81df2072011471d91b721ae151c0048f71000a434c00a970f0e8a1f44029817e808b00148698015008a029c86b4045800a434c00a84890482310c022408f9f8e000486a800521a64344268903900123dc400a8d910e0e5b7c0d781c30382402c0eb808f218646b471d803b01fa028c86b84892672138c211862b21b63fac2b340a388c2151c03d815f0e25023e383805900eb40349b7400180123dc408d800521a643441ec80692072026400a803d096612bc77e90cf00b227840e289c3033e402c0eb807501fe040471d90c3236e0aa415b90d7217a421c2a3800104161c1203ac1d700123dc408d90d12072001486980750e7a4a3c3a784b902fa0b342c590d903d21eac27790dd05aa0b6c86182a9217901d60eb84f100123dc48689039002a5c3c2a390d7236e38ec322803b00f605ec3894065807a5022029c45f21b5013e08e900a809717a419940438e3a1fbc6994005a07200247b88005219e01240218015007a36440258efd009e1374355933921a2113c24780691c76436c02982cd00ea4374a4b860d124613642ca833b018a019203ac4dd0d064dbc0fe40659c76005495187d1254e1c7407e807f21864a144e840538086013c26e9339089e1aac8688005219e02840048f71002a00f41048549271a43644da900b1f8e153c08e80530a49013e00290cf0142005401e90d500ca38ec07f808f00ea434427288a521b6028c7e3804f01e6075496f404f807a005405090d500ca01d486884e5114a436c0518fc7000a433c71d90e90e2e03b486a8e3b01fe018c01e804f219a0774ba282191c0e38e485e404f85ea013a051d38d0da605aa03ac015000a433c0328e3b21d21c5c07f806300963bf401e80a31f8e4c5c03a81e5003a402c04a80bb03b6076486c90cd0756082205dc4cb014200f495382cd01e613a486e884305aa42f490a90c28147132c0478015000a433c0328e3b21d21c4c39d871701fe018c01e852521b2058c104900b059a02540eb92a6811f00247b8811902360a0a032c1110097002402180051ee2019480581a10026109c050804a80cb001486780091ee2005403a8fc702360d8c86c8065011e43444da85250a9e1d143e882bf08aa436a047cedf0085019602180751f8e0d8c86c81df00123dc408d8065012600148678049002a00f486a801301f6067c04784cd21a213948e88ed9089e121c16692570345023e22884cb010f14942a780538e8a1f4415f4005808600247b88015000a3bf416290d100a6435400980fb034240e480591b71c76191429d871300ea3f1c4ed80d080eb04ac98b405380ea010a002c3df008600247b88015007a016493e819f00a638ec01d8087089e122486a80ff00f61c5493380050842146c0a4811b023a2c8a002c03d038a57d4002961700b200f493e84e72d9a1ffa043c059007a49f40e283df08363cc44a5405380b200f410280438012023c77e8087009a014c05190cf0902010a051c0bb033e014c1f284e50146402c07390d903b600247b8811d21ae005488487350e9a32a205dc08f1dfa021c026803d24f9014e0478efd010e013401e927d01ce436486b90d1010e00247b880a32016047400a819f03a2433c02980bc810f039c86c808f1dfa435c24d8d911c76021c05d80fd21aa430c81c9549250a434423080ef0386070487640ef8a8600247b880150e0e0efc867851f02da0a72073c0e70042596a073c897219e0fac27380091ee2028c805811d011e3bf486b8015007a364493e819f22121cd43a6903903864aec1f6858902fa075c0ec8fc720964332051c08f1dfa00f407390d90146067c15d904e8147028c86a90d701ce436427385a128de433c0048f71002a03bc7e3811b22121cd43e3822d03f503be07390d903de168427380a1007a04ac0ce83a12c79039e05180ee817738ec07f80868147023c77e803d09ba028c0cf81fc8147028c0f19038814702ec2cd80091fbe00f40478efd21ae3dc4051927d265e1c1c9f9801d219e0efc0ca851f161e0dec69840a3811e028c77e40bb811e3bf407380a3835e40e2047d03921ae02840048f71002a028c71d80f701764344230890f011e402c0d08159035a004c0f390ce811f126c051808f01a30d8c86c40bb8936028c04790d91c760f940b880f48147028c1f291ab0146139486b80091ee24354009819f0342402c8df8fc70176517c86c40bb81f613342a282aa815700f46d340a38146435c0048f71002a113c05584f100a6433c86d851f01763f1c8df86d50a8206f205dd0d107aa00247b8851f00d201040498015007a364c08d8547017643640f4811728fa10ec068860d2e1e1c14717873d0e8a0c7c85e87c11006082c20386430af1045e28f80410f921f0420184bf0b9d02ee19691df053902ae86b80091ee2435400981a120160d8c05d408f9c7603dc043d0d721a602f40048f711c7600ec00a803d09ba140c227807b0e261f1c48390d7219e0a74aa490d080870f7ca0f91f88027435407d80091ee2))) (q (ReplayFast.packedGroup 6 0x15ec045817b0aae1b64434875d1076205c0c5813d095a0694557817e8317221c58a417f910e30ca0bdc57b0116155c0bd8e6d107621a4a1588170eba21440bf818b0b6e30cc7528b1483172c6409e95a682f715ec045817b03162c645f68c7d027a57ac0d596210621062e2ab86d91ca650aa0bdc6bd06c215ec2ab8e6d1076219c40b87b102fe2114552817b1a1a221c68c417b8af605ec33693d082ff332c5f2417b8bb6194432782731eb905be46c8377122905b607089148293555c1d183db0de5028e1bf93551f7a0e6c4488044811715ec0458ab102da028c562816f02922ae42db850b234e2a720a4c6690d7a05220b7c57b011608a45d3815f157d05262d68d812e2a29d2051c08b0af62b142bd808b02de286c55f816d02922ac436b85d915a628dc05181711e6a04dc12583350c7e1e640ba860482e32ae407a850b1d3d05be0b6857b0116155c5d3976308222b1436b87d300a905b6045857b02d72b140b0c65b153905262bd808b1186056455f81490cbe2a720a4c89d0291057e1198a4e829315ec04588c302b2286cb8a961f14e9022e035857b02be0524b0f81ff011505260a4815f174e08a4bb185570d9e215c3c9844f25a21b3c42f881b10ba20b442b8a6314e6224c538888f14d6173469486bf086a174c9828a190b7a271a0afc149174e08a4bb885e10d665d8c2ab86cf10ae1e4c968815f14e634a4533415f86f20e4c1b783708293155c367885702922a5c6948abc82b3199c5c441498aae1b3c0a4800d10ae587c471891b15362a6453386590be90526367885710460efc114949b0562246c54d412b874a0c8c09586f3167e0d42095d5c5074a0c8c91a812f1d650476077823c82372ca428e825e822f143c1f04111828a3bc2080c553046d03de5928b19093a2c1a07acf49158903beb8b860081cf0c8c23d40d1a7a25ca2062d5830d1502f681891ce8177305465f8bcd16da02be2ed8a3281575c544ba40a98312253c47f8a1f139e1c4450340a795fa30544278cb281472a744808a36811f1d8cb90408da1ee002a043c4ab171e10bc5b6407f842e52da020c9f1008101ee3698a4e80eb2b641a440658ef60d2202bc3a5064609f202ad01526f6199ca6a967b07d23302029cc571b2e4af480a404f8d6217ec29f404daaee3b72025d72b17dd011e1d28370808b0c4c334837f07361ddca208f9b0e5a07a445d886c80872d8c65190148083296c1178a48807b2cec5d18b4d18165c6200ac1d91c71004e40887410026005475082652175005613582671c69004e8958e6504d2429a004ceb12101001607081ef026a00d2000d039008600f48678001008a11f486a800521a612cc77e89e107ba016400a80411c76113c0048f71007603fc03d871524ce067c4e1900b023a052428d8012808700540208e3b008a113c0048f710076000401e90cf08fa435407f807b0e3a1fbc002887f21a500f602190d7008a113c0048f71008238ec01d9039000a434c00a8d9107ae147c0c590d521b60b64843803d0e2a243c03f81a31dfa26e402b8074807b00247b8804321ae147c00a80411c76001486983d7008a00ec22790db05b2421c81c803d0f82499c20184b71dfa4fcc0cf81af009e4422021c045089e010471d8001000a434c00a848308fe435402190ce808b011486a80650001011600290d3008a433c1eb80411c76005407f8469095e012ca69404580020f748f09253000213aca244041800202ac02290d700824354000800521a600247b890cf0092119428f93d70b120152022c001007a0232020c427235a000424284df207201047e381e5218d01060048f7121ae433c28f800521a60f5c0248001090a00f486d846b0ef63bf425b84030f7e1cec19696ed21b100065e490390002079401e82028027323c2104001a1a240e401e8fc7008a00042a7854721b2435c8d8819f24de3bf421380128003011400080091ee23f1c08d800521a643441ec84d100d240e404c804d02fe014c39e87db2562278c2508589008e43642c5900b010e067c0d78efd008202a407c80af0dfe430c146820704e2459485e4087a072078c22783b5032d011e868800521a63f1c00080530e7a1f6c4f185890e861ebc958874f207200f40f480471c5e42f4043808f0dde4334877900b032e3a8c00e803106f23142043d03903d200f471790bd00123dc408d819f010e402ca0b86ef2199021e0cf903900123dc404e81af1c663bf4861804101f202a2023d0d1000a434c1ec84d11f8e0004026843f00a61cf43ed84a10bb6278c3a187af02fe113c02280091ee2046c0348099007a364c86e94330ce2185c3249385210e011c37f820d010e1634805408fa07207a401e8200810f01a400290d3013200247b8811b07b2011c37f8207207207a43ed89e30b12113c01e8087219a0774047820100123dc402392b12072067c0d78efd045602ba047c3af071e0d5c4549736810f0dacb8340539f8e00247b8801502c101360048f71002a1f348ee8160808b3f1c868800521a600247b880151c7600ec0228c8500a605fa022ce3b00023f1c868854f21b2310c0048f710076001486990d109a2005402290d501fe443403d4043a1d203fc0214045a07207a4868800521a600f48e1858921b6278c0c487dd1a6a4a8c3068912800300247b88fc70236001486990d109a2) (q (ReplayFast.packedGroup 6 0xa947aa80cf1dde05261d2892502910a9614e8eef063a350c1198ecc853b0decafc83a52bee555c0f783cf0de50a6617f86c50c26155c81284112d66155c8128fdf0c9604941f88137077a01aca21882b0f3625640c692d31ddd0a0e7ef8b1884d3315c95e4267902237ac020425d98ae4f3212cc26904b240dc133904284b3097412c904c84d340b481482612069096e134825d04b6395a134d0c104d238da13ec30d0d021a32125c24b088d09b61fe93c08237299c539865b11c601e42fc923f14c5022e539811b011629c208dca6b112a046c7b28a6e8237176436b8079023648a4754855714ce246c70f881714d25754368807a811701e40458a6d14d609b45378a67047a3d6403d86d114d109b60458a6d0bb629ac44a8f610cda1124533408b94d616bc2ed86090dae01e444a86c304fa09b401980310a2a022c537878d1e3a081c528831b0cba0a0c368840f07ce40c41f74283a6ea29a2045c0330bb6046c44a8a67047a01ec141808b068d09f62ed827d14de299c08d823d00f6104c141c2d714d109f67468a6914ce176c36b827d008109b62d7826d05061e342f0829914d215642838a510cba1b5cb2b93228533178403c86b90a1e474cb9042838b5e01e4141842314a10a0e537811b2b4909b644a8932823701e408d86d100f609b45388637008109ee68d838484db09b413d8a6e84db0a0c136807a850701e4368811b94d629a408d8a6f14e6238c0208a6704f629c42ed827d8cb6156433380790a0e1ae444a9551144a3d84336844914da009c0648a5114c6212c991822f05f61e0c41a82a5096e193a13dc8951ec9046e5348a6b00f248a42ab850711c6552c53340e980d61b2a03cca751dde01e45378a6b0e06215c3f9811b14d2160453585070a420fc40358a6700165964074807a823729ac53a807914de09c40358a75001608a43818857100e1e4c19a832f026e1a847ef8a6714da2f54a17407994ea01e41388a6b0e06215c03c832114da3f7c09b811b1ee509c6045858480f329ac3608a690ae21b3442b87f300f2299a136c63d008107ee474922880f701ec54741f7a3525c5436f82f704521e9c84a82c280f701ec91f8a7700f60ca40fd8a84823708cc020407b952201ac44f83331eca2a3435f86cb10ae34a4542407782862a1a020c0770082290c03d8a4f0aba2912020c2651492290403d8a4f02360034525862d113a01044d9411b949e099452481f7148101eeaa9807782361b141368a4104ca2924522807b149a09c45218d5b00ee3d643fb8a47104e16bc6618423008109c6522826504f62922136c26d148a09c413e8a4f06aa1b0403580ad1f321b2213ec27104ca2924520827ba452022c0f4823d149619e4925944904f30cf42f1427184e21b1403d427184ca2924520865f29c2293a136c2651492290432f8a4314463bc2132c265148a014c91442659e7e046e527818b10ae046c520418b80d61b3a08dcd29149903a649894d50bbe4f5493780511e5e46e425d85012305014e2ab8667247e014c074811b121a19cc5a98aeb018e2cf409581359dda3ca208dc11b17062dbc6948e78823715bc08d8a2081d3199c0748a3d16a6587ca518b3c81d303a4b0f813517062dbc5a1865b255e39e209ac5070ade22245208a4d14762bac32d831d149620f4361883e81d31b6436b8b4b01d22e5208dc7752756290452686d703f5014e2bd866704ca2b8465a81e9247e014c30385ff0d62178408d889d109227d208dc1ff010b314c0c540538af60994333826d0bc23ca429993c90bf61acc29b852b082e0fc43698ae1196a07a4ba0923f0aae1ae47cd80531f7604ac78082711ec200d40b2811b06a202143778a41149a25140378a4682370cfc81e863f2d2d02160b286b306a204d41c386ef010a251444e81b704f216dc46e84f1189e3d0c2f9811a84f32dcc7438b5684e3035c07080e5031222249b68dea84db105c36986672e825c8451f8f47066e0dd2132c6671421090613c8e6281f703ec891423d8c5e1f5a11bc663098908b62ba96e4824f049c95942198bca2992106c1ed06d1081e35d8908840b01ac5b040b5870602d2075c0eb199101860a2850902f2383c0308d4c84070a5c14c95f283fb15942db8e79285621ec3c9829925a107a60f486d303fa0d4c0f441fd969e07a41948b6b16be07ee32d85f883d307a41148b5f16d6196c5b6806b065229e20f4cb6d00160cca0c7c01d09c60c4c1bf872d031e0d147c141e78452213a0f2c5db1e750776299841883b73e6c57881650085076632d93a483ab0e8c2e341d1881a50ea0d0ca8111b103e61d283232c3609ecafc4049846a176432e831d04e64b4470d94c10f2e1e440248783106a1e7466a8dab0ca2195495b80f9034212dc17084d503b24aa20e1c27325a626a455d879083831aeca6541bdacc60dc20ddc65313fd06be7c5942106b906b66f5833f20b5068eac686a12b1d0166b8580591aa506561aa834c831741bc83284571c4505fe689817b84662e5a0b7c2ad1631056611a97148147028c0ac857b2c3e39b42bd8557107650ac2da85b7288239e463b4159913a15ecb0f8a0717da05bc61d815918fa0c7468982350f2a0cbc1c387970de620d43368f8b1a31028e2bd808b0aae05ec0bf8a071632325c09e80a32bd631f40d28e7902ea4abc5668c3a82ff) (ReplayFast.packedGroup 6 0x1c404a894317b207bc1514095906e1dfc04980971fb208da048c8370f3e1d640488fd9012a071c3cf87e301323dd44ad40998132024c7e64095812a024cb5688f91412277a048c091012a026404980970412276450488f10b5e063449b944b1a8a27ac3578d771ae2139c4a089b107420abc6cd418b90ae06dc0c581a90132024c5849201072635cc153823f26c21e8446f8ded03c635442a881968317215c40388370316025404b89fb141a27048ca86a303b1062e01c806b036e20dc3cf8fd903161c64900894926c234dc44e844a84133dd44b741a9900e1e7c04a809904123dd40d4423799aa2522104c79f038f3dd44b041b7815a00e20b1c1b702c506e68188dec836f00e4b0f81b100162c2415382e51c0106c690083932c3e199c189872d03c6367c349416390ae058c0228039001624b43bf8093012e08a4151866312b5058e0b18856835321ac4b4418b9eea25da0b9c06b019e1b3a082c039020a215c0b98563132505ce0c58038820b261c694899e8073071c0dc8039113204f401c81c7020a26344858899037206c404a809303521d6c3a486d11d32260a082c1c7007222640dc8095012604fc0d4875b0fea4eac4c94039807206e40db81b11b3a1d6c3ae921f0e921ee444683b71206554c0b94039807208a40d881b9036e04140e380970412199cb2597212c8e48a40ff85e11d7a4974a5b8f2904b6099409e8f4a841300e411a81ef845e247a01cc1b9012a024c0f7831f027a00e20f7c1ef036206e404a82f705f6405491484f104ca155c09e905e83df06e40498097053e406c3c241b9836e04140498097119606e44708209118e08bc14f8781243e07bc19a4209820a071c46a81b711960bec46341b9820a06dc46581b10122026404981b911d6143c2d6893711ce2bac36888db15f616541f388d70cc613e421784c31a9e4bfa0dcc1b1020a24dc048809915d61b442ca88d711ce16dc8c4850b0d8610bc2b08554836f04140db81b911d6239c2db850b11b6469c47c41b9836e06e46ce87570f3a3dd414e89688373071c04a80930372264c2db850b100906e604a80991b3a1d5c3ae922d0f7227142c941b7836206e40db86b9038e24dc10485ad1b0225944a98d9d0eb2046c2b28e78841306e40db820912c236740a2875b0fea419c4b24209926e06c435c837b041a36020dcc1b7020a23441bd820903710836afc85992aad082649b8e128373071c08288d511c215bc44141b7820a06e47ce81b711c207be0a18882836f06dc7ce81371eea1e7c7ef85571cf106e647a8d9c836f04140e3809511aa3dd43d2875d086222620d8c10511fa36743af89cd143a1b5c32d86de820b041450e81050362281436c81b7101a08dc43441b7812a4bdc4fb41b1820a06c4b51897c8363041404a8097139a0c3c7474105838e587c08241638f3e3dd2082c1b1037258e40b181050dea5d7412383ad012a025c40487ab1fe904160b181b90362025404b824710123fd408292c50411058e0d88247037206dc0b196390d72024c04b86f51e060cdcac341b98362025404c80970372091c80741b9836207bc0dbc6b9036e06e449b86ec83df02640498097048e3c120d8c0990126025c1598309036207bc1068f0519be1bd4bae971b005e0a2a106d63903de0c2415986b90602202437a820d2cfd0c060f781b10612547437841ef83620c2415980950126025c18081ef03ea337c76a951d0de50c0618481b105665a0c35c8cdf249a43ac802802f0d6e171c0498099012e3c1407884ef09d61dbc180859483630c24ae582b30126026466f83831a6206c477343018602095c77f42b386120cb419080950132025c19d83451f5e0accb1d900e868b025404b8347068a26f475f8968868b025404c86d9068a21aa1a3c095012e26dc75f8960868b203c3d3880d1eea57bc4ad433b865a025404c833b12de27ec7ba89370f4a3ebc406886b13b10cee19683212bea025404c80972c762394807432d86420e0c35c809501325a84334963b26de3ffa190c1b908450c7e45c88b30126025c7ec8fa119a9071e91f81c7118108de32d89cc838f08dc91f8a050132071c4fb430f8cb6287211bc095012648fc187897d1eea1e8c3d287e50eba0c7c47e8a09035224dc4f281371e6a08dc35e85ad23ce253211bc3f1013208dc4e6431f861e25f47ba87a3106a0c7c5098fd914390c7e1c086bb126e5292187c379073222044fb830f11fa06347968d2f06e61bcc717861110e50c3e04a8093126e384c4f28145245e2822184c5af08450b961ca8ed111bd0b8e116969510310b86969811a85b7352416d40f7930a03dc57e8b0709f2451a16dcb6700f50b6698c82ca850704dc09e96b705050b5eae6824285ab37f47a74101820207a2166c25724fe398205dc0bb0955029e03584ab014e2e7c4d742c58bba1892055c8d30312002c11492dd0d7e02aa15fc925031225d44bf897912ba1afc78942318bae18c411842bb82a206249de8f8c856327cc50095310a790ab631884ec8557211c92983d0803b007401084a71b710aa60a194be854b32f475742998dae29e2067c3bd0dae033c17f806b2d66002c1148a79151210442ab800b0d8a195c32e97611eaa5dc411d85df00aa4f5428091b8819f0ef417f80cf113a033c362806b2c3e3d5467f8eee819f1b1414c806b145e))))) (q (q (q (ReplayFast.packedGroup 6 0x1784794424fa9de095a124c0cf22a508deb948f62845b0dec7f5820d0539078e11797188363492c369833d0361039e0f196970146113c369833d01ce06c6a2486790bc5039e0a480a301ce06c20f1c0a3045606c40a480e78466039c414882b10361e6c968811b045a306a0d8cb8716e608f45c9418d9e7a597c145415f8afe38c2073c39120e2039c1fe8cd281cf411c8388d148147039c04c833301d2195c33480a30da2057c36b818d0bf248fc63c418d8da2057cae981b082bf0634183815e83631b4491f86d70bf231bc63281c718b5028e689866917da08d466b8d19036234643348bed0cae028c11a85d92c42078c33f84ff0de213ac569849083c7195c05181e30b8e1bc4a2484ab140e1a0c69a883302162e5c318800883c7078c115c3f32891071e72a86f88363350467840e981ce0264199965301d2281c6898aeb095606c4349868d0a02071c69a42099f6a529a0f7d59518f906c625596210362078e25581c79a3219645cb82331ede20ac3cd92d1187606de1d195568363281c6518bed04622e5a074d23f01d1057e6808cef156e528c61c40e98da20634074865918f22acc2b78cec81d31b440c686d70bf21b446378a7d18ca528c0a48c00813303a404c83291966313465885f90cb6323204cc1b70362057c5f696211a3231f432e81c70131075632e831d1d69071e2b78cf1174e5dc405182290d620a0c899415f9ec219b4368815f031b31ec677856f156d057e16286d702be2ad452c8a5312e609cc0c6811a82bf1b440af8c6517ba17e20afd2290aae057c73c8c6f2946063460041b7940e280c4df86d10dae196c457951713a906c61628160831757d4333822513760c343464161abea199cb29811d9e52076a074c0e902c20474696818b247e340c61d8cf1294601c208ec85b073602fc7c3811d0da22fb458c8cd72c262b6c05280a31dd504760c582c5023a175491f818f89562c646818c3b19e256f436181450df61fc474e411d8cce1aec08e97208317199cb29835a81d348fc65940e781d2039c0c5818f035306c4022418f81ce002c07389ab1eca32bc35f86bb0452063c1b08170831f34b40c7418b81d2039c162818b1a5a002c0b0818f8cce1aec9e88c5d2dd6063a0c5c0e901ce01ac1df822902c2062c50189c90531062e07480e70cce05841df82c503161a3c0c7c76312f60c2a0c5c0e927a203a4073885b019e199cb29839b077e0b1403586811a6a26647c381f324fe062cbb294d48317122483f418587361bac7c383cc82c3199cb29885b03824d54bb582eb2bea3d6c0c78af081cf01ac056816107363e6c422818506fe0c4c02280e70cd2326a0c2caf5166655045f54161815a01ac1df822919a23444b448160815b51049e88185015a05f6022823e81d305f40748333181a323400582292e2a196c65840e9831603a461a8c1b058a30dc35f806b179e3c4c61c40e983161b6c074822900160efc66889fd00d6344432d92dd28d61afc2ab856d1a1e33b448e862481d34b443cd8861049e03a20c5c06b031625ac60d8ef513662eb41148c97077e30dc44e87610802309a0c5c06b0db60e4412792dc82fb05f40c58329178a3234331942f06bd062e0c5818d874a199c37a965303a9062e03583a524962f640c596891b0a343a0c5c06b0c3d05f63628355049105c603586cb10ae1e4c968816b987234a460d4163ae2a30ea0b0c65b14f1057e0a187e0828f0a4414b909282773f742df8293213504168e9967081eb08cc68f40cb8b86171464c40c38b86376a04bc0c3066902562708f9480e3025c54e8ac50cb6025404c8a831a5a032c03881711561032e51b8ac514c2026454180cb04de2c2465240cb953a2b1436b81630195025604a8dfd154e2b1436b8a9d0cb620f43fa813a812b02545538ac501322a0c1c0814714c2587c08d831d153a03d42d78d2b157e286c20084d3020a55cc0ba93fa828f02540a3802701e9051e55f816b153a2a9c56286d7107a1fd437c8ab0812b057c1378147154e2b14020816102fa2afc43882331072209404a904682fb026454183130cd22b14461802715722a74b248a9110b62bc401782eb0d1a13fc1cb89ba82c3057c1378aa7158a28dc0b094e482bf026454181470d8e2b1454e865b01322a0cb8a8b0900f1051e5308163028e046c5628a610cba5c520a3cac514c2197436b961f1bfa44ca024c039009104ee8338ab081332a7404c8ab9158a1b6432d849d10d220348c48ab081332a7456286d70cb61b7c3cd813b153a2b1432d8098824b0d54092413b954e0ebc0968581031604ecb518078827704ec0a38137153a057c99e413b954e04ec0638ab0828f09c47ef413b954e37f409d8145028e063455f8a9d158a05f40138a6082fb00e436d865b107a1fd436f87a72e2a2a9c18e8589117a3fdc7fc822b071605f4558812d0ea248241fb8700831b17a404b418b946e07fc0a894aa82c708bc527415f8cb62b12092c15103fe0b52082ca610cbe3294b478cc2812f2a7455f8ac5020a025c5534105957e2b1432c86d70dbe1e6c04ccab104e205c428785ad1fbe40943258a01026e04940a7818d05c1025e0af8d40812b100454e4091992a32cc2248cbe807300e4048806b0127033c1dd4091807201ac0488105108a033ca2385948123041442b816303161dfc04980970122) (ReplayFast.packedGroup 6 0x540a6814b036a16148d9863f0556061c0558f1d2e42005c2ff4015820a199c05f8015039102fe9428107038a181a00ac04f0cce02a4ba084a7020a02fc0488f4d006e06747418117002a23dcb1b4091800a013c33397410152129c0828091018216b42878e130b523cd4011838506ca105cb0a82068183199c0548ec70d1619e40279741094e478408280bf022e12ac048866d00aa199cba080a9094e3b1c60481170d164c1c07b80c103324ebc0df8e430c0e178490c832b0529045e03590548123026c9e389c90122002c0678518820b199c0548ec70d1619e40278005054a4f1c4e484c7006e02ae055860a81d34ebc47b8606817f00140278354815319fc31d9114812302740e480a8809f001433386bb0da2284475392290122013cb9086070d6214dcba38f610cfe02fc5ba82a511da313c239838d03d102fe9148091000a199c02786070a6e5d1cb9085e12e823eec20b85b115960fc401b82470da61b44b74869301b60424089810f1e3e5a5c0ce833d102202fc13285f3165a2cc4599806f1671013e2d88feb0da21aec02784172c1657f2027c5b10cce17fc2f08123009e035ca7396e8812348a43338a110da2001404893c91c2614cc2ff86070bc23ca407486d12e5607fc7538085017d03a6b9581ff14223a9c9b8971f24e2313c2e3813906be03a40f480ed8b6e52a2048c0050cce284436886bb070a0244b0580ed020a2dd40954105ae42105c33396e901ae3c74182814881db1aec08240bd81ae5ba2048c6eb0cce02f202ac35f197e176c0484023860a09ea002c0550046199c46c840f0d76055c7b280050b5a384c31f8841289603b415c819b032232644a281310d1a1a043778614800b0e6c02a841102ae3d949298667022e008c20784170d761bcc37a867f23da2fe42e396e903e623dcafe97210bc2001429c853726220b6a0abd3c702d9045e08b93c707363e1a08bcde50d1a1a4c340867a8047104433386bb0d621ad408b85130c0205b4011830a81db199cab383b90a59015633388d90d7601542d6850f1e6a512c623903102ad016e02d95fc80ab0e6c02a40bf932a07a202ac66727a201543438185017b181c2ff804f0bc2212202ac931017a01545d340bd81da24c4166866711b21bd48f680bf27a219fc2e381f3017a3e1c1ad816d03321aec8c081692c8e1d8c92885ff02721ac44b6807b0c3237ac5798b9f192105a633393850c0d021e5cb8ba3171e2dec0438bbe82bb3adc174946a82b7002c11482e901e34b44921817281db03b4078839d0d02508a000c15d0d76177419186b70002056c43e816916210006000887702ba1aec2ee83230d6e000433583e082d308e40f5415d82e6215c3c9800b04520cbc0ae80010636177435d8667126203bc7e2415d800221dc0b988570f261774005822925a2057435d82391622583435b415d80d637cc4bc895d019e37520adc87700035d8c0ad815d001608a4000817310ae1e4c03c8169065e1a840b98857059e20ea0b4c32307260de40de407982e6215c3c9822925a215c40b988570f2608a496886c5065e01e434d95b504520cbc35092d11756309460b8663285d056e0b988570f261774005822925a21fccbbc88c507e2033c0ad887d12ce48244b1415b819e19ac12085dd03a2002c11c815b2ef205cc42b879304524b4400086bb1ece384446791c51d9604cc03586c506aa480403c8581179505761d793010001056e11d800a825f08fc1df4119969a2d1c57a8b2681ff29e434a86a1257103ee35d8288807300e465c406980721caa033c039103900fe01c92588003177400094d4802b52ec03840018da610340008189082a3d1c35d85dd002a0864035964b1d92583c2fe8f7b00d210442c040158002062435d85dd00d611fc36a964b1d92103420a8f472c1e01a474986791a7100062ee97210bba0004314914301f600fc227860900ce39c400a84e31262104424487d52c2e1b548a589130fa21c7407f809b13f2279c78d855f121d03fe0009143089e182407d801509c624c4b0b914b12261f348ee8415081a177431480671ce2086435d8e9302323d9a00ac5dd000218a40339143043203ec24b8015092500062ee800108fe5352000c03f01f655248a5812f229e177435d86231aaa1b540008e110136312c4e74001926218242408e71089e03ec3118001025e453c07f8211215610448a986d50bba09540d98b851c0226e487f9285264a3c6c93c8713121d04be2ee812e81f700fc2ee91f51a7203ec097c47d29a903ee8a784410bba189caa4812f08fe120407d412fa296177446291391fda12bc80b86d319c503ee2ee86bb0daa126420a8bb31ece3a4c034c12f0252056c038403f830600fc2ee800b043218a48a180cf22a6535400ac0671ce212242fe914f002a452c2749564802b03fc2658069089e182448983d90f921f3495187db2562477407d8323081634fc1a1809d21fe44c400a901881f710442ee86bb2c1e046474989110136162478d849f1dd2029407d4119823204bc09981291fae40647c681d702d2057201fc443088209248a780cf089e17a48a9847f090e44e473884a7007e03fc260914a83071774005844f0bd2455431391f500ce110c22082491ce2453c26780cf22a611fc46291391fda129c01f90170306452a124c4830491096e37486012c96)) (q (ReplayFast.packedGroup 6 0x8a082c22d0cd61bac1c1818b020a3b1430386b1022e1c1c16083150d0e04540708634822f19ac0828ec50dd61ac412d810127860c54011811581523ff4027410584c619ac15a869309c2045c2ee8115020a57d479481010d621a3437783830dd608b45fc85a905720d4208bc1010d76231435b866b056a1a4c08a84e10d1a08ec08095f50d76233c70a82510b8e19e412b8164822b19ac15a868d0dde0404afa80e30cf2095c070802920e50416afa866b023904060808f650cd618d437795f50d6609f412b80ef035204147a3834b2e82564c1aa4105abea19ac13e8f6504ae02a40ed410183521acc33580a9045a088c46286010d760a3404e80d701c206242e393c7004e131c09382bb277a0604080833706723ce47a28f771f023e446f5820e82031acc48c40ff80a62d5207bc6d10b6503760b988550ffa037432d805a81bb301c60d8213183e204c60c40c58b8a1bd2060c09b098e389205fce97192a315465f8c150cb607da055c6031376007c93e82d8814f15cc2b58cf0812301ac1dd408f913a0052044c4271329021e44e83832b2657640b0407f8352005a02dc06b01fd01265a9805b18ce01244c7801702c2564c6368b5300b6319c0b988570f2608b40468bfc80b708cc0248c6900b618c45a9405baa7e31aa02ac85702e501264c78f652496319c1d28bfd009231b40b988570f2601549684049a4960e945fe898f1eca319c4c48aeb0eca31ac33485d5176a01240e1405584662d4a027c0a901e634d434682e70de501363339229084e405492e8d66802f00543338f9b002e564c91480c1187a02ac0118b63009a40540868017002a564c7cd9229015603043338c3d00462d8c80a82f70d76015410d812b00b6155c24983f1009e023c2ea807f04ca12d408d87cf063a295452b86a914b901fe00b80870ade01fa043c015002e48fcac992290aae030409586bb00aa199c61e821b1f3602ac0118b6309260fc480a82f7010e2ed45fe8c6b0f9e2d4a043c143299a566c18e8ba5045e2cf2027c015002e564c35d80550cce30f410d8f9b245202ac060802316c6124c20a83f116ee005400b923f2452030409597350d76474c282805b0aae01fc45093230fe639e41674017817e005a026cf9b01e6352c3bb971e802f199c0608c3d002e008e1d6872f0de9005e02680890cce02a47cd80f3002e390c96540178cce013404380a7002a013c9288e8b009a021c053804f0452199c7cd80c5187a21dc753801529221aec2fd8b2b00460d7c03586c1002d013e3338f9b018a013404480a9010e21dc00a94910c0e5c8400583f128ae3a5cb09804f2b7a4c8c04840a78cce02a47cd808901e6030443b8ea7002a0e6c9e88317122a161c3498cb502a257a499c83e102020f3471886eb240e36e2044c0c1003600a406b93710112029cb904087809a1aecb0f836103722494aab83a507461bcc69a867f009e47b2026c6bb01820134b0f836106aa1f62026c0c1002a091c07b80dd009a199c205965310e9013607b9613002a091c06e8f6509563a5c7cd8667018a021c783804d0122176c0ea96c0818b0314346408781ee584c00a824701ba3d9474b86672ca63e6c0438e952b06043441940f780d6033c0b988570f26002c114918b002d03760c48885176e444a060c6671dda015479440bf802a1602055c0550cce00ac01493711e52181cb90848d014f1acc185823680ff00543339593245259142ab8055026a04ac1e180a700fe021c17b80aa8177014c5be40ab802a591491f83c3014e1b7c3dd878701560a841db861b18d5029e00a86670452592c048923f2b2648a4b9086070baa122480a82f70dbe1eec055822f014e2d0a055c3b71769029e0ea95968123212c41d883510ae05cc5f184ab19f630b42ed8ae6810f199c34984f1119259343b3407fae2a258a02dc6a106320f0cac688e280ab226c7b2404f802a15f4a48804f00d65c02027c6672e5a0054a48857d07c23d9475386bb2c26013c37986f50d0216d402a9015017e390c22e884719420d7c64a85070ece38f4991405589e21bd42da9613292204945518e970ecd013eb09972d292215f41c3804f01ba015434686ef2da2049202ac2f72b06390c22e884723523152027d10f2dd1008e3368e310175005e0ae86dd1d2100563338015002e2e9c34686812ee21accbb0804f000a1d8c93f8355263d005e00a804f000a199cba09567002e16b42878e130b52161428785ad204a280429e8023036a053a00bc0150cce1a4cb74810f0d1a19e4336804f0d76005cb90800b0d6212ac02a80130a6212ac00980870d862e3a00bc66700fe005434996e90212036c0549339000a1aec3b1897b002e105c2fd8c2f2bfa1a242978feb00ae0e1200bc667002a1a3433c868124fe25ec3b1804f04521a4c5fc86f5070e5ba4087810901b6035c33680a926725d048f086bb0bfe1ac42f081231e3a016cae681970dd6005caeb86ad014e02444f48b150b6e2c62048cbcf019e056ca3540158cce5d0405480152ec210445d3876d2cf600de34381150de61bc40fa82e71c522bda00ac6672e8202a4253804f002a00dc2d6850f0b5225142c282b0806f0054048866701523b1c34586790cda013c00b85850b1e0434bac401786be0ca40c3942f00aa12aa00ac66701523b1c34586792e82013c2d880371fd6) (q (ReplayFast.packedGroup 6 0x567a056c6db00b633dc67a95c70bf10266056809900b62a4c686950d012d02b691f80928133024c02d923f19f5024e049804900b633ec5868b8304660cd43c995531cf1024e056805b164a02640c485e90126195c5758204815b02b4577856f146902b604c922903fe2c340a88d5d0aae02b4a6b85eb1d7102b611985ed049a293204ccb0d02a207fc7af409382221004671405b80d605cc42b87930fe60264049805b028a17c41b3405b80a6026405686d70d32016a056c053013205cc42b883b0cb2197c582409980a60264004c009002d02660b9885700a60264ab88093800a01ac049804881332c7436b8b011075016e36e805a810f16bc06189a480a7021c029800b047208a40b988570f261b147cd8059009a187401388e5179e1bd488a83ad01324b4415f4099994601e2043c05302e6217c40d8857100e01640678087075a08ac37a85b50b8a2f3c2e58099107602dc60e831d015902de258865b19ea02dc68840ad80d6331466c8cdb2a86545204cc17310aa215c41d891b0cb225446638ccd1842175c06e408780a60e0c705800500b219a47cd8087016a037c4209685222a352c1c385b505ee05cc42b88610f762f3c05680cf00d6026438782331aad02b641d83b1119a31fa04cc17310ae1e4c9688bcf02e6215c403873102e621843dd885712360ec45fd408780a60e0c7058059019e3e6c0b9885f103649dc03c8ca32e4e445203cc66907065b1c6a5405987065a8414e405382e6215cb0f8017178e012e4058af50fbd011e2eb85db1a3d010e1cc8fb506f24f4406a83232bee06f44f782ea807f3f7409d8ecf1e19001600281a9002e0016056800502fa0efa002c78b000a0c4c1048926800b00fc02280050f1500fe1cc852711020de436283cb0de601ac1918891008e033c16f86bd0b023742002c005001600fc013961f00f100fe00286c50b02001417f803f02a201ac7d2403f800a0bfc0d4830300d62b5c7108b0c800b16b40e08004806b11cc0f44011802e02f42ee80110352021a008c1a903fe48a402180350b6608b433593c90096004415a86070912564a008c28d035202f4914822d002219ac01f804b084e57d42ee8f291329010e05e9229045a012c21395f50cd6177479481a91e6207fc0218053062a2652029c6d1045a036402540439e6208b402192288097012c04c80530cd6181cafa83831e620162029c0bd013219ac80a80e9009657d42ee8f29245206a40ff838d0087014c02140998cd6012c30380bd2bea1774794922903520a34246809903fe0e3401f801081331b4405e92290cd6012c303848d07e200d42ab95f50bba3ca40d483831aa6323c1c6805301fe02ec5c3877513b9012e80a8315017a48a42ee85df047617ec02580cd2a11012e0258f312b25012e05e85fb006a405415a8feb009a57d433585dd1e521b140d480f70872012c0ff813903d20d7c0768098806b02f433586b1004e038c116818b2ade0c5402680c1013a00d40c8804e81c702f435986b10d761bac08282ef0b4a168c62495c9202a13a473b8ca2817b03ec335860101c60ad446281fb01de1aecac986b72e8202f47a340fb8cd6180407182b50d265b0c46240e38cd603bcafa81a901c6045408b922901f607fc2bf811d03124ef47af411d8d7619d47614117822a038c335959301ee4f2208ac66b27922314299922881c7023c0d495d90cd6180446281a90d76564c9148af10cea122480a8315056e1adc09481331586072206ec6c3069d03366ca84832b9100d62ef95f50cd6152c01a82530c0d010e02181a90cd62ffc5aa8aed01ba08a4303922907e2155c06680490da20d7c3a38a7a81bb06a462c8c750cb65c545ff4043802206a414680dd2452010c01f40dd863a19ac06e804d2c461bf405c879502ea05e41148ec50d62030455440dd95fe196c5894043863a1b6cafa81a90cd650c4114964b0c0e3ca40ff925d071900fe2ab86db00a603fc5c68b71122e196c82b93430b8213d427d838b071200fa008c66b035208b4026810101ba010c0c595f5289248a45b286f5222a3eec2ab83870022196c5fd895d1e8613c480a83ad194500466108c0515c60ecc7a187b5097a12c43ac81a702ea004206ec69f0dae3cdc5e792291f76155c4a287751bba148c6154043845a040402680432aa6415a021c1a90cd613c480a82f7062a56544aa86f5075a013a004c22d001608a40b988570f2601ac362804d2bea19ac13e94490dea44544728009019e462c1d695650086013c65180e3021213c45e8920f17823adc0b988570f26462c067817101ba16dc6184101809a57d40d4866b28924454794800903b60d5421640e3862a4052004c04d0352035c0728189098e038c2c285030011038e08095f50352131c08a88c50d6600a400d802d049e039407180e101ae4db40ca96ca822b062420888850b0241fa080c04d28910306737951f0b55013630e822d031604143358115009a0b2416180a91945013608a866b04fa013404d82b70d262d8c4b8404d8cd608b40c58105058e0c5408a95f51e5204040d480a9009e171c1d48029278e009c98d820100524acc04e86bb043616d408b84f10d0e5bb42279083009a221408e934d0e122e2c06083d90f59047647f83c7241d01360268deb277a046c45580c7114d045e7028a0a822b57d43358f290202) (ReplayFast.packedGroup 6 0x12ac2da866d15d102360408669011903c6078906920f6115483040f181e2419422d905c81e3119c228906e81df553c00040eb802208fa03bc0771ab503a651a8a31145a3d6451540738dce3ea2000cc7500e631c462c85d90dae197c00080eb01d24f02075c40107fa0124368800a80e70044000cc7714f600040758c708003000404780728003000463986c50092318c0a18bb92a6d03ae0358c7502e6215c411949b01d308cc5aa407395da0efc1148072801f003c0c640e7801e1932071c00f169103760078f1681ab003c07c40cd801e0f02009c00f002503260078c5c8187003c10d40bf801e312205ec00f064d02ee00789348173003c4af40b7801e2b7a053c00f0191028e0078f0080bb003c02e4095801e39f2046c00f294901f6007893c80cb003c9a54063801e474a02fc00f0d6d014e58f97511881008600f80210bcd014677a8bd68077003cae693f0803300ec91f80190076019402880190016017c5ab8c7b0c7a379cb0f8c0080a3113c05140198076039c029803b00be018c4fe8be70cd22e440518051113a2bac0568cd11a1e13e421786370031018e008803a80a700ec0088b9100be344449f961f00c500ee02f807d00a6023c44e808d02e6216401d96891079023604680a300fa1afc31986cb10ae208c40c805f00a6227477a8bd2811b017c03e8053113a028c0468639001a3bd45f4408d80be01f4029889d011e023463c8be71a1e05cc925885710c20e1c1d287930f3e1eec1d890f318690236002807d80fa344c0bd80a3011a017c44e8cd700fa344c32f8cf1014e0ffa046c07d1a262fb411a8cd70cbe017cb0f816280fb005c1168cd700fa196c68c407d9876005c02f81a9009a31f4b118a9e80f71984abe4073ab3a05ca033c00f2bd901960088c7880bf017c00880e701462c5c5598b910aea04f474c87470e96018c40f887880bf017c0328c7d00be31ec0b988571a52316a032c07b00ce019461d805f2c4234641168bed0cba01ca03dc0672c42344c68c865926860e1c92580a309561f2c66b4073ae0a07ba033c06500ce01cc116801680e705cc0b5885680cf05cc42b806500722f3c61c954518690196032822901e25c5468c865b19ad01961df807300ce5c540328d1280e70efc0bf806786ae592c2558d190bb6063c00ac1010029017e91f800500bd018e0088c3480bf017c689806318760c74736807102de019632f8cd680bf06a402f406380be2c6490081750352344c0388b97046604f4910833480bf003c3be8c3b17da2e5c117841f2e2901460088cfc80771904215866117a500e602d83a50dea1bcc1d1867f077e171c00785ad2bda1f12007c00f0d761b94370803900a208fc21482171ea500e601d800f00e61b8401c848f0d2500e60618039001e01cc35d86e50d721b846c68c0b24de0b2a01dc03b0072003c03986e30d761b9435c86bd0dc25cac3bd8065059637f406e807a8077501c00740398d7a016a007c0390076003c35780bf0a0235a402f86f3004634d202fc00f007202fc6b488c8807701cc370868d007202fc280800f0d5e0bcc377803b013e087404a8dfa8077003c17980730d761b9435c86e1017a0b0c01d818900d61dac6058d788077363c35d86b90d7a016c6054039818600e47f18d3a8073003c01c803b1fc6072c6de403b8d7a1aec35c800b00b60fea01cc00b0d761af420c8fe129e1003e393800f019a1aec35e8419001602ec05c400f8d721af42c080b7001e033424a80730d721af402f8b85011a36241358d8e801f003c05b844f01aa033403180730d761af46e78da51b6e371407e82d303c2135c0338713092a37449c8826b05a201f401c8d990076153cb6c83411ab1003e35e80bf09fe140403986b90dc2038c6e888850d1a003c6c340e3817e13fc28080730dc20624346800f0186360a05bc44f019a02fc03986e108fa1a3407186f505ea02dc6b5912d1b7e36846de81df0312151407e826b16c63aec0f6811f1ae902de35d86b90d7a03a46e88dd31ade02dc0758545080203b602d8cea81d301cc370868d09fe14040c4800f1af609ac6c186bd0d722e12071c0d5067e1bd206ec6bd02a103560618864819b1ae435e80c30b0234ea061c6b90d7a04b205fc073181d02f603986bb0dca1b8410a8583047d017e02f86bb0d7a348a05dc47708da370205ccdbd08de374205bd5271df5023635d86b90d7a2e1440082332a4e3422039c6b9016e4c240468072816f01cc0358d86811b01ac6d940738d721aec04680731815023603986b90d761af411f812d0b02363203dcc0b1abd002e00580110665002e03d800b06521fec0b9400b80f60ccc194822d02e6215c3c9883b011a196c00590f7180d0236116808d182501ee05c961f017202dc9008175072602ec6598afd00f604f4b268e02816f02dc5e68c55017a0ca40f4822f0502325205ed61f017102de05b80b9817a2f3460a80bb19660ccc0d48c55017e2bf40bc80b9070e013437a40bf866602f45e681a90cd20e0c0269623017d02f614680bc81830e1c1ae40bb817602f600b8332817702ec2d783831fd60cca05dc101066502deaab804d066502b602d8cf7015a48fc02440ad96fe016c67b86b9015a30a41d295570de6492c2da8cf50cda33cc2ed80b72bda0dec566820d02ea33b47fd8cc4816f33d436b8bdf0eaa)))) (q (q (ReplayFast.packedGroup 6 0xab45504087916e0884426407180fa1692031c06305ad01be56880a504bd00fe5968b31166e08f459a403b846a4b443cb8791106a1e7418e81ae8073492c1cd86790076382413f803b0cf21a4401c802b003609140c480e501ae028404d809f0076140c0038939016648a41348489094500e601d924b045619e411f806f0da6047401f8af9074e0bc417689a1212200e40358273011d00fe037800b0da60474002823f0076512433c86912dda1ea40848ef3215618f40358117050e00fa037c03b2496512433c8691119209e201dd24b070e08aca24867905ee0b9c01d806f002248a436986d1291a155c6cb8071193e325c57590e117b208fc04386d701163914086833d018e0e3403b40c7a352025e077804881171b5c3738bd905ce0bdc1c3930303a604dc8d48049051e025c00040878dce365c1738387018e587c722930323da021c0e98175026e35346158c050ade022a063c15101322c3463f8d5d0bf101c633c803b00de523436880110c12027c00d8029013602840c4933f02a65d1c9de8f6d1f3e3e9c7c080030526082c10f406f85ee492c1c3806f01f6014436b865b073646a407a406fa4960e6c925944915d60b9c03791ed1c8901be01d8c971eca03fc33c924b2892327c173822b0b86390c11f811d2d76091c028800500de01441f884932a920d54854403b8456512400580fd1eca00ec06585c3194606c407f8005023a492c1c380390dae04941fe806f8bb2049a01dc0fd1eca002c17b924b070e08ac00c86d90252195c334803b193206c401c811d000a176413680c680775124094966d0cd21b9c32b924b01fa327c7b2800b05ee0e1c2758665108a06c400c86d900a2031c00283fd093a592403784f901da01c401d8235216904a6925944901fa327ca1640fd8cf2035c07285030d16062433486670362014400280fd2a7d031e8d480c6824746a409141278dae4f02092d343018d048e02d8049018e000411981c68183379c06040bd8a2602f2029c6a52e2a18c40474005800a014a07bc00501ed011e0028046807b001401e411f800a12aa08ec0051815045e0028ad4822b0014ade4111800a3a5a07fc005132d0206002808081fb00144c040fb800a273a07cc00513f103d600289a281e3001461940dd800a2f6a067c005199d031e0028c608183001449540b3800a253a057c0051845029e0028bb0812300144bf408f800a2d3203fc00516f501c60028be480d7001459d405b800a2d72028c0050072014403f8c86807300145d180f500a60144643805b007231149688797104e3dbc42284aa807300140288c8700720e64021872d0165016e002854c80a3001401c8051074a492c255805517ee005c029882f174501561d286f50746492c191837b290608b403389f3041a02f40cb4051800a311401c805119f62a4c0638d0c80a3014401c801480a3001401c8053075e024c74b8051070e15349a14051800a34346228e9700722c9437a85b500a2155c142854d0ad20062028c0050a9a50aa01cc00500a200e444e8cfa80a300140288cfb0073001401c8c45063a01c4ac68d0c80a30014b098bf700723114047815900a500e601c80050a9a08b40064039800a5a8cb10801906fa57e40ba83a510ce48b400286f5116a3432006c0052c25002665b800a800b001402d808f00110016067817310ae0014035800d00720eec6d8404b982203140794039801a00140488c7e801b00340b9885900b600e42878050807300e41df804b02e6216400696a300a33c3c00c404b80a204dc025817310ae1e4c006865f04664b4c5a5942f1689014602d80cf00720efc0b98857104601ac006865f13ea0fc43b986970d3a36d2025c04b001900e6006865f00d605cc42b882304524bc2006c05b00720144035805b001a306444e86c1077e033c114919d184100e600685e9113a00e2028c051077e23ec0b94051801a227402d404b80d626ca006c0a700aa012c36d891b009617a45ec805b001a01ac2fa80508097015405785e915ea012c48d8ba8815f587c053c5e9025d029622a84631c7e098472d408da47e1bd4378833d011a09a421386871329023637a8337067a0eb491f844f1d4e00440468d9711da3da429580dd0719023600886930cd208fc408925d04ba03c2034c0e31159014e6848071011a2c7c09e8069190215940298f8f1881014e029801900e215940468b1f027a01a4640854d034657ac07f8cf70d4216b4287833113223722029c08d00e22c7c09e806919021b64029928d014a0c8c1d2817529062fca046c0fd01f201c418e808d00324e7444e8cf6814b03ec18895f280d332245f98d1f132e34246f88c411cfe0c740528b1f173a581c034879109561e74060924a814b322405340698d86176c18e8bf3141e2e745e196070f9e02bc0f187970f220be417e866f02ee05e43c188350df601a415186550a1a1f6c052849e820b1b6428585910d86489a07fd3432bd60e1c0d281ab02ea0c44a428bf2811b03fc0cf808c81ff03e407ed61f188103ee14d81ab0eb61d7490f87b9066a080c1db40f9932e2f0cb8a40a7942a587c6208e7f1a12029c1bb80f903f234d49e840f98dce0e0407c81751276073413b83f5026e0af46d68387135903e66058e1a814f337468f80a700323c642db95e30376203c33687a7145103de92586f50de6) (q (ReplayFast.packedGroup 6 0x118c02c402d804a00242878039278e00ac2d693c3005a192c2d488a51ed2040c08581cf044d00b69e180251f360024287803901724f1c01580db0f8a006c33680a30b5a21040ba807d005a0d5491486d1144e002c75380130272010401f903d0a6e17cc3d58034805b1b4c4d0803c80430094004801b0b5a2104377806d128a129ca2b8e5f012a048419b80a080370094004850f278e028c01585ad1f3600e437986350dd219a433387c5017a006c348850102260424087800b134e02e4408804f24521b4c19b80bf1b723ab429b80848037009400493c70c6a199c33486e927a21bc4379802b01b616b428788411f3600e417b8c9d1c86041c05c8073066e030c02f8f6900420fb41f1841d00fa18844314009804a210400486570cce006c01580db005a0444028800500620bdc3428c990de60e1c09140318012199c00d802b005a010c0188690808700e4280810f0016269c20c857d1c6100c60048667007200b408f8047004a044400d802b0cd21ba437386570d06010c4528d95006214546dc858100aa040c08583488087001402183f1023a4f02021c581092223cc005402d804a002400d802b01b6199c33482470dd21b9c32b8841007248fc91486d3047e00b419f833d066e012c37886830d0a15fc061804310223da45a5804100ca0174b0b8421178202c42f985f91651010e06d8083008624bc038404b804a1b4c016833d070e48a42ab80090cd248fc00d802b01b6199c32b88411f361bbc2bf88c90d220bdc9158e43018e025a016c0090cd2199c012823f247e006c01580db048e1ba437386571f3600e437986f50d061a1405d85b5005a02e45b289ed0a2e0fac802801f0282054c7b496d3020646ec03b8007010d00b69148557247e0d4418d802d0fbe50aa016c23f009600b4408825d04b100b636b957d0059012e04c804310222e34526958d1705010e12e8074805b2054598402b90823e6c025401b8cce19a40128f9b007200ac00d80d7048a00b491f8e4504e900b60288005016600ec04840098012004400b80270201002601680250072002402280430056026c7058383098e022c343933f0de638ac1c3809d01ca1b4c014c01b005205540c481ad277a28e4020409d8312024402880c10009022e04d809f267e0b02027c70b00d50026021818901360094123802d047e00240278f63000e0394059404f8d0e0342021c02d10823e6c01c808b0dea17145b18043009d022e01c8c111192010e087800b134e10640af4009805a21047cd803901723ca435a802b0186002437a8c1111920cf4087800b2c861b4c2be860e801300ac28a802d1f3600e42e28b63009e0504087857f001100b64208f9b00721a2c3498043002e00b404e85c51c86022cb7589ed003e00cc2108f688117009402180170072022c08f8111018b003400280a5823a014a045c69305ee010c00b802d108202742e28f9b1c861a2c02a8557009e041c06586ef0b6a0a9401c857f0176022c1a8831b014a3da41f880c510f60a3a062c017065e1e5c3cc88270ff20334062869d0dba17da066c0ad2412530c55540c5802e2f64a1840a5a532229411f838d0082186443d8b50813b2104349802d054a010c00b86f501420cf404e40a1847e1b4c08e902e813b1a4c7cd8841005a1bd41d68e4300860a9417b868b004a005c11f86f5070e510402a855717b20e3404bc041169646a404b8143009101ce11f86d313a60464028811d133601aa016c043002e1a4c4208039003600b422684211ed2006c8ff40438d261a2c7cd80390086027401580290142095c03985a70b521bbc35a8eb280e71bac2d78e0b00220402021c315108230440628ca2804b010c012866910fa1a2c349867f036e328a02ac0390cfe0152037c4871b45019e26382a480b33b940a3904880af00cc00f8e811dc50096021961f00723e6c00b83a50646555c37983a301aa1ba437593c3004a00bc02c8fed01a602e42cf805680b3010c4928f9b074a5a14aab83a301e600cc00f810d0de600e43ec8d951ed23b8c21086d1019900961d280431f360c8c01c82572d7e00941a840559066163c00540438072010c02a8f9b002e0e94191955701a6587c1d180a50b3e02e202ac05900a9010e0db83a7007224945b1800b00860364334822d00ce037cb74868d02260424087866d1bc601cc1378229074a01bc08f8051000a18bc410406f8452002c01c92290dea368cb0f81dd00de038c2cc80a480df03fc580806f12e62c6a037c06f1041038e005819f01d6106435680e3266103ae29a85330d59037e64e8687074a1bda021c3990086529c7a08c9881b303b4492961f265e2d8c00580391b7603bc0088c4f01b2037c07e80ff01f603ac4088b9b16f219dc59c40ff960a2c7459082e3146903f60088bd92c3e002c01c86d701f603f458d8b030e1a176413640fd8022587c00580eb10222b3c563862f2a7d03ee0088bd92452587c01c80ff003208fc07d80fd1c9e064c1d283231d6503f607e800a81ff002c2c4823f01f6029472780fd849603f2052c197232204c405240fd9d7a021207dc5f9051d03be4928b63001600e408f8051002e0014317811d2a7d03b64928b63021e34d4b7686f081cb48a4247867c810f2b5c0438f5e818f08fc1c640a5a436017a045c0110072038c723952d198101de11f808700ee) (ReplayFast.packedGroup 5 0x1c00c802500260e1c37a85b5001a036c00b831d003602ac0408179020a3fec067401b804a001c00c80510072047c2ed80010cd21a3433680170012001432c8f9b113a003cb8a8229194d005e0788449015d004e00086690d1a19b40288009000a54ec0038025008a014400480050cb2006436c849d0249003633480a9000e171a004c001000e00640128017009a1bd41c38009004a005c02686f5075a3e6c3338225000201e40804009a8021cdc04881e7010100060038019004a00e417b80010cce004400b804d035202a408f8051062a1bd42ed8387182203d404880f90762142c36186fb0f6500060038019004a00e40048001001a48fc9148557002602b400a801b0236010452d893f14fd006e9ce856f063a300a00acc3f12422af2009c6d900262a2c00a8b3916b619842e840158db200545d78add1809005618e92d10f2e209c00a8be1273a297a00ac66126d600545604013802608cc32c86d9002a4bb408d40158db2174402482a92ca9004e32c86d90082004c18e803b273a2cba009c5d116790036000800700321b640128039018a047a001c0dd007602ba000c009000e006436c8025007219a418a80a90002047c0288005022a027432c8c1101ee01fc1198052800300949148557062a0114561866901520a3400482f7000e006436c8f9b007202dc0068c4f194630440f88e7700461bd418d85b5002601a49bc806f24ba07240008e2513162e045c58ee105ba000c05680930cb250aa001c00300c2046a001c13f0006324c799400181d221ec000958d0091004e01283150cd202a40068c110dea16d400380091f3600e405b8ca300460c9418d8c4f245215fc0228ac305ee004c914855700320e34020887b273a0122009c669004a00e415a82430f42094c660400d800e00240128f9b007202dc18a80450da62b0c070933f1c5a2674b4b83870051002600480250cd202a401b8045113a019c17b800700720034368800b1d4e23b4239400d8032047c00280510cb2004c318800c8027196436c8739001b016c2e0808e80130094004800d000a00e408f800700321b640524009800e3e6c01c923f24521b4c368927124565c7cac1800b1d4e23b42e3808d0069001e0128f9b00722104004850f278e00ac06d801b0026001c17b8687054a390c64c8315017201cc1aa86d100163a9c23940138022005c0138014800f00940048039017a16b42878841000e22746dc801d01ce397a003c0250012006c01c80bd0042004c003802c80271bd49e385ad0a1e068423c8db8800f009400487c5278e00ac00d866d0a1e028c01c850102260424087800b134e004c01f8dd9000e))) (q (ReplayFast.packedGroup 4 0x29245ac8b470ade02b40ea889d1669005e00b80030da648a400080071f3600e440880b90672030c00d80b6803f005c01280030da648a40088001000e00647cd8039003a096405c8b650672322c0618de91542006e368852b010a002a00bc025000648a491f80110002001c00c842704ba1a4c9e186e7002e006c12c801d959e29247528b46803749bc51386d10691005e00186d3000e00e45b2833d003e1bd48f691b88027000c01c86d3000248fc008825d04d220445b2833900ae030c7b4400d804a000c91f922904d2109c00880011f3600e404f94b10446239493b8023003e00bc0198c8b0186059c5b18267083a314c0054009800600043348011000e0e0c44e8ca70192160a002c001000a19a434984f10cb2000c9148557000e006436c9056800b1964001923f000e006401c800500761b6441e88250bf22ca47b78bba800b00940018011047e19649148557247e001c00c86d9000a17445d24005804a00e400380190db200145a08231183d001600380190db2196443387b110d21f9c2ec8001093a0764b1d953b0b7619b44514003800e006436c80250072047c0288009000a19640068013014e01ec43386a70f62000c0f2966f234d004e0288009000a003401d86590072047c2ad806a801b0004334868d0cda014401c811f0bb6) (q (ReplayFast.packedGroup 3 0x1c00c8003002248fc002801300120004049800e800300e401280070032000c008923f000a004c00480010cd21a4c0069229084e07fc05486d127b2002c04287070a6614ac03182c08027004c54580150f122d6c5de8c83180a3dbc9fe96f6802b48a42ab86d90bf239e433087930f6d004e36c8c3f17e22af463f81fd1a0d003e00a8cf48013001c0128f9b001222740074005804a000c914923f0022000400380191f3600e4002801324ee08fc93f866900121a4c0ff80890039004e0028003247e004400380190db23e6c00b81ff18ae51c400980b516b22f642fc4017800a0094001923f002200e400f80171732) (ReplayFast.packedGroup 0 0x39004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37422 : (runProg 6 (evenMask 217) (s37422,get4 s37422 0) p37422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h46 h48 h64 h76 h84 h90 h91 h102 h107 h112 h116 h117 h120 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R Z7302 u16 16),(R u1 Z3 1)⟩,⟨(R Z808 u112 112),(R Z4635 u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1729,Z5513,Z1729,Z1729⟩,⟨(R Z2608 u116 116),Z6758,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z166,(R Z3974 u76 76),(R (R Z7486 u16 16) u116 116),Z166⟩,⟨Z1054,(R (R Z4834 u76 76) u117 117),Z1054,Z1054⟩,⟨Z1848,Z5641,Z1848,Z1848⟩,⟨(R u127 (R u120 Z2860 120) 127),Z6863,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4122 u84 84),Z7654,(R u7 Z344 7)⟩,⟨Z1203,(R Z5006 u102 102),Z1203,Z1203⟩,⟨(R u120 Z2075 120),(R (R Z5792 u107 107) u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3321,Z6966,Z3321,Z3321⟩⟩,⟨⟨Z625,Z4422,(R Z7840 u116 116),Z625⟩,⟨(R u126 Z1542 126),(R Z5152 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6326 u16 16),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3530,(R Z7116 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3775,Z7385,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R (R Z4733 u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u102 102),(R (R Z5538 u102 102) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2655,(R Z6790 u16 16),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4006 u76 76) u102 102),Z7516,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4862 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1894,Z5670,Z1894,Z1894⟩,⟨(R u57 Z2944 57),(R Z6883 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4168 u84 84),(R Z7716 u116 116),(R u1 Z405 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5047 u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5864 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3373,Z7010,Z3373,Z3373⟩⟩,⟨⟨Z657,Z4462,Z657,Z657⟩,⟨(R u91 Z1590 91),(R Z5185 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2336,Z6502,Z2336,Z2336⟩,⟨Z3593,Z7162,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R Z7420 u16 16),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4757 u76 76) u84 84) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1794,Z5575,Z1794,Z1794⟩,⟨(R Z2687 u56 56),Z6811,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4043 u76 76),(R Z7576 u116 116),(R Z298 u102 102)⟩,⟨Z1123,(R (R Z4894 u76 76) u117 117),Z1123,Z1123⟩,⟨(R Z1945 u46 46),(R (R Z5708 u102 102) u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3021 57),(R Z6899 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 Z454 26),Z4230,(R Z7751 u28 28),(R u26 Z454 26)⟩,⟨(R u91 Z1375 91),(R (R Z5104 u84 84) u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2188,Z6030,Z2188,Z2188⟩,⟨Z3427,Z7062,Z3427,Z3427⟩⟩,⟨⟨Z692,(R Z4531 u102 102),Z692,Z692⟩,⟨Z1643,Z5248,Z1643,Z1643⟩,⟨(R Z2427 u63 63),(R Z6622 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3633,Z7203,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3864,(R Z7463 u16 16),Z88⟩,⟨Z977,(R Z4782 u76 76),Z977,Z977⟩,⟨Z1827,(R Z5606 u102 102),Z1827,Z1827⟩,⟨(R u62 Z2790 62),Z6835,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4083,Z7606,(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z4970 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R Z5745 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3204 126),(R Z6937 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z517 u27 27),Z4383,Z7783,(R Z517 u27 27)⟩,⟨(R Z1472 u30 30),(R Z5128 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2247 48),(R Z6130 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3491,(R Z7081 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),(R Z4576 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),(R Z5273 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6723,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,Z7273,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3737,Z7314,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4675,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,Z5522,Z1738,Z1738⟩,⟨Z2613,Z6765,Z2613,Z2613⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z3980 u76 76) u84 84),Z7495,(R Z190 u84 84)⟩,⟨(R Z1074 u117 117),(R (R Z4840 u76 76) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1855,(R Z5653 u102 102),Z1855,Z1855⟩,⟨(R u120 Z2920 120),(R Z6867 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4136 u84 84),Z7673,(R u71 Z364 71)⟩,⟨(R Z1208 u56 56),Z5015,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u57 Z2089 57),(R Z5805 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z6978,Z3326,Z3326⟩⟩,⟨⟨Z631,Z4429,Z631,Z631⟩,⟨Z1555,(R (R Z5159 u84 84) u107 107),Z1555,Z1555⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨Z3545,(R Z7131 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,(R Z7398 u16 16),(R u65 Z28 65)⟩,⟨Z864,(R Z4739 u76 76),Z864,Z864⟩,⟨Z1768,Z5545,Z1768,Z1768⟩,⟨(R (R Z2663 u116 116) u123 123),Z6795,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z269,(R (R Z4014 u76 76) u107 107),(R Z7525 u28 28),Z269⟩,⟨Z1105,(R (R Z4868 u76 76) u107 107),Z1105,Z1105⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5676 u107 107) u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6887,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4182 u84 84),(R Z7728 u116 116),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5060 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5974,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3382,Z7024,Z3382,Z3382⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4480 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),(R Z5224 u102 102),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2346 u125 125),(R Z6542 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3606,Z7182,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7437 u16 16),(R u1 Z44 1)⟩,⟨(R Z938 u27 27),(R (R Z4762 u76 76) u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1815 u107 107),Z5588,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2722,Z6815,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z306 7),(R Z4052 u84 84),Z7584,(R u7 Z306 7)⟩,⟨Z1127,(R Z4909 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1981 7),(R Z5715 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6905,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z462,(R Z4239 u117 117),(R Z7755 u28 28),Z462⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5110 u84 84),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2200,Z6054,Z2200,Z2200⟩,⟨Z3434,(R Z7069 u16 16),Z3434,Z3434⟩⟩,⟨⟨Z699,(R (R Z4540 u102 102) u117 117),Z699,Z699⟩,⟨(R Z1654 u128 128),Z5253,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u48 Z2459 48),Z6650,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3644,Z7221,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R Z7469 u16 16),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z4816 u76 76),Z986,Z986⟩,⟨Z1831,Z5612,Z1831,Z1831⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6841 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4088 u107 107),Z7618,(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z4980 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R (R Z5757 u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3208 126),(R Z6941 u16 16),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z548,Z4391,Z7798,Z548⟩,⟨Z1485,(R Z5133 u84 84),Z1485,Z1485⟩,⟨Z2252,(R Z6194 u28 28),Z2252,Z2252⟩,⟨Z3503,Z7090,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z740 71),(R Z4590 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z5287,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z6733 u16 16),Z2560,Z2560⟩,⟨Z3689,(R Z7281 u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,Z7347,(R u1 Z15 1)⟩,⟨(R u1 Z825 1),Z4686,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1752,Z5527,Z1752,Z1752⟩,⟨Z2622,(R Z6780 u16 16),Z2622,Z2622⟩⟩,⟨⟨Z194,(R Z3994 u76 76),(R Z7502 u28 28),Z194⟩,⟨Z1079,(R Z4847 u76 76),Z1079,Z1079⟩,⟨(R Z1865 u116 116),(R Z5658 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6871,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4146 u84 84) u102 102),Z7677,(R u71 Z368 71)⟩,⟨Z1222,(R Z5024 u107 107),Z1222,Z1222⟩,⟨(R u121 Z2117 121),(R Z5824 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3337,Z6988,Z3337,Z3337⟩⟩,⟨⟨Z638,(R Z4434 u107 107),Z638,Z638⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5166 u84 84),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2318 u46 46),(R Z6410 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3563,(R Z7143 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R Z7404 u16 16),(R u65 Z32 65)⟩,⟨Z877,(R Z4745 u76 76),Z877,Z877⟩,⟨Z1777,(R (R Z5555 u107 107) u117 117),Z1777,Z1777⟩,⟨Z2670,Z6802,Z2670,Z2670⟩⟩,⟨⟨Z284,(R Z4026 u76 76),Z7540,Z284⟩,⟨Z1109,(R (R Z4874 u76 76) u107 107),Z1109,Z1109⟩,⟨Z1927,(R Z5683 u117 117),Z1927,Z1927⟩,⟨(R u121 Z2961 121),(R Z6891 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4206,(R (R Z7739 u28 28) u116 116),(R u65 Z430 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5064 u84 84) u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2171,Z5994,Z2171,Z2171⟩,⟨Z3388,Z7037,Z3388,Z3388⟩⟩,⟨⟨Z682,(R Z4499 u117 117),Z682,Z682⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5233,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2393 126),(R Z6558 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3613,(R (R Z7192 u16 16) u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R (R Z7447 u16 16) u28 28),(R u65 Z64 65)⟩,⟨(R Z943 u27 27),(R Z4770 u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1819,Z5593,Z1819,Z1819⟩,⟨Z2741,(R Z6819 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z315 7),Z4067,(R Z7590 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z4916 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5726 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6912,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4370,(R Z7763 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5116 u84 84) u102 102),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2208,Z6078,Z2208,Z2208⟩,⟨Z3445,(R Z7073 u16 16),Z3445,Z3445⟩⟩,⟨⟨Z703,(R Z4554 u107 107),Z703,Z703⟩,⟨(R Z1658 u128 128),(R (R Z5259 u102 102) u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R Z6694 u116 116),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,⟨Z3651,(R Z7251 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R Z7474 u16 16),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1030,(R Z4821 u76 76),Z1030,Z1030⟩,⟨Z1835,(R Z5619 u107 107),Z1835,Z1835⟩,⟨Z2838,(R (R Z6846 u28 28) u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z332 71),Z4099,(R Z7628 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z4989,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z5766,Z2030,Z2030⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6948,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4400,(R Z7810 u116 116),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1496 u125 125),(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2258,Z6246,Z2258,Z2258⟩,⟨Z3517,(R Z7097 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z748 71),(R Z4604 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z5299 u117 117),Z1712,Z1712⟩,⟨Z2579,Z6741,Z2579,Z2579⟩,⟨Z3707,(R Z7293 u16 16),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R (R Z7360 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4695 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u102 102),(R (R Z5533 u102 102) u107 107),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2632,(R Z6786 u16 16),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3999 u76 76),(R Z7510 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1089,(R (R Z4854 u76 76) u102 102),Z1089,Z1089⟩,⟨(R Z1870 u116 116),Z5664,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2940 57),Z6875,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z387,(R (R Z4154 u84 84) u107 107),Z7699,Z387⟩,⟨(R Z1229 u84 84),Z5034,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2131 u107 107),(R Z5833 u117 117),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3355,(R Z6997 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z649,Z4446,Z649,Z649⟩,⟨(R u127 Z1583 127),(R Z5178 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2325,Z6434,Z2325,Z2325⟩,⟨Z3569,(R Z7156 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R (R Z7413 u16 16) u28 28),(R u1 Z36 1)⟩,⟨Z897,(R (R Z4751 u76 76) u84 84),Z897,Z897⟩,⟨Z1788,(R Z5562 u117 117),Z1788,Z1788⟩,⟨Z2680,Z6807,Z2680,Z2680⟩⟩,⟨⟨Z294,(R (R Z4035 u76 76) u117 117),(R Z7562 u116 116),Z294⟩,⟨Z1115,(R Z4881 u76 76),Z1115,Z1115⟩,⟨Z1934,Z5696,Z1934,Z1934⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6895,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4212 u102 102),(R (R Z7746 u28 28) u116 116),(R u26 Z443 26)⟩,⟨(R u91 Z1369 91),(R (R Z5069 u84 84) u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2180,Z6010,Z2180,Z2180⟩,⟨Z3415,(R Z7051 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z687,(R Z4516 u102 102),Z687,Z687⟩,⟨Z1634,Z5241,Z1634,Z1634⟩,⟨(R u48 Z2403 48),Z6602,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3618,(R Z7198 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7455 u16 16),(R u65 Z68 65)⟩,⟨Z971,(R Z4776 u76 76),Z971,Z971⟩,⟨Z1823,(R (R Z5599 u102 102) u107 107),Z1823,Z1823⟩,⟨(R u62 Z2777 62),(R Z6829 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4076,(R Z7594 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z4931,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5738 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6932 u16 16),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z497,Z4376,Z7776,Z497⟩,⟨Z1461,(R Z5121 u84 84),Z1461,Z1461⟩,⟨(R u48 Z2243 48),Z6102,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3452,(R Z7077 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z719 7),Z4567,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R (R Z5264 u102 102) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6717,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3661,Z7259,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z162,Z3923,(R Z7478 u16 16),Z162⟩,⟨Z1046,(R Z4828 u76 76),Z1046,Z1046⟩,⟨Z1839,Z5626,Z1839,Z1839⟩,⟨(R u127 (R u120 Z2856 120) 127),Z6857,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4107 u117 117),(R Z7641 u116 116),(R u7 Z337 7)⟩,⟨Z1183,Z4997,Z1183,Z1183⟩,⟨(R u48 Z2041 48),Z5781,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6955,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z609,(R Z4408 u117 117),Z7824,Z609⟩,⟨(R u126 Z1530 126),(R (R (R Z5144 u84 84) u102 102) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2266,(R Z6294 u16 16),Z2266,Z2266⟩,⟨Z3524,Z7107,Z3524,Z3524⟩⟩,⟨⟨Z798,(R Z4616 u107 107),Z798,Z798⟩,⟨Z1718,Z5509,Z1718,Z1718⟩,⟨(R Z2586 u58 58),(R Z6749 u16 16),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3713,(R Z7298 u16 16),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R Z7303 u16 16),(R u1 Z4 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R Z4636 u117 117),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1734,Z5515,Z1734,Z1734⟩,⟨(R Z2610 u116 116),Z6759,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z180,(R Z3975 u76 76),(R (R Z7488 u16 16) u116 116),Z180⟩,⟨Z1070,(R Z4836 u76 76),Z1070,Z1070⟩,⟨Z1849,(R Z5643 u117 117),Z1849,Z1849⟩,⟨(R u120 Z2907 120),Z6864,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4123 u84 84),Z7661,(R u71 Z361 71)⟩,⟨(R Z1205 u56 56),(R Z5007 u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5794 u107 107),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3322,(R Z6972 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z626,Z4423,(R Z7844 u116 116),Z626⟩,⟨(R u126 Z1546 126),(R (R Z5153 u84 84) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6334 u16 16),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3531,Z7122,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,(R Z7386 u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4734 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1764 u102 102),(R Z5540 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2658,(R (R Z6791 u16 16) u116 116),Z2658,Z2658⟩⟩,⟨⟨Z247,(R (R Z4008 u76 76) u102 102),Z7518,Z247⟩,⟨(R Z1101 u30 30),(R Z4863 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1897,(R Z5672 u107 107),Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4170 u84 84),Z7718,(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5049,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5954,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3375,Z7016,Z3375,Z3375⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4464,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u91 Z1591 91),(R (R Z5188 u84 84) u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2342 u125 125),Z6510,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3594,(R Z7165 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R (R Z7421 u16 16) u116 116),(R u1 Z41 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4758 u76 76) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1797,Z5579,Z1797,Z1797⟩,⟨(R Z2689 u56 56),Z6812,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4044 u76 76),(R Z7578 u28 28),(R u7 Z302 7)⟩,⟨Z1124,(R Z4896 u76 76),Z1124,Z1124⟩,⟨(R Z1948 u46 46),(R Z5709 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3032 57),Z6900,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 Z456 26),Z4231,(R (R Z7752 u28 28) u116 116),(R u26 Z456 26)⟩,⟨(R u91 Z1378 91),(R Z5105 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2194,Z6031,Z2194,Z2194⟩,⟨Z3428,Z7063,Z3428,Z3428⟩⟩,⟨⟨Z693,(R Z4532 u102 102),Z693,Z693⟩,⟨Z1644,(R Z5249 u107 107),Z1644,Z1644⟩,⟨(R u127 Z2441 127),Z6634,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3635,Z7204,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R Z7465 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R Z4813 u76 76),Z980,Z980⟩,⟨Z1828,(R Z5608 u107 107),Z1828,Z1828⟩,⟨(R u62 Z2792 62),(R Z6837 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4084,Z7612,(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z4975 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R (R Z5748 u102 102) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3205 126),(R Z6938 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z519 u27 27),Z4384,Z7784,(R Z519 u27 27)⟩,⟨Z1475,(R (R Z5129 u84 84) u107 107),Z1475,Z1475⟩,⟨(R u48 Z2248 48),Z6154,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3498,Z7083,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z733 71),Z4582,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z5275,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z6724,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,(R Z7276 u116 116),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R Z7322 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4676,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,(R Z5523 u107 107),Z1740,Z1740⟩,⟨Z2618,Z6766,Z2618,Z2618⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z3982 u76 76),Z7497,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1075 u117 117),(R Z4843 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1857,(R (R Z5654 u102 102) u107 107),Z1857,Z1857⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6868,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4139 u84 84),Z7674,(R u71 Z365 71)⟩,⟨Z1210,Z5016,Z1210,Z1210⟩,⟨(R u57 Z2095 57),(R Z5809 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3327,(R Z6980 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z632,Z4430,Z632,Z632⟩,⟨Z1556,(R (R Z5160 u84 84) u107 107),Z1556,Z1556⟩,⟨Z2310,(R Z6362 u28 28),Z2310,Z2310⟩,⟨Z3546,(R Z7133 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,(R Z7399 u16 16),(R u65 Z29 65)⟩,⟨(R u26 Z869 26),(R (R Z4740 u76 76) u102 102),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1770,(R Z5547 u117 117),Z1770,Z1770⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6796 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z270,(R (R Z4016 u76 76) u107 107),(R (R Z7529 u28 28) u116 116),Z270⟩,⟨Z1106,(R (R Z4870 u76 76) u107 107),Z1106,Z1106⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5678 u107 107),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2951 121),Z6888,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4184 u84 84),(R Z7732 u116 116),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5061 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,Z5982,Z2164,Z2164⟩,⟨Z3384,(R Z7025 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4484,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u127 (R u91 Z1597 91) 127),Z5225,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R Z2347 u125 125),(R Z6546 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3608,(R Z7188 u16 16),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R Z7438 u16 16),(R u1 Z45 1)⟩,⟨Z940,(R (R Z4763 u76 76) u84 84),Z940,Z940⟩,⟨(R Z1816 u107 107),(R Z5589 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2729,(R Z6816 u116 116),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z308 7),Z4055,(R Z7586 u116 116),(R u7 Z308 7)⟩,⟨Z1128,(R Z4911 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1984 7),(R (R Z5719 u102 102) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6906,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z473,(R Z4240 u117 117),(R (R Z7757 u28 28) u116 116),Z473⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5111 u84 84) u117 117),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2204,(R Z6062 u28 28),Z2204,Z2204⟩,⟨Z3439,(R Z7070 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z700,(R Z4546 u102 102),Z700,Z700⟩,⟨(R Z1655 u128 128),(R Z5254 u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6675,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3645,Z7227,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R Z7470 u16 16),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R (R Z4817 u76 76) u107 107),Z989,Z989⟩,⟨Z1832,(R Z5613 u117 117),Z1832,Z1832⟩,⟨(R u126 Z2816 126),(R Z6842 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4091,Z7620,(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z4981,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z5759 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3209 126),(R Z6942 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z550,Z4392,Z7799,Z550⟩,⟨Z1487,(R (R Z5134 u84 84) u117 117),Z1487,Z1487⟩,⟨(R u48 Z2253 48),Z6202,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3505,Z7091,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z742 71),(R Z4592 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5288 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2572,Z6735,Z2572,Z2572⟩,⟨Z3690,Z7282,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R Z7355 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),Z4687,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1753,(R Z5528 u117 117),Z1753,Z1753⟩,⟨Z2623,(R Z6782 u16 16),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3995 u76 76),Z7505,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z4849 u76 76) u102 102),Z1082,Z1082⟩,⟨(R Z1867 u116 116),(R (R Z5659 u102 102) u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z6872 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4150 u84 84),(R Z7683 u116 116),(R u71 Z369 71)⟩,⟨(R u120 Z1223 120),(R (R Z5025 u107 107) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2119 121),Z5826,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R Z6990 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z644,(R Z4435 u107 107),Z644,Z644⟩,⟨(R u91 Z1580 91),(R Z5167 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2319 u46 46),(R Z6411 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3564,Z7146,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3800,(R Z7405 u16 16),(R u65 Z33 65)⟩,⟨(R u26 Z879 26),(R Z4746 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1779,(R Z5557 u107 107),Z1779,Z1779⟩,⟨Z2674,(R Z6804 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z285,(R Z4027 u76 76),Z7546,Z285⟩,⟨Z1112,(R Z4877 u76 76),Z1112,Z1112⟩,⟨Z1928,Z5685,Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4208,(R Z7741 u28 28),(R u65 Z431 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5065 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2173,Z5998,Z2173,Z2173⟩,⟨Z3390,(R Z7038 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z683,Z4506,Z683,Z683⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5236 u102 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6562 u28 28) u116 116),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3614,(R Z7193 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R (R Z7449 u16 16) u28 28),(R u65 Z65 65)⟩,⟨(R u91 Z958 91),(R (R Z4773 u76 76) u102 102),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1820,(R Z5594 u117 117),Z1820,Z1820⟩,⟨Z2743,Z6822,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z316 7),Z4068,(R Z7591 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z4917 u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5727 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z6917 u16 16),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4371,(R (R Z7764 u28 28) u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1427 91),(R Z5117 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2209,Z6082,Z2209,Z2209⟩,⟨Z3446,(R Z7074 u16 16),Z3446,Z3446⟩⟩,⟨⟨Z704,(R Z4556 u107 107),Z704,Z704⟩,⟨Z1659,(R Z5260 u102 102),Z1659,Z1659⟩,⟨(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R Z6702 u116 116),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u16 16) u46 46) 48) u64 64)⟩,⟨Z3653,(R Z7253 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7475 u16 16),Z141⟩,⟨Z1032,(R (R Z4822 u76 76) u117 117),Z1032,Z1032⟩,⟨Z1836,(R Z5620 u107 107),Z1836,Z1836⟩,⟨(R Z2848 u56 56),(R Z6847 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4100,(R Z7633 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z4991 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2031,Z5774,Z2031,Z2031⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z6949 u28 28),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4403,(R Z7813 u116 116),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1497 u125 125),(R (R Z5140 u84 84) u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u48 Z2259 48),(R Z6254 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3519,Z7100,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4607 u107 107) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1713,Z5301,Z1713,Z1713⟩,⟨(R Z2581 u58 58),Z6742,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3708,(R Z7294 u16 16),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7364,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4704,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u102 102),(R Z5534 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2634,(R Z6787 u16 16),Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4000 u76 76),(R Z7512 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1092,(R (R (R Z4855 u76 76) u102 102) u117 117),Z1092,Z1092⟩,⟨Z1871,Z5666,Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z6876 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4160 u84 84),Z7706,(R u1 Z389 1)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨Z2136,(R Z5853 u117 117),Z2136,Z2136⟩,⟨Z3357,(R (R Z6999 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z650,Z4450,Z650,Z650⟩,⟨(R u127 (R u91 Z1586 91) 127),(R (R Z5179 u84 84) u117 117),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2330,Z6446,Z2330,Z2330⟩,⟨Z3570,Z7158,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R Z7416 u16 16),(R u1 Z37 1)⟩,⟨Z909,(R (R Z4754 u76 76) u84 84),Z909,Z909⟩,⟨Z1789,Z5564,Z1789,Z1789⟩,⟨Z2681,(R Z6808 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4036 u76 76) u117 117),(R Z7566 u116 116),(R Z295 u102 102)⟩,⟨Z1116,(R Z4889 u76 76),Z1116,Z1116⟩,⟨Z1937,(R Z5698 u117 117),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6896,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u26 Z450 26),Z4214,(R Z7748 u28 28),(R u26 Z450 26)⟩,⟨(R u91 Z1370 91),(R Z5071 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2183,Z6014,Z2183,Z2183⟩,⟨Z3422,(R Z7053 u16 16),Z3422,Z3422⟩⟩,⟨⟨Z689,(R (R Z4518 u102 102) u107 107),Z689,Z689⟩,⟨Z1637,Z5242,Z1637,Z1637⟩,⟨(R u48 Z2406 48),Z6610,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3619,(R Z7199 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R (R Z7459 u16 16) u116 116),(R u65 Z69 65)⟩,⟨Z973,(R Z4778 u76 76),Z973,Z973⟩,⟨Z1824,(R Z5600 u102 102),Z1824,Z1824⟩,⟨(R u62 Z2780 62),Z6831,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4079 u102 102),(R (R Z7595 u28 28) u116 116),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z4932,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R (R Z5739 u102 102) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6933 u16 16),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z500,(R Z4379 u102 102),Z7777,Z500⟩,⟨Z1464,(R (R Z5123 u84 84) u117 117),Z1464,Z1464⟩,⟨Z2244,(R Z6110 u16 16),Z2244,Z2244⟩,⟨Z3454,(R Z7078 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z720 7),Z4568,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),(R Z5266 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),Z6718,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7266,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z163,(R Z3931 u102 102),(R (R Z7481 u16 16) u116 116),Z163⟩,⟨Z1047,(R (R Z4829 u76 76) u107 107),Z1047,Z1047⟩,⟨Z1843,(R Z5628 u117 117),Z1843,Z1843⟩,⟨(R u120 Z2857 120),Z6858,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4108 u117 117),(R Z7646 u28 28),(R u7 Z338 7)⟩,⟨Z1193,(R Z4998 u117 117),Z1193,Z1193⟩,⟨(R u48 Z2045 48),(R Z5784 u117 117),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3317,(R Z6957 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z620,Z4414,(R Z7825 u116 116),Z620⟩,⟨(R u126 Z1535 126),(R (R Z5146 u84 84) u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2282,(R Z6306 u16 16),Z2282,Z2282⟩,⟨Z3525,Z7112,Z3525,Z3525⟩⟩,⟨⟨(R Z805 u76 76),Z4627,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1723,(R Z5510 u102 102),Z1723,Z1723⟩,⟨Z2596,Z6751,Z2596,Z2596⟩,⟨Z3715,(R Z7299 u16 16),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7308,(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4643,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1735,(R Z5517 u117 117),Z1735,Z1735⟩,⟨Z2611,(R Z6762 u116 116),Z2611,Z2611⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3976 u76 76),Z7490,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R (R Z4838 u76 76) u102 102),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1851,Z5645,Z1851,Z1851⟩,⟨(R u120 Z2908 120),Z6865,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4124 u84 84),Z7667,(R u71 Z362 71)⟩,⟨(R Z1206 u56 56),(R (R Z5008 u102 102) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2083,(R Z5802 u107 107),Z2083,Z2083⟩,⟨Z3323,Z6976,Z3323,Z3323⟩⟩,⟨⟨Z628,(R Z4426 u102 102),(R Z7846 u116 116),Z628⟩,⟨(R Z1547 u90 90),(R Z5155 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6335 u16 16),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3533,Z7124,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,Z7387,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z4737 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R Z5542 u107 107),Z1765,Z1765⟩,⟨(R (R Z2660 u116 116) u123 123),Z6793,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z267,(R Z4010 u76 76),(R Z7520 u116 116),Z267⟩,⟨(R Z1102 u30 30),(R (R Z4864 u76 76) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1919 u102 102),(R Z5674 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2946 57),Z6885,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4172 u84 84),Z7719,(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5052 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2160 u58 58),Z5966,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3378,Z7022,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4476,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5222,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R Z2344 u125 125),Z6518,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3595,(R Z7168 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R Z7427 u16 16),(R u1 Z42 1)⟩,⟨(R Z915 u90 90),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1813 u107 107),(R Z5582 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2690,Z6813,Z2690,Z2690⟩⟩,⟨⟨(R u7 Z304 7),(R Z4050 u84 84),Z7581,(R u7 Z304 7)⟩,⟨Z1125,(R (R Z4899 u76 76) u117 117),Z1125,Z1125⟩,⟨(R Z1949 u46 46),(R Z5711 u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3071,(R Z6902 u16 16),Z3071,Z3071⟩⟩,⟨⟨(R u26 Z459 26),Z4232,(R Z7753 u28 28),(R u26 Z459 26)⟩,⟨(R u91 Z1379 91),(R (R Z5106 u84 84) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2196,Z6038,Z2196,Z2196⟩,⟨Z3430,(R Z7066 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z695,(R Z4535 u102 102),Z695,Z695⟩,⟨Z1646,Z5250,Z1646,Z1646⟩,⟨(R u127 Z2443 127),Z6638,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3641,Z7209,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R (R Z7466 u16 16) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z4814 u76 76),Z982,Z982⟩,⟨Z1829,Z5609,Z1829,Z1829⟩,⟨(R Z2795 u56 56),Z6838,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4086 u107 107),Z7613,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z4977,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R Z5755 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),(R Z6939 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4387 u107 107),(R Z7785 u116 116),(R u91 Z531 91)⟩,⟨Z1479,(R Z5130 u84 84),Z1479,Z1479⟩,⟨(R u48 Z2249 48),Z6155,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3500,Z7084,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z736 71),Z4583,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5283 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6725,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,Z7278,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,Z7326,(R u1 Z13 1)⟩,⟨(R u1 Z819 1),(R Z4679 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1741,Z5524,Z1741,Z1741⟩,⟨Z2619,Z6773,Z2619,Z2619⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3983 u76 76),(R Z7499 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1076,(R Z4844 u76 76),Z1076,Z1076⟩,⟨Z1859,(R Z5655 u102 102),Z1859,Z1859⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6869,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4140 u84 84),Z7675,(R u71 Z366 71)⟩,⟨(R u120 Z1212 120),(R Z5017 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2097 57),(R (R Z5812 u107 107) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3328,(R Z6982 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z635,Z4431,Z635,Z635⟩,⟨(R Z1574 u27 27),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2313,Z6386,Z2313,Z2313⟩,⟨Z3547,(R (R Z7135 u28 28) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R Z7400 u16 16),(R u65 Z30 65)⟩,⟨(R u26 Z873 26),(R Z4741 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1771,Z5549,Z1771,Z1771⟩,⟨Z2668,Z6799,Z2668,Z2668⟩⟩,⟨⟨Z271,(R Z4018 u76 76),(R Z7530 u28 28),Z271⟩,⟨Z1107,(R (R Z4871 u76 76) u107 107),Z1107,Z1107⟩,⟨(R Z1923 u117 117),Z5681,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),Z6889,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4199,(R Z7734 u28 28),(R u65 Z427 65)⟩,⟨(R u26 Z1296 26),(R (R Z5062 u84 84) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2166,Z5986,Z2166,Z2166⟩,⟨Z3385,Z7026,Z3385,Z3385⟩⟩,⟨⟨Z679,Z4490,Z679,Z679⟩,⟨(R u127 (R u91 Z1598 91) 127),Z5227,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R u126 Z2380 126),(R Z6550 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3610,(R Z7189 u16 16),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R (R Z7442 u16 16) u116 116),(R u65 Z62 65)⟩,⟨(R Z941 u27 27),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1817 u107 107),Z5590,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2735,Z6817,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z309 7),Z4056,(R Z7588 u28 28),(R u7 Z309 7)⟩,⟨Z1129,(R (R Z4912 u84 84) u107 107),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6909,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z484,Z4247,(R Z7759 u28 28),Z484⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5113 u84 84),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2206,Z6074,Z2206,Z2206⟩,⟨Z3441,(R Z7071 u16 16),Z3441,Z3441⟩⟩,⟨⟨Z701,(R Z4547 u102 102),Z701,Z701⟩,⟨(R Z1656 u128 128),Z5256,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R Z6682 u116 116),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u46 46) 48) u64 64)⟩,⟨Z3647,Z7232,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R Z7471 u16 16),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z996 u28 28),(R Z4818 u76 76),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1833,Z5615,Z1833,Z1833⟩,⟨Z2825,(R Z6843 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),Z4092,(R Z7621 u116 116),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z4982 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5762,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z6944 u16 16) u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z555,Z4398,(R Z7801 u116 116),Z555⟩,⟨Z1490,(R Z5136 u84 84),Z1490,Z1490⟩,⟨(R u48 Z2254 48),Z6210,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3506,(R Z7093 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z745 71),(R Z4598 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z5290,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2573,Z6737,Z2573,Z2573⟩,⟨Z3691,(R Z7285 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R Z7356 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4688,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,Z5530,Z1754,Z1754⟩,⟨Z2629,(R (R Z6783 u16 16) u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3996 u76 76),Z7506,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1086,(R (R (R Z4850 u76 76) u102 102) u107 107),Z1086,Z1086⟩,⟨(R Z1868 u116 116),(R Z5661 u102 102),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2938 57),Z6873,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4152 u84 84),(R Z7691 u28 28),(R u71 Z370 71)⟩,⟨(R u120 Z1224 120),(R Z5027 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),(R Z5828 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R Z6995 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z646,(R Z4436 u107 107),Z646,Z646⟩,⟨Z1581,(R (R Z5168 u84 84) u117 117),Z1581,Z1581⟩,⟨(R Z2320 u46 46),Z6422,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3566,Z7147,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R (R Z7409 u16 16) u116 116),(R u65 Z34 65)⟩,⟨(R u26 Z882 26),(R (R Z4747 u76 76) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1782,Z5560,Z1782,Z1782⟩,⟨Z2675,Z6805,Z2675,Z2675⟩⟩,⟨⟨Z287,(R Z4028 u76 76),Z7552,Z287⟩,⟨Z1113,(R Z4878 u76 76),Z1113,Z1113⟩,⟨Z1930,Z5693,Z1930,Z1930⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R Z4210 u102 102),(R Z7742 u28 28),Z436⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5067 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2175,Z6006,Z2175,Z2175⟩,⟨Z3412,(R Z7043 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z684,Z4508,Z684,Z684⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5237,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2401,Z6578,Z2401,Z2401⟩,⟨Z3615,(R Z7195 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R (R (R Z7451 u16 16) u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u91 Z961 91),(R Z4774 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1821,Z5596,Z1821,Z1821⟩,⟨Z2744,Z6823,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z317 7),Z4071,(R Z7592 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z4919 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R (R Z5728 u102 102) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3120 u123 123) u128 128),Z6920,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),Z4372,(R (R Z7768 u28 28) u116 116),(R Z491 u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5118 u84 84) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2210,(R Z6094 u116 116),Z2210,Z2210⟩,⟨Z3447,(R Z7075 u16 16),Z3447,Z3447⟩⟩,⟨⟨Z705,Z4560,Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5262 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6713,Z2507,Z2507⟩,⟨Z3654,(R Z7254 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z158,Z3881,(R Z7476 u16 16),Z158⟩,⟨Z1038,(R Z4824 u76 76),Z1038,Z1038⟩,⟨Z1837,(R (R Z5621 u107 107) u117 117),Z1837,Z1837⟩,⟨(R (R Z2849 u56 56) u63 63),Z6850,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z334,Z4103,Z7637,Z334⟩,⟨(R u71 Z1175 71),Z4992,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2032 48),(R Z5775 u117 117),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6953,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z599,Z4404,(R Z7815 u116 116),Z599⟩,⟨(R Z1498 u125 125),(R (R Z5142 u84 84) u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u48 Z2260 48),Z6262,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3521,Z7101,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R Z4614 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1714,Z5305,Z1714,Z1714⟩,⟨(R Z2582 u58 58),Z6743,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3710,(R Z7295 u16 16),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7377,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4715 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u102 102),(R Z5536 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2651,(R Z6788 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4002 u76 76),Z7513,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1095,(R (R Z4857 u76 76) u102 102),Z1095,Z1095⟩,⟨Z1879,Z5667,Z1879,Z1879⟩,⟨(R u57 Z2942 57),(R Z6879 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4166 u84 84),Z7712,(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5043 u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2145,Z5855,Z2145,Z2145⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩,⟨⟨Z651,Z4452,Z651,Z651⟩,⟨(R u127 Z1588 127),(R Z5181 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2332,Z6470,Z2332,Z2332⟩,⟨Z3589,Z7160,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R Z7417 u16 16),(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4755 u76 76) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1790,Z5572,Z1790,Z1790⟩,⟨Z2682,Z6809,Z2682,Z2682⟩⟩,⟨⟨(R Z296 u102 102),(R Z4041 u76 76),(R Z7568 u28 28),(R Z296 u102 102)⟩,⟨Z1118,(R (R Z4890 u76 76) u117 117),Z1118,Z1118⟩,⟨Z1940,Z5700,Z1940,Z1940⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6897,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 Z452 26),Z4216,(R Z7749 u28 28),(R u26 Z452 26)⟩,⟨(R u91 Z1372 91),(R Z5102 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2185,Z6015,Z2185,Z2185⟩,⟨Z3424,Z7059,Z3424,Z3424⟩⟩,⟨⟨Z690,(R Z4523 u102 102),Z690,Z690⟩,⟨Z1638,(R Z5243 u117 117),Z1638,Z1638⟩,⟨(R u48 Z2408 48),Z6614,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3620,(R (R Z7200 u16 16) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R Z7461 u16 16),(R u65 Z70 65)⟩,⟨Z974,(R Z4779 u76 76),Z974,Z974⟩,⟨Z1825,(R Z5602 u102 102),Z1825,Z1825⟩,⟨(R u62 Z2781 62),Z6832,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4080 u102 102),(R Z7596 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z4967,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5741 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3181 62),(R Z6934 u16 16),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4380 u102 102),(R Z7780 u116 116),(R Z514 u27 27)⟩,⟨(R Z1469 u30 30),(R Z5125 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2245,(R Z6111 u16 16),Z2245,Z2245⟩,⟨Z3456,(R Z7079 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),Z4570,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),Z5269,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z6719,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,Z7267,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z164,Z3966,(R Z7483 u16 16),Z164⟩,⟨Z1049,(R Z4830 u76 76),Z1049,Z1049⟩,⟨Z1845,Z5630,Z1845,Z1845⟩,⟨(R u120 Z2858 120),Z6859,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4115,(R Z7648 u28 28),(R u7 Z340 7)⟩,⟨Z1194,Z5000,Z1194,Z1194⟩,⟨(R Z2053 u56 56),(R Z5790 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3318,(R Z6961 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z621,Z4415,(R Z7828 u116 116),Z621⟩,⟨(R u126 Z1536 126),(R (R Z5148 u84 84) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R Z6310 u16 16) u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3527,Z7113,Z3527,Z3527⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4628,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1724,Z5511,Z1724,Z1724⟩,⟨Z2605,(R Z6754 u28 28),Z2605,Z2605⟩,⟨Z3716,(R Z7300 u16 16),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z7309,(R u1 Z6 1)⟩,⟨Z811,Z4644,Z811,Z811⟩,⟨Z1736,(R Z5521 u102 102),Z1736,Z1736⟩,⟨(R Z2612 u116 116),(R Z6764 u16 16),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z3978 u76 76) u84 84),(R Z7491 u28 28),(R Z189 u76 76)⟩,⟨(R Z1073 u117 117),(R Z4839 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1853,(R Z5648 u117 117),Z1853,Z1853⟩,⟨(R u120 Z2914 120),Z6866,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4134 u84 84),(R Z7671 u116 116),(R u71 Z363 71)⟩,⟨(R Z1207 u56 56),(R Z5010 u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2086 57),(R (R Z5803 u107 107) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,Z6977,Z3325,Z3325⟩⟩,⟨⟨Z629,(R Z4427 u102 102),Z629,Z629⟩,⟨Z1553,(R (R Z5157 u84 84) u107 107),Z1553,Z1553⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z6342 u16 16) u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3534,(R Z7126 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R Z7393 u116 116),(R u65 Z27 65)⟩,⟨Z859,(R Z4738 u76 76),Z859,Z859⟩,⟨Z1766,Z5543,Z1766,Z1766⟩,⟨(R (R Z2661 u116 116) u123 123),Z6794,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z268,(R Z4012 u76 76),Z7521,Z268⟩,⟨Z1103,(R Z4866 u76 76),Z1103,Z1103⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5675 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2947 57),(R Z6886 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4176 u84 84) u117 117),(R Z7721 u116 116),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5059 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5970 u16 16),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3380,Z7023,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4478 u107 107),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u127 Z1594 127),Z5223,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2345 u125 125),(R Z6538 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3596,(R Z7172 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R Z7428 u16 16),(R u1 Z43 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4760 u76 76) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1814,(R Z5587 u102 102),Z1814,Z1814⟩,⟨(R Z2691 u56 56),Z6814,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4051 u84 84),Z7582,(R u7 Z305 7)⟩,⟨Z1126,(R Z4904 u84 84),Z1126,Z1126⟩,⟨Z1977,(R (R Z5713 u102 102) u117 117),Z1977,Z1977⟩,⟨Z3079,Z6903,Z3079,Z3079⟩⟩,⟨⟨(R u26 Z460 26),Z4236,(R Z7754 u28 28),(R u26 Z460 26)⟩,⟨(R u91 Z1384 91),(R Z5109 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2198,Z6047,Z2198,Z2198⟩,⟨Z3433,(R Z7068 u16 16),Z3433,Z3433⟩⟩,⟨⟨Z696,(R (R Z4539 u102 102) u117 117),Z696,Z696⟩,⟨Z1649,Z5252,Z1649,Z1649⟩,⟨(R (R Z2449 u107 107) u112 112),Z6639,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3642,(R Z7217 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R Z7468 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R Z4815 u76 76) u102 102),Z983,Z983⟩,⟨Z1830,Z5611,Z1830,Z1830⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6840 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4087 u107 107),(R Z7616 u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z4979,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z5756 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3207 126),(R Z6940 u16 16),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4388 u107 107),(R Z7792 u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨Z1484,(R Z5132 u84 84),Z1484,Z1484⟩,⟨Z2250,(R Z6175 u16 16),Z2250,Z2250⟩,⟨Z3501,Z7089,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z739 71),Z4584,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z5286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u117 117),Z6726,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3677,Z7280,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,Z7337,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),Z4685,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5526,Z1746,Z1746⟩,⟨Z2620,(R Z6779 u16 16),Z2620,Z2620⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3993 u76 76),Z7501,(R (R Z193 u76 76) u84 84)⟩,⟨Z1077,(R (R Z4845 u76 76) u117 117),Z1077,Z1077⟩,⟨Z1862,(R Z5657 u102 102),Z1862,Z1862⟩,⟨(R (R u120 Z2928 120) u128 128),Z6870,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4142 u84 84),(R Z7676 u116 116),(R u71 Z367 71)⟩,⟨(R u120 Z1217 120),Z5019,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2115 121),Z5823,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3333,Z6986,Z3333,Z3333⟩⟩,⟨⟨Z637,Z4432,Z637,Z637⟩,⟨(R Z1577 u63 63),(R (R Z5163 u84 84) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2316 u46 46),(R Z6394 u116 116),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3550,Z7139,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R (R Z7401 u16 16) u28 28),(R u65 Z31 65)⟩,⟨(R u26 Z875 26),(R (R Z4742 u76 76) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1773,(R Z5553 u107 107),Z1773,Z1773⟩,⟨Z2669,Z6800,Z2669,Z2669⟩⟩,⟨⟨Z272,(R Z4020 u76 76),Z7533,Z272⟩,⟨Z1108,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1108,Z1108⟩,⟨Z1925,Z5682,Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z6890,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4200,(R Z7735 u28 28),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5063 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2167,(R Z5990 u28 28),Z2167,Z2167⟩,⟨Z3386,(R Z7032 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z680,Z4494,Z680,Z680⟩,⟨Z1606,(R Z5231 u117 117),Z1606,Z1606⟩,⟨(R u126 Z2384 126),(R Z6554 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3611,(R Z7191 u16 16),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R (R Z7446 u16 16) u28 28),(R u65 Z63 65)⟩,⟨(R Z942 u27 27),(R (R Z4766 u76 76) u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨Z2740,Z6818,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z312 7),Z4066,(R Z7589 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),(R Z4915 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R (R Z5723 u102 102) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6911,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4248,(R (R Z7761 u28 28) u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5115 u84 84),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2207,Z6075,Z2207,Z2207⟩,⟨Z3443,(R (R Z7072 u16 16) u28 28),Z3443,Z3443⟩⟩,⟨⟨Z702,(R Z4548 u102 102),Z702,Z702⟩,⟨(R Z1657 u128 128),(R Z5258 u102 102),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),Z6690,(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3649,Z7242,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R (R Z7472 u16 16) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,(R Z4820 u76 76),Z1023,Z1023⟩,⟨Z1834,(R Z5617 u107 107),Z1834,Z1834⟩,⟨Z2837,(R Z6844 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z331 71),Z4098,Z7622,(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z4987 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z5764 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z3257 127),Z6947,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z561,Z4399,Z7808,Z561⟩,⟨(R Z1495 u125 125),(R (R Z5138 u84 84) u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u48 Z2255 48),(R Z6226 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3508,Z7096,Z3508,Z3508⟩⟩,⟨⟨(R u71 Z746 71),(R Z4602 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,Z5298,Z1706,Z1706⟩,⟨Z2576,(R Z6738 u28 28),Z2576,Z2576⟩,⟨Z3696,(R Z7288 u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R Z7358 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4694 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R Z5532 u102 102),Z1758,Z1758⟩,⟨Z2630,(R Z6785 u16 16),Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3998 u76 76),Z7508,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z4853 u76 76) u102 102),Z1088,Z1088⟩,⟨(R Z1869 u116 116),(R Z5663 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2939 57),Z6874,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z386,(R (R Z4153 u84 84) u107 107),(R (R Z7695 u28 28) u116 116),Z386⟩,⟨(R u120 Z1228 120),Z5030,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2128 121),Z5830,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R Z6996 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z647,Z4438,Z647,Z647⟩,⟨Z1582,(R Z5170 u84 84),Z1582,Z1582⟩,⟨Z2323,Z6426,Z2323,Z2323⟩,⟨Z3568,Z7153,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3803,(R Z7412 u16 16),Z35⟩,⟨Z887,(R Z4749 u76 76),Z887,Z887⟩,⟨Z1787,Z5561,Z1787,Z1787⟩,⟨Z2676,Z6806,Z2676,Z2676⟩⟩,⟨⟨Z290,(R Z4032 u76 76),(R Z7555 u116 116),Z290⟩,⟨Z1114,(R (R Z4879 u76 76) u117 117),Z1114,Z1114⟩,⟨Z1931,(R Z5694 u117 117),Z1931,Z1931⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6894,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z440,(R Z4211 u102 102),(R Z7744 u28 28),Z440⟩,⟨(R u91 Z1368 91),(R Z5068 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2177,Z6007,Z2177,Z2177⟩,⟨Z3413,Z7047,Z3413,Z3413⟩⟩,⟨⟨Z686,(R Z4515 u102 102),Z686,Z686⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5238 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2402 48),Z6586,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3616,(R Z7196 u16 16),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R Z7454 u16 16),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R (R Z4775 u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,(R Z5598 u102 102),Z1822,Z1822⟩,⟨Z2772,(R Z6827 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),Z4075,(R Z7593 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z4927,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5730 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6926,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4374,Z7770,(R (R Z492 u76 76) u90 90)⟩,⟨Z1447,(R Z5119 u84 84),Z1447,Z1447⟩,⟨Z2242,Z6098,Z2242,Z2242⟩,⟨Z3451,(R Z7076 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z716 7),Z4566,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R Z5263 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z6716 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3658,(R (R Z7255 u28 28) u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z161,Z3919,(R (R Z7477 u16 16) u116 116),Z161⟩,⟨Z1044,(R Z4826 u76 76),Z1044,Z1044⟩,⟨Z1838,(R Z5623 u107 107),Z1838,Z1838⟩,⟨(R (R Z2850 u56 56) u63 63),Z6856,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4104,Z7639,(R u7 Z335 7)⟩,⟨Z1182,Z4996,Z1182,Z1182⟩,⟨(R u48 Z2035 48),Z5777,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6954,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z602,(R Z4407 u117 117),Z7823,Z602⟩,⟨(R Z1499 u125 125),(R (R Z5143 u84 84) u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u48 Z2261 48),Z6270,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3522,(R Z7105 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z787,(R Z4615 u107 107),Z787,Z787⟩,⟨Z1717,(R Z5308 u117 117),Z1717,Z1717⟩,⟨(R Z2585 u58 58),(R Z6746 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3712,(R (R Z7297 u16 16) u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,Z7383,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4716 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R Z5537 u102 102),Z1762,Z1762⟩,⟨Z2652,(R Z6789 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4004 u76 76),Z7515,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z4859 u76 76) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1893,(R Z5668 u117 117),Z1893,Z1893⟩,⟨(R u57 Z2943 57),(R Z6881 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4167 u84 84),Z7713,(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5045,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2151,(R Z5858 u117 117),Z2151,Z2151⟩,⟨Z3372,Z7004,Z3372,Z3372⟩⟩,⟨⟨Z652,(R Z4455 u117 117),Z652,Z652⟩,⟨(R u127 Z1589 127),(R (R Z5183 u84 84) u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2334,Z6471,Z2334,Z2334⟩,⟨Z3591,(R Z7161 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R Z7418 u16 16),(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4756 u76 76) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1791,(R Z5573 u117 117),Z1791,Z1791⟩,⟨Z2686,Z6810,Z2686,Z2686⟩⟩,⟨⟨(R Z297 u102 102),(R Z4042 u76 76),Z7572,(R Z297 u102 102)⟩,⟨Z1121,(R Z4892 u76 76),Z1121,Z1121⟩,⟨Z1943,(R Z5703 u117 117),Z1943,Z1943⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z453,Z4224,(R Z7750 u28 28),Z453⟩,⟨(R u91 Z1373 91),(R Z5103 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2187,(R Z6022 u116 116),Z2187,Z2187⟩,⟨Z3425,Z7061,Z3425,Z3425⟩⟩,⟨⟨Z691,(R Z4524 u102 102),Z691,Z691⟩,⟨Z1640,(R Z5247 u102 102),Z1640,Z1640⟩,⟨Z2412,Z6618,Z2412,Z2412⟩,⟨Z3632,(R Z7201 u16 16),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R Z7462 u16 16),(R u65 Z71 65)⟩,⟨Z976,(R (R Z4780 u76 76) u117 117),Z976,Z976⟩,⟨Z1826,(R (R Z5604 u102 102) u117 117),Z1826,Z1826⟩,⟨(R u62 Z2789 62),Z6833,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4082,Z7599,(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z4968 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R (R Z5743 u102 102) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z6936 u16 16) u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z515,Z4382,Z7782,Z515⟩,⟨(R Z1470 u30 30),(R (R Z5127 u84 84) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2246,Z6114,Z2246,Z2246⟩,⟨Z3458,(R (R Z7080 u16 16) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R Z4575 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z5271,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6720,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,Z7272,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z165,Z3967,(R (R Z7484 u16 16) u116 116),Z165⟩,⟨Z1051,(R Z4832 u76 76),Z1051,Z1051⟩,⟨Z1846,(R Z5639 u117 117),Z1846,Z1846⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z6861 u116 116),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4116,(R (R Z7650 u28 28) u116 116),(R u7 Z341 7)⟩,⟨Z1199,(R (R Z5003 u102 102) u107 107),Z1199,Z1199⟩,⟨(R u120 Z2062 120),(R Z5791 u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3319,Z6965,Z3319,Z3319⟩⟩,⟨⟨Z623,Z4416,(R Z7830 u116 116),Z623⟩,⟨(R u126 Z1541 126),(R Z5151 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z6311 u16 16) u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3528,Z7114,Z3528,Z3528⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z4631,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1726,(R Z5512 u107 107),Z1726,Z1726⟩,⟨(R Z2607 u116 116),Z6757,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3719,(R Z7301 u16 16),Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37422 ok37422)
