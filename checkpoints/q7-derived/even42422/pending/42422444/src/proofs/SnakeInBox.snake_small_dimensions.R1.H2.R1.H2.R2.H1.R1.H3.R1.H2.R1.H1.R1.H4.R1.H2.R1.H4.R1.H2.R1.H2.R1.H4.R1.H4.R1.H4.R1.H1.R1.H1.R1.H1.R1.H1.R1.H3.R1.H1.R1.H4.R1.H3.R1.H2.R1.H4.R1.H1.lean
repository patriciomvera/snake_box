import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s31325 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1116978478823964700) (lf 972881985465417790) (lf 286725)) (node (lf 1026915284114751620) (lf 1026930672914726952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315529797) (lf 134702523645972) (lf 7315529797) (lf 7315529797)) (node (lf 15973613744) (lf 738671705165398036) (lf 15973613744) (lf 15973613744))) (node (node (lf 221195) (lf 1035927976698888203) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 1026915279752052780) (lf 16040468655) (lf 16040468655)) (node (lf 103367511405016791359471638) (lf 5460866824533992112136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204243140798) (lf 7969732112650693017622) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 14161191059) (lf 1008926172627337306) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 1035933474257272896) (lf 16644571321) (lf 16644571321)) (node (lf 123160135155868) (lf 828759097586614280) (lf 123160135155868) (lf 123160135155868)) (node (lf 3359031) (lf 792723697592205344) (lf 3359031) (lf 3359031))) (node (node (lf 103914386186389) (lf 8265042150715703230492) (lf 103914386186389) (lf 103914386186389)) (node (lf 6778691653) (lf 1144039658134208596) (lf 6778691653) (lf 6778691653)) (node (lf 61029808136231) (lf 7231817308207136849932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 7674728330355460833316) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1204363) (lf 123154362794024) (lf 1071971072872398928) (lf 1204363)) (node (lf 26940786663433) (lf 139646433148968) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 1103473179177041956) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 7305649324896429572116) (lf 2040053) (lf 2040053))) (node (node (lf 702640716170477700) (lf 109960223178824) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11215908654132681310224) (lf 864791189785149494) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426865737) (lf 828743704423596040) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 891813891356016662) (lf 3326217) (lf 3326217))) (node (node (lf 10470203524) (lf 1144037459715145824) (lf 10470203524) (lf 10470203524)) (node (lf 96114251527134608588390430) (lf 8486529200181396406336) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144037465621479630) (lf 7969849198544423469064) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3547567) (lf 104465953177632) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 1116978477548617756) (lf 2080595991) (lf 2080595991)) (node (lf 927851487757353094) (lf 1117019159478976598) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 6493992581253686394892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375481) (lf 891813892429758502) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9463472261) (lf 94563637493771) (lf 8191327254005001420868) (lf 9463472261)) (node (lf 24741897609229) (lf 7379517379178834346028) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448521) (lf 1103496269055787046) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 891813891221798932) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433735) (lf 119855827861588) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 1026920777310175286) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 7969669054559328321544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 8191327228716233981974) (lf 3375389) (lf 3375389))) (node (node (lf 5972877333) (lf 864776894657396764) (lf 5972877333) (lf 5972877333)) (node (lf 175926223028272) (lf 1117002666804428872) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179345) (lf 8191291192222633558024) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539277) (lf 999910174259494944) (lf 3539277) (lf 3539277))) (node (node (lf 53330676293661) (lf 819749693805658152) (lf 53330676293661) (lf 53330676293661)) (node (lf 12101460473106039095364) (lf 9372063005305799114848) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15973761226) (lf 936849886958714892) (lf 15973761226) (lf 15973761226)) (node (lf 3359103) (lf 7969930279830390702118) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 1122439) (lf 1122439)) (node (lf 846771849111306380) (lf 900814489111822380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 134704134553680) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 8781559987581718446100) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 119855827861590) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 8486529194683838267446) (lf 100617327796375) (lf 100617327796375)) (node (lf 990912328639266970) (lf 6493992579054663139336) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 7453250302382673575962) (lf 3457321) (lf 3457321))) (node (node (lf 120407060603027) (lf 7084369465202851627036) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644359235) (lf 119852807929940) (lf 6644359235) (lf 6644359235)) (node (lf 1859747) (lf 7674512144379207122956) (lf 1859747) (lf 1859747)) (node (lf 3440987) (lf 7010555471708161441828) (lf 3440987) (lf 3440987))) (node (node (lf 15235080355) (lf 1035927976698888232) (lf 15235080355) (lf 15235080355)) (node (lf 14564335817) (lf 1103490769484300296) (lf 14564335817) (lf 14564335817)) (node (lf 2089199) (lf 828744804740546580) (lf 2089199) (lf 2089199)) (node (lf 819740903416971292) (lf 891813893100847152) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 286739) (lf 94567328481320) (lf 909834889216999492) (lf 286739)) (node (lf 56628540153895) (lf 5772050472) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124504285802479684) (lf 1103472078725873686) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 203417570787410) (lf 101165002129428) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1269899) (lf 900825487650652224) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 8265123224305089069100) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 6124949611188743929864) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 7305658333195195957270) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 1035947767908483083) (lf 14161240211) (lf 14161240211)) (node (lf 172627486654490) (lf 1008911876090413120) (lf 172627486654490) (lf 172627486654490)) (node (lf 53332690001999) (lf 7969786148149640167432) (lf 53332690001999) (lf 53332690001999)) (node (lf 3359035) (lf 972867685371379744) (lf 3359035) (lf 3359035))) (node (node (lf 121506572181645) (lf 9371846795140289593372) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 1008926169741606998) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400238163494748198) (lf 7969687071156861091852) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162479) (lf 7969903257133114802212) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597587) (lf 126452897726504) (lf 7453367415764194721854) (lf 1597587)) (node (lf 1333091880732491784) (lf 1117012562409111592) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966989007) (lf 1103486373316771876) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 6494001592850987663380) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 1026930672914726919) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 9150449851752004452406) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288969) (lf 7453151213295266594824) (lf 6510288969) (lf 6510288969)) (node (lf 3162383) (lf 999900282413105174) (lf 3162383) (lf 3162383))) (node (node (lf 3691241495) (lf 1117018059967332363) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117039) (lf 9372062987713613070400) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144036915530023070) (lf 7969876220142187741192) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293511) (lf 114361557975072) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 8486484144393913319452) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 8486511200076538052698) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040039) (lf 828753600296828940) (lf 2040039) (lf 2040039)) (node (lf 3473785) (lf 999900283486847014) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000375941) (lf 94567328825388) (lf 8781623065464292442182) (lf 10000375941)) (node (lf 97318390292645) (lf 8412535047308448284716) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206673) (lf 1103486374122078256) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 1071957876316946452) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 123154362794068) (lf 1695919) (lf 1695919)) (node (lf 1396180759832092694) (lf 981884780365398070) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 12765570287405265141786) (lf 7453178234893030866952) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522845) (lf 855768595756744730) (lf 3522845) (lf 3522845))) (node (node (lf 2214764553) (lf 981870486713860124) (lf 2214764553) (lf 2214764553)) (node (lf 106115691421873) (lf 9150566955237920948296) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958095056) (lf 5534689831825006821388) (lf 123709958095056) (lf 123709958095056)) (node (lf 3342673) (lf 828753601907441700) (lf 3342673) (lf 3342673))) (node (node (lf 1335331) (lf 94563771711528) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 1103458883646619656) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857051963562) (lf 7305793435686459179020) (lf 130857051963562) (lf 130857051963562)) (node (lf 3506559) (lf 7969786166841337839658) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122313) (lf 900819990092513334) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 8412616112101741101100) (lf 3288719399) (lf 3288719399)) (node (lf 12544200348022960848916) (lf 1103490773510832196) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2089087) (lf 7453178242589612261398) (lf 2089087) (lf 2089087))) (node (node (lf 11879456905) (lf 123151745466379) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 9371981917422762115126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 7453223270889304653832) (lf 6241869909) (lf 6241869909)) (node (lf 3309867) (lf 891813891624452122) (lf 3309867) (lf 3309867))) (node (node (lf 981870491076804746) (lf 8264961085922410414108) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161584323) (lf 136347495612500) (lf 14161584323) (lf 14161584323)) (node (lf 1603340847750594596) (lf 5682272791614206427148) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3277151) (lf 7969786163542802956324) (lf 3277151) (lf 3277151))) (node (node (lf 2751766563) (lf 105558753935400) (lf 2751766563) (lf 2751766563)) (node (lf 7969930299079227113608) (lf 1103503963624030216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718415) (lf 7674521155976508391444) (lf 17114718415) (lf 17114718415)) (node (lf 85767544340491) (lf 7453340386469849055280) (lf 85767544340491) (lf 85767544340491))))) (node (node (node (node (lf 1106053) (lf 109960223064104) (lf 1071964475802632260) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 126450682986536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 1103500666028621846) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 909808493555613716) (lf 2007219) (lf 2007219))) (node (node (lf 3020038157) (lf 1026926274868150279) (lf 3020038157) (lf 3020038157)) (node (lf 35737416622125) (lf 9150593961442522431532) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769431) (lf 7453115184498247565320) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326211) (lf 7453250300183650320406) (lf 3326211) (lf 3326211))) (node (node (lf 5704491029) (lf 1026943867054456839) (lf 5704491029) (lf 5704491029)) (node (lf 12684992669) (lf 1144019866924793920) (lf 12684992669) (lf 12684992669)) (node (lf 105785658228184424664121374) (lf 909828288926007304) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506491) (lf 909818389160312864) (lf 3506491) (lf 3506491))) (node (node (lf 990895282651873420) (lf 1026906483659014172) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 47833655337027) (lf 1144034160575987798) (lf 47833655337027) (lf 47833655337027)) (node (lf 16577847527) (lf 792710503452639244) (lf 16577847527) (lf 16577847527)) (node (lf 3342703) (lf 7453250308979743342630) (lf 3342703) (lf 3342703)))) (node (node (node (lf 872488965) (lf 139647037456424) (lf 7674755366246876266558) (lf 872488965)) (node (lf 10994466657705893576714) (lf 1117015860944044072) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 1103500666968145956) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 7674593213570546450452) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 1035937872303685643) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 8043681236124437119030) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007624) (lf 8781316786604770230280) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326223) (lf 7674728322658879438870) (lf 3326223) (lf 3326223))) (node (node (lf 100615985488019) (lf 1117019160485757030) (lf 100615985488019) (lf 100615985488019)) (node (lf 864796144030826654) (lf 1026930672914825288) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 7969885227341442498568) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490121) (lf 909831583300042784) (lf 3490121) (lf 3490121))) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 9371972930014716657754) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876169) (lf 7969759128750899150860) (lf 1876169) (lf 1876169)) (node (lf 3219847) (lf 7305793449980110340134) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 1008900883859898412) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 864785692092792876) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1103496269726875696) (lf 6107603027) (lf 6107603027)) (node (lf 25233924184) (lf 7453367392674450538516) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214731789) (lf 125353654517844) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 1116992771199778870) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 101164196823048) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162407) (lf 936833390257373210) (lf 3162407) (lf 3162407))) (node (node (lf 1261056276323024916) (lf 1144000075715117084) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115624304824) (lf 9150593976835685220424) (lf 106115624304824) (lf 106115624304824)) (node (lf 6913040483) (lf 6124985642184786214924) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 8781397866791225835556) (lf 3473749) (lf 3473749))) (node (node (lf 2886000675) (lf 1035922479140667432) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 134699301470216) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 7674755338759085572108) (lf 1957999) (lf 1957999)) (node (lf 126452897726475) (lf 7453367404769078444074) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 79174032212100) (lf 100064886964278) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 94563772039212) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 1103500669249847366) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563509310) (lf 101165136347158) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1204243) (lf 125351037157387) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 8265042170506912530496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794717) (lf 7010510420318724866056) (lf 794717) (lf 794717)) (node (lf 3244337) (lf 7453340374375221149722) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236557) (lf 864776895999770652) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 1035947767908483156) (lf 15235342531) (lf 15235342531)) (node (lf 15369789637) (lf 7453160222693544607756) (lf 15369789637) (lf 15369789637)) (node (lf 3440993) (lf 909828290805055524) (lf 3440993) (lf 3440993))) (node (node (lf 6778331173) (lf 1026926274868150312) (lf 6778331173) (lf 6778331173)) (node (lf 14698537163) (lf 1103489670241091596) (lf 14698537163) (lf 14698537163)) (node (lf 17114718415) (lf 6125012668180596998164) (lf 17114718415) (lf 17114718415)) (node (lf 981870489734168604) (lf 7969876242132420296752) (lf 981870489734168604) (lf 981870489734168604))))) (node (node (node (node (lf 1597573) (lf 5637472267) (lf 999907981276201030) (lf 1597573)) (node (lf 1035927981531652230) (lf 123151745466408) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 134703730999328) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 6125057704176870785044) (lf 1859795) (lf 1859795))) (node (node (lf 95117487743109) (lf 1116998269764829248) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416572945) (lf 9371981911925203976236) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120901719) (lf 666607513789169672) (lf 8120901719) (lf 8120901719)) (node (lf 3383707) (lf 7674638250666331865110) (lf 3383707) (lf 3383707))) (node (node (lf 85771907383428) (lf 1035951066443415563) (lf 85771907383428) (lf 85771907383428)) (node (lf 8523358271) (lf 9150566950839874437184) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862863) (lf 1071957875511640072) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375425) (lf 882802288551657504) (lf 3375425) (lf 3375425))) (node (node (lf 2214846491) (lf 981870486714236956) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 1144037459110920278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 909804095509102604) (lf 15503777959) (lf 15503777959)) (node (lf 3424627) (lf 7453277330577507614758) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 864785690750451723) (lf 7969885260326791331908) (lf 2483134469)) (node (lf 1417261) (lf 1144039658134208552) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1103486373450989606) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 7453277320681902964756) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302667) (lf 1117002668079775816) (lf 1302667) (lf 1302667)) (node (lf 2523172) (lf 9371846809433940754486) (lf 2523172) (lf 2523172)) (node (lf 136354476007624) (lf 6493929528659879837704) (lf 136354476007624) (lf 136354476007624)) (node (lf 3490073) (lf 7674755344256643710998) (lf 3490073) (lf 3490073))) (node (node (lf 100066162565254) (lf 1144050653854679160) (lf 100066162565254) (lf 100066162565254)) (node (lf 9371810785588483047582) (lf 981894675970048072) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600517664) (lf 7969903241739952013320) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391821) (lf 936857579513495584) (lf 3391821) (lf 3391821))) (node (node (lf 4362346527) (lf 9150611967044938924060) (lf 4362346527) (lf 4362346527)) (node (lf 48933703852101) (lf 9150612004428334268512) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040878283) (lf 855785093665898508) (lf 16040878283) (lf 16040878283)) (node (lf 3441021) (lf 7674737338654227218470) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 1035922481355735084) (lf 73735) (lf 73735)) (node (lf 103915460010125) (lf 8412580083304722071596) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 134702926594110) (lf 14698569923) (lf 14698569923)) (node (lf 16711884985) (lf 7969885233938512265236) (lf 16711884985) (lf 16711884985))) (node (node (lf 3288473609) (lf 136347495596043) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 9150566945342316298294) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 972852292208558088) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 828753601236353050) (lf 3309863) (lf 3309863))) (node (node (lf 6107144219) (lf 774704903586414620) (lf 6107144219) (lf 6107144219)) (node (lf 4765294659) (lf 9371972920119112007752) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 7010429357724455305228) (lf 15369789635) (lf 15369789635)) (node (lf 3408215) (lf 7305676355290286866468) (lf 3408215) (lf 3408215))) (node (node (lf 12013838499) (lf 900819985864507432) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 1103478674856214536) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648386740299874350) (lf 6051207677487115059220) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 774704906874748956) (lf 7969903260431649685546) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 109960827576454) (lf 1008906381418037302) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449600047) (lf 1035922479140995116) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 1103503968455868496) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310257855) (lf 999881586956828694) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5570256915) (lf 136347495612427) (lf 5570256915) (lf 5570256915)) (node (lf 136352328261814) (lf 9371846814931498893376) (lf 136352328261814) (lf 136352328261814)) (node (lf 761885) (lf 7674593206973476683784) (lf 761885) (lf 761885)) (node (lf 3424565) (lf 7969903251635556663322) (lf 3424565) (lf 3424565))) (node (node (lf 10478164982626875817996) (lf 9150449837458353291292) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5704818755) (lf 1117015860944044116) (lf 5704818755) (lf 5704818755)) (node (lf 1892455) (lf 6125012663782550487052) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 1071957877390688292) (lf 3375461) (lf 3375461))) (node (node (lf 125905692565667) (lf 109956800512040) (lf 125905692565667) (lf 125905692565667)) (node (lf 7315529803) (lf 1103472078591655956) (lf 7315529803) (lf 7315529803)) (node (lf 1958097) (lf 7305604288900155785236) (lf 1958097) (lf 1958097)) (node (lf 1008892087766876188) (lf 7969903263730184568880) (lf 1008892087766876188) (lf 1008892087766876188)))))) (node (node (node (node (node (lf 548869) (lf 1144000076319801372) (lf 999903583229689918) (lf 548869)) (node (lf 125355399856260) (lf 1035937872303685672) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436383245) (lf 1103489670777962516) (lf 5436383245) (lf 5436383245)) (node (lf 974947) (lf 747678904554356756) (lf 974947) (lf 974947))) (node (node (lf 352267) (lf 1116992772206690358) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 1035922479141011500) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215052822) (lf 5682227753418909384712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203706269886) (lf 6494001593950499291158) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10403111059) (lf 1026940568519524363) (lf 10403111059) (lf 10403111059)) (node (lf 4228210715) (lf 1116998268757901376) (lf 4228210715) (lf 4228210715)) (node (lf 1826911) (lf 7231916385199915925512) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 101166075904032) (lf 3408183) (lf 3408183))) (node (node (lf 103914386186381) (lf 8412616103305648078876) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042021381) (lf 1117019159478976596) (lf 55531042021381) (lf 55531042021381)) (node (lf 65427854647335) (lf 7305604284502109274124) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539301) (lf 7969876235535350530084) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335435) (lf 123151745089547) (lf 999917876880851032) (lf 1335435)) (node (lf 26940786647049) (lf 1008926169741606952) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 1103475378200330276) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 7674584206371291693076) (lf 2007269) (lf 2007269))) (node (node (lf 774698310208405636) (lf 109960491614280) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751783085) (lf 8043645207327418089526) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973385289) (lf 7010429355525432049672) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 909828289865531414) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 1144037459983581280) (lf 1237015) (lf 1237015)) (node (lf 106115691372719) (lf 9150611986836148224064) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708908190) (lf 7305793433487435923464) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457347) (lf 107764488110112) (lf 3457347) (lf 3457347))) (node (node (lf 4228112411) (lf 1144000075715493916) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 1144040757645852758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 828752500785184780) (lf 1892581) (lf 1892581)) (node (lf 3408249) (lf 909828290939273254) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000343173) (lf 94567328809004) (lf 8781623064364780814404) (lf 10000343173)) (node (lf 26941055082509) (lf 819749695819005996) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206735) (lf 1103500667102363686) (lf 15101206735) (lf 15101206735)) (node (lf 17114783927) (lf 909828289731313684) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695879) (lf 119852807913483) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 1035927976699134006) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287955625001034) (lf 8191029983444245594120) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3391773) (lf 738675003700281370) (lf 3391773) (lf 3391773))) (node (node (lf 2214780937) (lf 900805692213231644) (lf 2214780937) (lf 2214780937)) (node (lf 175926223028256) (lf 1144024264971305032) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890961617) (lf 8191327221019652587528) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178833) (lf 1071967769371164704) (lf 3178833) (lf 3178833))) (node (node (lf 6510092321) (lf 864785690750451752) (lf 6510092321) (lf 6510092321)) (node (lf 12101460473106039078920) (lf 9371981942711529554020) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15973761194) (lf 972878683977744396) (lf 15973761194) (lf 15973761194)) (node (lf 3383707) (lf 8191327237512327004198) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 1144008872412823596) (lf 1237127) (lf 1237127)) (node (lf 846773498580074636) (lf 900814489246040108) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12544200349672429731908) (lf 134704671424600) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007229) (lf 7969930269934786052116) (lf 2007229) (lf 2007229))) (node (node (lf 9731940489) (lf 119852807929867) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 9150611981338590085174) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 828752500516749320) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 8781415875692177211418) (lf 3162411) (lf 3162411))) (node (node (lf 711654513434574986) (lf 7379517370382741323804) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97322144410151951708749891) (lf 123151745466452) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069)) (node (lf 3473755) (lf 7305703376888051138596) (lf 3473755) (lf 3473755))) (node (node (lf 12013887651) (lf 1116992771199516712) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013001) (lf 1103492968507588616) (lf 119311039013001) (lf 119311039013001)) (node (lf 1958095) (lf 7010438369321756573716) (lf 1958095) (lf 1958095)) (node (lf 900805696441352220) (lf 909828291610361904) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 548883) (lf 100064618266664) (lf 936856486981271620) (lf 548883)) (node (lf 88858040197222780681601030) (lf 119852807913512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249052440094292082700) (lf 1103473178237517846) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 2023669) (lf 855765297221861396) (lf 2023669) (lf 2023669))) (node (node (lf 1400971) (lf 105562176651328) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 8412697176895033917484) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 6272523563778688778248) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 7453232285785140805654) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 1117012563684425818) (lf 1220629) (lf 1220629)) (node (lf 21072527386) (lf 1026926274868330560) (lf 21072527386) (lf 21072527386)) (node (lf 69825498701911) (lf 855785093397463048) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 792724797103849504) (lf 3391803) (lf 3391803))) (node (node (lf 846763051944411276) (lf 85767679016988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026930679425286276) (lf 1026940568519524438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911075) (lf 738667307118886924) (lf 16040911075) (lf 16040911075)) (node (lf 3260783) (lf 7969930278730879074340) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1597603) (lf 136348502523944) (lf 7453376422963449479230) (lf 1597603)) (node (lf 1400875) (lf 1144034160575987752) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 1103489671851704356) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 828753600833699860) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 1026930675263766600) (lf 385035) (lf 385035)) (node (lf 12953460909) (lf 9371810780636921724982) (lf 12953460909) (lf 12953460909)) (node (lf 8120967257) (lf 7674512142180183867400) (lf 8120967257) (lf 8120967257)) (node (lf 3211535) (lf 1071957876451164182) (lf 3211535) (lf 3211535))) (node (node (lf 5838725143) (lf 1117018061242564708) (lf 5838725143) (lf 5838725143)) (node (lf 140200686117023) (lf 109956934828104) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 8781532959386884407304) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 118759604551712) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 9150566931048665137180) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (node (lf 1892553) (lf 7453232280287582666764) (lf 1892553) (lf 1892553)) (node (lf 3506553) (lf 1071957877524906022) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11074117765) (lf 981879282806915079) (lf 8781623070961850581072) (lf 11074117765)) (node (lf 103915728511147) (lf 8486322023603420708908) (lf 103915728511147) (lf 103915728511147)) (node (lf 1008921229322158224) (lf 1103489672657010736) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161176) (lf 7453340371076686266388) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7600842271574581133446) (lf 123151745449995) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1396180759362191382) (lf 1008906378532274230) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122610379350227) (lf 738665108095631368) (lf 122610379350227) (lf 122610379350227)) (node (lf 3277089) (lf 882790193923620890) (lf 3277089) (lf 3277089))) (node (node (lf 5972959253) (lf 1008892084880736284) (lf 5972959253) (lf 5972959253)) (node (lf 106115691389105) (lf 9371927884122838220872) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958062288) (lf 5682263784414951669772) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375445) (lf 7305658340891777351716) (lf 3375445) (lf 3375445))) (node (node (lf 2617548835) (lf 981879282806915112) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013063) (lf 1103463281693196296) (lf 119311039013063) (lf 119311039013063)) (node (lf 893029) (lf 7674728317161321299980) (lf 893029) (lf 893029)) (node (lf 3539327) (lf 909828291207708714) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4899086345) (lf 100064618512438) (lf 4899086345) (lf 4899086345)) (node (lf 4228259887) (lf 8486403088396713525292) (lf 4228259887) (lf 4228259887)) (node (lf 12544200349672429617172) (lf 1103496271069052996) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 69826438225983) (lf 738672804677025814) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14026940553) (lf 123154631229526) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 9372062982216054931510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761947) (lf 7674584199774221926408) (lf 761947) (lf 761947)) (node (lf 3457325) (lf 909828290133966874) (lf 3457325) (lf 3457325))) (node (node (lf 981871590588432522) (lf 8412535038512355262492) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 139646433149012) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 6124994649384040972300) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3318163) (lf 855785095276511268) (lf 3318163) (lf 3318163))) (node (node (lf 3020234789) (lf 105558888153128) (lf 3020234789) (lf 3020234789)) (node (lf 1663051) (lf 1103463281961631756) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 7969669061156398088212) (lf 17114718383) (lf 17114718383)) (node (lf 85771235786780) (lf 7969849220534656024624) (lf 85771235786780) (lf 85771235786780))))) (node (node (node (node (lf 1138821) (lf 109955994943499) (lf 909835988728627270) (lf 1138821)) (node (lf 819750800901554310) (lf 136347495596072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465223) (lf 1103492969715548186) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 936830091722489876) (lf 2023651) (lf 2023651))) (node (node (lf 3020005381) (lf 1026926277217255488) (lf 3020005381) (lf 3020005381)) (node (lf 35737416622121) (lf 8486529189186280128556) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510288983) (lf 7969624018563054534664) (lf 6510288983) (lf 6510288983)) (node (lf 3449251) (lf 8191120063133374562326) (lf 3449251) (lf 3449251))) (node (node (lf 696341) (lf 1026943869403299936) (lf 696341) (lf 696341)) (node (lf 105565801250972) (lf 8265123235300205346880) (lf 105565801250972) (lf 105565801250972)) (node (lf 123710025195727) (lf 936849886690279432) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 972868784883023904) (lf 3522875) (lf 3522875))) (node (node (lf 8117414155484147122316) (lf 1035913683047972892) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 1026943867054456918) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 855760899175350284) (lf 16040911047) (lf 16040911047)) (node (lf 3482023) (lf 7969759143044550311974) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 139646432772107) (lf 8191264200311683235902) (lf 2483101701)) (node (lf 11745468587) (lf 1144037459110920232) (lf 11745468587) (lf 11745468587)) (node (lf 14966972615) (lf 1103503965503078436) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 7969741118750436147220) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302673) (lf 1117002666804314119) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 8265042165009354391606) (lf 12282388643) (lf 12282388643)) (node (lf 15034163400) (lf 675614713043927048) (lf 15034163400) (lf 15034163400)) (node (lf 3227927) (lf 7969876227838769135638) (lf 3227927) (lf 3227927))) (node (node (lf 819742003734659206) (lf 1117019159478976523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019871287656622) (lf 1035937872303784008) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 53332689952801) (lf 8191246156226359771144) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 972881979022753824) (lf 3195211) (lf 3195211))) (node (node (lf 12819095703) (lf 9150593952646429409308) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 9371981937213971415130) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711983305) (lf 828759097855049740) (lf 16711983305) (lf 16711983305)) (node (lf 3375485) (lf 7453367402570055188518) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221798021) (lf 1026915279751708679) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 864785692227010604) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 1103500667773452336) (lf 6107619411) (lf 6107619411)) (node (lf 16712130777) (lf 7674728321559367811092) (lf 16712130777) (lf 16712130777))) (node (node (lf 3288473613) (lf 126452897726548) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 1144014369366655030) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 891787497707929608) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 972862187813208090) (lf 3211559) (lf 3211559))) (node (node (lf 1261056275651919880) (lf 6715389547731715719196) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115624304816) (lf 9371954905720602493000) (lf 106115624304816) (lf 106115624304816)) (node (lf 6913024067) (lf 6272559594774731063308) (lf 6913024067) (lf 6913024067)) (node (lf 3490133) (lf 6494019616045590200356) (lf 3490133) (lf 3490133))) (node (node (lf 6644097059) (lf 1116987273641295912) (lf 6644097059) (lf 6644097059)) (node (lf 13490512009) (lf 1103472077786349576) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291535) (lf 7969903243938975268876) (lf 69826438291535) (lf 69826438291535)) (node (lf 139647037456395) (lf 7674728333653995716650) (lf 139647037456395) (lf 139647037456395)))) (node (node (node (lf 900799099506311300) (lf 981884783385329718) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 981879282807242796) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 1103503967784779846) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884026638398) (lf 891795194289324054) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1543675923) (lf 126452897726550) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 8412616123096857378880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 7231871349203642138632) (lf 6510321693) (lf 6510321693)) (node (lf 3309873) (lf 7674728324857902694426) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 864776896133988380) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 1117012562409111636) (lf 14161633475) (lf 14161633475)) (node (lf 15369789605) (lf 7674521151578461880332) (lf 15369789605) (lf 15369789605)) (node (lf 3490145) (lf 936849888569327652) (lf 3490145) (lf 3490145))) (node (node (lf 6778363941) (lf 1035933474257109032) (lf 6778363941) (lf 6778363941)) (node (lf 14698504387) (lf 1103496267310956556) (lf 14698504387) (lf 14698504387)) (node (lf 17114718383) (lf 6272586620770541846548) (lf 17114718383) (lf 17114718383)) (node (lf 981870486713761803) (lf 7674737344151785357360) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 1204359) (lf 9060401192) (lf 1071965575314260038) (lf 1204359)) (node (lf 8486322024707295297670) (lf 125351037157416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 134704133701664) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 6493992585651732906004) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 1144019867529101376) (lf 95118293082253) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 9372062976718496792620) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287332425) (lf 6051198663690790535176) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 7969786155846221561878) (lf 3178761) (lf 3178761))) (node (node (lf 10470203538) (lf 1117015861950873696) (lf 10470203538) (lf 10470203538)) (node (lf 69823350956087) (lf 9371927879724791709760) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 7305766411889671651336) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408193) (lf 909823886718533664) (lf 3408193) (lf 3408193))) (node (node (lf 2214846487) (lf 1008892084881113116) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 1035953265466703958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 936825693675978764) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506547) (lf 7969786164642314584102) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630618117) (lf 900814492534374444) (lf 8781541999571487998020) (lf 4630618117)) (node (lf 26941055131685) (lf 1117019159478976552) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223433) (lf 1103489671985922086) (lf 6510223433) (lf 6510223433)) (node (lf 17114800375) (lf 7969786154746709934100) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433739) (lf 9060401236) (lf 1433739) (lf 1433739)) (node (lf 2523156) (lf 100061330178102) (lf 2523156) (lf 2523156)) (node (lf 136354476007624) (lf 828744803935240200) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195163) (lf 8191264178321450680342) (lf 3195163) (lf 3195163))) (node (node (lf 819742003734659206) (lf 1144050654123114616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019320927797406) (lf 1008916274136924232) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12986944728738332016672) (lf 8191264170624869285896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440973) (lf 972886377069330464) (lf 3440973) (lf 3440973))) (node (node (lf 4362346525) (lf 9371972895929856196636) (lf 4362346525) (lf 4362346525)) (node (lf 44535120437257) (lf 9371972933313251541088) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040878251) (lf 882806691430170636) (lf 16040878251) (lf 16040878251)) (node (lf 3473789) (lf 7969885243834116915238) (lf 3473789) (lf 3473789)))) (node (node (node (lf 188423) (lf 1035922479140667403) (lf 188423) (lf 188423)) (node (lf 846773498580123812) (lf 8486367059599694495788) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569875) (lf 134703329247300) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521802424) (lf 8191246162823429537812) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957257) (lf 136348770959444) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669463) (lf 8412724203990356328502) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253867210) (lf 999873890375434248) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 7453232287984164061210) (lf 3326247) (lf 3326247))) (node (node (lf 6107160603) (lf 8264916049926136627228) (lf 6107160603) (lf 6107160603)) (node (lf 5033730115) (lf 9150620998433449492552) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 7231790286609372577804) (lf 15369789603) (lf 15369789603)) (node (lf 3473751) (lf 7453250307880231714852) (lf 3473751) (lf 3473751))) (node (node (lf 15235063971) (lf 100061195714600) (lf 15235063971) (lf 15235063971)) (node (lf 14564270277) (lf 134702523547656) (lf 14564270277) (lf 14564270277)) (node (lf 13503584176538181550126) (lf 6124994653782087483412) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 774704900767711243) (lf 8191264189316566958122) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 109960827576452) (lf 1026920779659116598) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702699) (lf 1116987273641623596) (lf 11879702699) (lf 11879702699)) (node (lf 65426780905495) (lf 1103512764549021776) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203773386943) (lf 6125057705276382412822) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10134659219) (lf 139647037456470) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 105558888316992) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 7969741112153366380552) (lf 15101305051) (lf 15101305051)) (node (lf 3473717) (lf 8191264180520473935898) (lf 3473717) (lf 3473717))) (node (node (lf 10478164980977407000588) (lf 9371810766343270563868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5704851525) (lf 1144037459110920276) (lf 5704851525) (lf 5704851525)) (node (lf 61029808365639) (lf 6272586616372495335436) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391845) (lf 7453340379872779288612) (lf 3391845) (lf 3391845))) (node (node (lf 125905692565637) (lf 109956934729768) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436432397) (lf 1103473178103300116) (lf 5436432397) (lf 5436432397)) (node (lf 1958065) (lf 7453178241490100633620) (lf 1958065) (lf 1958065)) (node (lf 1026906486276390940) (lf 882809992917844030) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 155659) (lf 1144000076588236828) (lf 1071961177267748926) (lf 155659)) (node (lf 125355869642884) (lf 1117002666804314152) (lf 125355869642884) (lf 125355869642884)) (node (lf 7315529741) (lf 1103500665894404116) (lf 7315529741) (lf 7315529741)) (node (lf 974931) (lf 765693303332274196) (lf 974931) (lf 974931))) (node (node (lf 614411) (lf 1116992772475125814) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 1116987273641639980) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 630578716770140168) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 828753600967917590) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 1026940571136852058) (lf 12013723795) (lf 12013723795)) (node (lf 21072691242) (lf 1144019866924777536) (lf 21072691242) (lf 21072691242)) (node (lf 53332690034775) (lf 7305703361494888349704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424567) (lf 891802890870751264) (lf 3424567) (lf 3424567))) (node (node (lf 121506572230797) (lf 8486403079600620503068) (lf 121506572230797) (lf 121506572230797)) (node (lf 125357748953282) (lf 1144040757645852756) (lf 125357748953282) (lf 125357748953282)) (node (lf 13208400242012121219142) (lf 7453178237092054122508) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359079) (lf 7674737337554715590692) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597579) (lf 125353386082344) (lf 1071975470918910040) (lf 1597579)) (node (lf 1333088032240467976) (lf 1026940568519524392) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14027448523) (lf 1103478676735262756) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 7969732111551181389844) (lf 2023543) (lf 2023543))) (node (node (lf 774704907479523466) (lf 1008916276754251848) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702701) (lf 8412580088802280210486) (lf 11879702701) (lf 11879702701)) (node (lf 8120901717) (lf 7231790284410349322248) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 936849887629803542) (lf 3244301) (lf 3244301))) (node (node (lf 3691175955) (lf 1035953265466703883) (lf 3691175955) (lf 3691175955)) (node (lf 106115691372703) (lf 9371972915721065496640) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144037465621479582) (lf 7453367386077380771848) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162439) (lf 108863999754272) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 8265123215508996046876) (lf 6375596059) (lf 6375596059)) (node (lf 1035937878814244998) (lf 1144050653250650198) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16711999717) (lf 7231862344203410636812) (lf 16711999717) (lf 16711999717)) (node (lf 3424633) (lf 936849888703545382) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074084997) (lf 94567060389932) (lf 7969930297422576746566) (lf 11074084997)) (node (lf 59926403915789) (lf 819749695953223724) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206729) (lf 1103503965637296166) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 936849887495585812) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 119856096297044) (lf 1433759) (lf 1433759)) (node (lf 65424633159703) (lf 1116992771199762486) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765570287955625000986) (lf 693629111553441800) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3440925) (lf 747682203089240090) (lf 3440925) (lf 3440925))) (node (node (lf 5972959255) (lf 85767544438812) (lf 5972959255) (lf 5972959255)) (node (lf 175926222913568) (lf 8412697192288196706376) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714764496) (lf 8781623031379431981064) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244369) (lf 972891874627551264) (lf 3244369) (lf 3244369))) (node (node (lf 53330676293649) (lf 900814488306286632) (lf 53330676293649) (lf 53330676293649)) (node (lf 119310502125765) (lf 9372063007504822370404) (lf 119310502125765) (lf 119310502125765)) (node (lf 15973564586) (lf 7231979437793722482700) (lf 15973564586) (lf 15973564586)) (node (lf 3408255) (lf 828759099868315690) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1368199) (lf 1144008871808172043) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 8043681230626878980140) (lf 1433647) (lf 1433647)) (node (lf 12544200349672429731860) (lf 134706147819630) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1810621) (lf 8191327227616722354196) (lf 1810621) (lf 1810621))) (node (node (lf 11879456909) (lf 119856096297046) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 9371972910223507357750) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810525) (lf 7231862342004387381256) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 7453277323980437848090) (lf 3195179) (lf 3195179))) (node (node (lf 8043492070650799079562) (lf 819740899725983772) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 125351037157460) (lf 13356277955) (lf 13356277955)) (node (lf 55531981545509) (lf 8191020978444014092300) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490139) (lf 7453277329477995986980) (lf 3490139) (lf 3490139))) (node (node (lf 15235113123) (lf 1144014369366392872) (lf 15235113123) (lf 15235113123)) (node (lf 14027399305) (lf 1103496267042521096) (lf 14027399305) (lf 14027399305)) (node (lf 1958063) (lf 7305586274501646270484) (lf 1958063) (lf 1958063)) (node (lf 900805696709787676) (lf 972878686393663536) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 548899) (lf 105562176487464) (lf 972885284000301124) (lf 548899)) (node (lf 88859811084653856798556166) (lf 123151745450024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285399777292) (lf 134702523662358) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2007267) (lf 882786895388737556) (lf 2007267) (lf 2007267))) (node (node (lf 1663115) (lf 105562445086784) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 5973401685) (lf 6493884492663606050824) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 7674593214670058078230) (lf 3293443) (lf 3293443))) (node (node (lf 5704425491) (lf 1144034161180262490) (lf 5704425491) (lf 5704425491)) (node (lf 12953559213) (lf 1035933474257289280) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701903) (lf 882806691161735176) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440955) (lf 101166210138144) (lf 3440955) (lf 3440955))) (node (node (lf 990878240020267148) (lf 981870486714220572) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125357547602052) (lf 1035947767908483158) (lf 125357547602052) (lf 125357547602052)) (node (lf 15504007367) (lf 747674506507845644) (lf 15504007367) (lf 15504007367)) (node (lf 3285391) (lf 8781623046772594769956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7158066364012550996100) (lf 136347495235595) (lf 7674737351848366751806) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1026943867054456872) (lf 3154485291) (lf 3154485291)) (node (lf 13893198023) (lf 1103490771363348516) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7231871355800711905300) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 1026930675532202056) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 900819986669961270) (lf 11879686289) (lf 11879686289)) (node (lf 8120901705) (lf 7969660047360073564168) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 7453340372176197894166) (lf 3244303) (lf 3244303))) (node (node (lf 5838921751) (lf 1144039658134208519) (lf 5838921751) (lf 5838921751)) (node (lf 140200551833775) (lf 981894675970031688) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690051105) (lf 7453376393276635529224) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408201) (lf 122058139484192) (lf 3408201) (lf 3408201))) (node (node (lf 10671579287) (lf 9371927859933582409756) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 8486529214475047567450) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999689) (lf 828755799320117260) (lf 16711999689) (lf 16711999689)) (node (lf 3539321) (lf 7453340380972290916390) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221601413) (lf 981879286095626284) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 9371765739143089799212) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1103490772168654896) (lf 1728595) (lf 1728595)) (node (lf 25233924214) (lf 7969849205141493235732) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187857) (lf 123154631229524) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 1026920777310191670) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 747672307484590088) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195173) (lf 891797393312579610) (lf 3195173) (lf 3195173))) (node (node (lf 5972860937) (lf 1026906483658653724) (lf 5972860937) (lf 5972860937)) (node (lf 106115557171377) (lf 8412724213885960978504) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709823844560) (lf 666609712812425228) (lf 123709823844560) (lf 123709823844560)) (node (lf 3391829) (lf 7453232293481722200100) (lf 3391829) (lf 3391829))) (node (node (lf 2885984291) (lf 1008900880973791272) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 1103464381204840456) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 7969876222341210996748) (lf 7315693613) (lf 7315693613)) (node (lf 9060024331) (lf 7453340383171314171946) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 4899282953) (lf 100064886947894) (lf 4899282953) (lf 4899282953)) (node (lf 7449485359) (lf 9150485875051465343020) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 1103500669115629636) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640414) (lf 747680004065984534) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14027202705) (lf 125351037157383) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 900825484228100160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 7969732104954111623176) (lf 6241869853) (lf 6241869853)) (node (lf 3178801) (lf 936849887898239002) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 8486322014807327686684) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 1008926169741606996) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 6493929530858903093260) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375457) (lf 882806693040783396) (lf 3375457) (lf 3375457))) (node (node (lf 55528357437477) (lf 981890277923356712) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 1103472078054785036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718439) (lf 8191029990041315360788) (lf 17114718439) (lf 17114718439)) (node (lf 85770967367708) (lf 7305793455477668479024) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 1204357) (lf 109960491499560) (lf 936857586492899398) (lf 1204357)) (node (lf 1035923583015338118) (lf 139646433132584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 134701180551200) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 972858889278324756) (lf 2023635) (lf 2023635))) (node (node (lf 3020136461) (lf 1035933476472012864) (lf 3020136461) (lf 3020136461)) (node (lf 35737416605737) (lf 9150611975841031946284) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882121) (lf 5534689829625983565832) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 7231916392896497319958) (lf 3514795) (lf 3514795))) (node (node (lf 5704491029) (lf 1026943869671735392) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 8412697187890150195264) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 972878683709308936) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277119) (lf 999890383049900064) (lf 3277119) (lf 3277119))) (node (node (lf 990895282651824268) (lf 1116978477548601372) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 56630687899719) (lf 1035951066443415638) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911015) (lf 882782497342226444) (lf 16040911015) (lf 16040911015)) (node (lf 3359091) (lf 828759099599880230) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 819749699241558060) (lf 7969930293024530235454) (lf 4630585349)) (node (lf 11611234467) (lf 1035953265466703912) (lf 11611234467) (lf 11611234467)) (node (lf 16040714439) (lf 1103478676869480486) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 7453250299084138692628) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 1117002667811340360) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 8412616117599299239990) (lf 12282388627) (lf 12282388627)) (node (lf 16644833497) (lf 6051207670890045292552) (lf 16644833497) (lf 16644833497)) (node (lf 3277079) (lf 7674737329858134196246) (lf 3277079) (lf 3277079))) (node (node (lf 86871553228934) (lf 1144040758250029158) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019871287656606) (lf 1117002666804412488) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332287299617) (lf 8781541966586139164680) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342667) (lf 909834881834975264) (lf 3342667) (lf 3342667))) (node (node (lf 14966579351) (lf 9371954881531346681884) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 9372063002007264231514) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040009) (lf 7453277316283856453644) (lf 2040009) (lf 2040009)) (node (lf 3391869) (lf 7674728331454972461094) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7231862348606289805445) (lf 1026915282100977708) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390243469) (lf 8043645201829859950636) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 1103503966308384816) (lf 5839151171) (lf 5839151171)) (node (lf 16712130745) (lf 7969876226739257507860) (lf 16712130745) (lf 16712130745))) (node (node (lf 5435957261) (lf 126450682986507) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 8265123229802647207990) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 909801896485847048) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 7453223280784909303834) (lf 3227943) (lf 3227943))) (node (node (lf 1261056276323008520) (lf 7379472334386467536924) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115624272048) (lf 8486529204579442917448) (lf 106115624272048) (lf 106115624272048)) (node (lf 13060754226330580041762) (lf 6493920523659648335884) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3539285) (lf 828755800930730020) (lf 3539285) (lf 3539285))) (node (node (lf 11208532131) (lf 1144008871808172072) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013061) (lf 1103473177297993736) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438291503) (lf 5682272796012252938260) (lf 69826438291503) (lf 69826438291503)) (node (lf 85770966990876) (lf 7969885246033140170794) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 900799099506311300) (lf 981884783653765174) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 1008900880974118956) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470487) (lf 1103500669518282826) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310388959) (lf 909809593067241494) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1812127763) (lf 126450683002891) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 8486403099391829803072) (lf 136902151184567) (lf 136902151184567)) (node (lf 761941) (lf 7305658325498614562824) (lf 761941) (lf 761941)) (node (lf 3375413) (lf 7453376403172240179226) (lf 3375413) (lf 3375413))) (node (node (lf 18143888187405) (lf 8412580074508629049372) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 1026943867054456916) (lf 15235375299) (lf 15235375299)) (node (lf 15369543845) (lf 7969669056758351577100) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 972878685588357156) (lf 3514795) (lf 3514795))) (node (node (lf 6778298373) (lf 1116998268757737512) (lf 6778298373) (lf 6778298373)) (node (lf 981897982089117834) (lf 1103464382010146836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773452495) (lf 7010456383720266088468) (lf 140203773452495) (lf 140203773452495)) (node (lf 981870490002604060) (lf 7969885249331675054128) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 1335431) (lf 5771689995) (lf 936859785516154954) (lf 1335431)) (node (lf 26940786663461) (lf 126450683002920) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 134704670638112) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 828752501322055700) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 109960223162440) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215841098488869093392) (lf 7379562420672666271798) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 6124985639985762959368) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 855785094336987158) (lf 3227913) (lf 3227913))) (node (node (lf 10000416900) (lf 1117015860944044043) (lf 10000416900) (lf 10000416900)) (node (lf 8523341879) (lf 8412724209487914467392) (lf 8523341879) (lf 8523341879)) (node (lf 140202699612367) (lf 7453340364479616499720) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440961) (lf 936845484885409824) (lf 3440961) (lf 3440961))) (node (node (lf 4228128799) (lf 1026906483659030556) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768226848774) (lf 1117018059967332438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 972854491231813644) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539315) (lf 855785095410728998) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483200005) (lf 900814492802809900) (lf 7969903274725300846660) (lf 2483200005)) (node (lf 26941055131661) (lf 1144050653250650152) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223377) (lf 1103490771497566246) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 855785094202769428) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 5772050443) (lf 1695883) (lf 1695883)) (node (lf 20669825044) (lf 981884780365381686) (lf 20669825044) (lf 20669825044)) (node (lf 1794139) (lf 7305586267904576503816) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 8781559988681230073878) (lf 3277083) (lf 3277083))) (node (node (lf 2214780949) (lf 774704900767809564) (lf 2214780949) (lf 2214780949)) (node (lf 1581121) (lf 1026930672914841672) (lf 1581121) (lf 1581121)) (node (lf 12986944727638820388896) (lf 8781559980984648679432) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457357) (lf 999907975236206624) (lf 3457357) (lf 3457357))) (node (node (lf 6509830173) (lf 9371981903129110954012) (lf 6509830173) (lf 6509830173)) (node (lf 48933166948361) (lf 9150621011627589025888) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040681643) (lf 891813890684928012) (lf 16040681643) (lf 16040681643)) (node (lf 3506557) (lf 7674755353052736733222) (lf 3506557) (lf 3506557)))) (node (node (node (lf 319495) (lf 1035922481624170540) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 9150449846254446313516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119860928987282) (lf 134703463465030) (lf 119860928987282) (lf 119860928987282)) (node (lf 893021) (lf 7674755343157132083220) (lf 893021) (lf 893021))) (node (node (lf 3288604689) (lf 139647037456468) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 8486511180285328752694) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867162) (lf 6125057697579801018376) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375401) (lf 828755800259641370) (lf 3375401) (lf 3375401))) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 9371981927318366765128) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 7305577262904345001996) (lf 1892579) (lf 1892579)) (node (lf 3359067) (lf 7969759141945038684196) (lf 3359067) (lf 3359067))) (node (node (lf 11476983971) (lf 1008906378532012072) (lf 11476983971) (lf 11476983971)) (node (lf 119310502109321) (lf 1103486371437723656) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584176538181550126) (lf 6272568606372032331796) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 774704907143184412) (lf 855785096081817648) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1138699) (lf 1026920779927552054) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 1144008871808499756) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 1103503968992739416) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204243271902) (lf 6493992586751244533782) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10403094675) (lf 139647305891926) (lf 10403094675) (lf 10403094675)) (node (lf 16644513974) (lf 1008911876090396736) (lf 16644513974) (lf 16644513974)) (node (lf 14832853149) (lf 6494019600652427411464) (lf 14832853149) (lf 14832853149)) (node (lf 3506485) (lf 8781559990880253329434) (lf 3506485) (lf 3506485))) (node (node (lf 10478164982626875768844) (lf 900805693018800156) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6778593349) (lf 1035953265466703956) (lf 6778593349) (lf 6778593349)) (node (lf 61029808365607) (lf 828747003226963980) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424613) (lf 7969849213937586257956) (lf 3424613) (lf 3424613))) (node (node (lf 94569074278532) (lf 981894675969933352) (lf 94569074278532) (lf 94569074278532)) (node (lf 7315480645) (lf 1103475377126588436) (lf 7315480645) (lf 7315480645)) (node (lf 16040730801) (lf 7674539170375017906196) (lf 16040730801) (lf 16040730801)) (node (lf 1035913683047514123) (lf 891817192172601406) (lf 1035913683047514123) (lf 1035913683047514123)))))) (node (node (node (node (node (lf 286731) (lf 94567060045864) (lf 891820490707484740) (lf 286731)) (node (lf 1368103) (lf 1144024264971190312) (lf 1368103) (lf 1368103)) (node (lf 7315431437) (lf 134700240994326) (lf 7315431437) (lf 7315431437)) (node (lf 811091) (lf 792714901499150356) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 1144014369970962486) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 1144008871808516140) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 6051162634893771505672) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 7231871356900223533078) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 1035947770123173978) (lf 14161207443) (lf 14161207443)) (node (lf 21072691226) (lf 981890277923536960) (lf 21072691226) (lf 21072691226)) (node (lf 69825498701915) (lf 7453277314084833198088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522871) (lf 909817289648668704) (lf 3522871) (lf 3522871))) (node (node (lf 103914386137229) (lf 9150485866255372320796) (lf 103914386137229) (lf 103914386137229)) (node (lf 109964384813188) (lf 1144050653250650196) (lf 109964384813188) (lf 109964384813188)) (node (lf 13208400242012121219110) (lf 7674539165976971395084) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457383) (lf 7969885242734605287460) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 125353654517800) (lf 1071978769453793374) (lf 1335443)) (node (lf 1333091880732508168) (lf 1035947767908483112) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14027448519) (lf 134702523777060) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 8781388850795878055956) (lf 8523817079) (lf 8523817079))) (node (node (lf 774704907278172292) (lf 1008916277022687304) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460911) (lf 8486367065097252634678) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769417) (lf 7305577260705321746440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 972878684648833046) (lf 3293453) (lf 3293453))) (node (node (lf 5838659603) (lf 1117018060974129252) (lf 5838659603) (lf 5838659603)) (node (lf 140200686117047) (lf 9371981922920320254016) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144037465621381278) (lf 7674728314962298044424) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227975) (lf 111063023042592) (lf 3227975) (lf 3227975))) (node (node (lf 4228112407) (lf 8412697168098940895260) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177416278150) (lf 8412724223781565628506) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15504023753) (lf 7969732107153134878732) (lf 15504023753) (lf 15504023753)) (node (lf 3449251) (lf 972878685722574886) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 94563771711499) (lf 8191327255104513048646) (lf 13221568645)) (node (lf 11068532859376786243596) (lf 8043600165833586163756) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027399313) (lf 134702523875376) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371723958) (lf 972878684514615316) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1695903) (lf 123151745449991) (lf 1695903) (lf 1695903)) (node (lf 1396180759832092710) (lf 1144014369366638646) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 12765561280206010400794) (lf 828747002958528520) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3490077) (lf 765696601867157530) (lf 3490077) (lf 3490077))) (node (node (lf 5972877321) (lf 85767678656540) (lf 5972877321) (lf 5972877321)) (node (lf 106115691421881) (lf 8486484168583169130568) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709958095064) (lf 8781650052977196253192) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293521) (lf 999917870841004064) (lf 3293521) (lf 3293521))) (node (node (lf 87046201075363972919820304) (lf 94563637493800) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490512069) (lf 9372063008604333998182) (lf 13490512069) (lf 13490512069)) (node (lf 15168258218) (lf 7453340366678639755276) (lf 15168258218) (lf 15168258218)) (node (lf 3441023) (lf 7453277332776530870314) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1630343) (lf 864791193073483830) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 8265042159511796252716) (lf 3288719403) (lf 3288719403)) (node (lf 12544182333624451366932) (lf 1103500668712976446) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16376365244) (lf 693636808134836246) (lf 16376365244) (lf 16376365244))) (node (node (lf 14026940557) (lf 123154362794070) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 9150620988537844842550) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321755) (lf 7305649318299359805448) (lf 6510321755) (lf 6510321755)) (node (lf 3244331) (lf 882806692369694746) (lf 3244331) (lf 3244331))) (node (node (lf 981871590655615114) (lf 819740899860201500) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13624713411) (lf 126450683002964) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750594628) (lf 8781316788803793485836) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3539291) (lf 7674638258362913259556) (lf 3539291) (lf 3539291))) (node (node (lf 1351717) (lf 900825483422728232) (lf 1351717) (lf 1351717)) (node (lf 14564270217) (lf 1103500665089097736) (lf 14564270217) (lf 14564270217)) (node (lf 17114718439) (lf 7453160227091591118868) (lf 17114718439) (lf 17114718439)) (node (lf 85770967351324) (lf 1071957878195994672) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411561483) (lf 999906881764573252) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 125351037141032) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 1103492969447112726) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 891794094777696276) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 105562176667712) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8412724198492798189612) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 828739306377019400) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 7969741119849947774998) (lf 3318163) (lf 3318163))) (node (node (lf 237589) (lf 1144034161448697946) (lf 237589) (lf 237589)) (node (lf 12953559197) (lf 1116998268757917760) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451415) (lf 891813890416492552) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473723) (lf 891803990382395424) (lf 3473723) (lf 3473723))) (node (node (lf 990895282651873428) (lf 1008892084881096732) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125357748953220) (lf 1117012562409111638) (lf 125357748953220) (lf 125357748953220)) (node (lf 15504007335) (lf 765688905285763084) (lf 15504007335) (lf 15504007335)) (node (lf 3309935) (lf 828755801064947750) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1089541) (lf 136348770959400) (lf 7969885257028256448574) (lf 1089541)) (node (lf 3020251171) (lf 1035951066443415592) (lf 3020251171) (lf 3020251171)) (node (lf 14966972619) (lf 1103496268921569316) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 7453232284685629177876) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 1035937874518523976) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 900819986804178998) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930377) (lf 8191020976244990836744) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 7453367393773962166294) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 1144039658738401380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200551833759) (lf 1008916274136907848) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690018385) (lf 7674737322161552801800) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457353) (lf 130854232637472) (lf 3457353) (lf 3457353))) (node (node (lf 12819095707) (lf 8412724189696705167388) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 9150612001129799385178) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040037) (lf 7453250294686092181516) (lf 2040037) (lf 2040037)) (node (lf 3187075) (lf 7969849215037097885734) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 1008900880973791243) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 7379562415175108132908) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839167571) (lf 1103492971191943216) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161176) (lf 7305793440084505690132) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1140957193) (lf 125351037141003) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 1035927976699150390) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 792708304429383688) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309861) (lf 909811792090497050) (lf 3309861) (lf 3309861))) (node (node (lf 5972959241) (lf 1116978477548240924) (lf 5972959241) (lf 5972959241)) (node (lf 869299194305118384) (lf 8486511190180933402696) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 6051198665889813790732) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 7969741127546529169444) (lf 3424597) (lf 3424597))) (node (node (lf 6644080675) (lf 1026915279751708712) (lf 6644080675) (lf 6644080675)) (node (lf 14564270279) (lf 1103466580228128776) (lf 14564270279) (lf 14564270279)) (node (lf 892973) (lf 7969885229540465754124) (lf 892973) (lf 892973)) (node (lf 9060401163) (lf 7969849217236121141290) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 79791760605864921497911300) (lf 100064618528822) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 9371846803936382615596) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 1103496271203270726) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640382) (lf 792716001010778134) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 936845489248239752) (lf 125353386082390) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9076626847213796245654) (lf 900825484362317888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 828753600028393480) (lf 6510321749) (lf 6510321749)) (node (lf 3211569) (lf 999900282681540634) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236565) (lf 9371765730346996776988) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 1026940568519524436) (lf 14161600707) (lf 14161600707)) (node (lf 1603340847750348836) (lf 7231799293808627335180) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3408225) (lf 891813892295540772) (lf 3408225) (lf 3408225))) (node (node (lf 2751766533) (lf 1008911876090232872) (lf 2751766533) (lf 2751766533)) (node (lf 13893198019) (lf 134702523580428) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 6051225691885624573972) (lf 16040911055) (lf 16040911055)) (node (lf 85771235803164) (lf 7453367408067613327408) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 1335429) (lf 9060384808) (lf 972886383511928902) (lf 1335429)) (node (lf 1035927981061849222) (lf 119852807929896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 16443179040) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 999880487445200916) (lf 2023603) (lf 2023603))) (node (node (lf 80999653353768227677749252) (lf 1035933474257109003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605713) (lf 9371972904725949218860) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973401673) (lf 5682263782215928414216) (lf 5973401673) (lf 5973401673)) (node (lf 3547567) (lf 7453277321781414592534) (lf 3547567) (lf 3547567))) (node (node (lf 85771907383428) (lf 1035951068658057312) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362592311) (lf 8486484164185122619456) (lf 4362592311) (lf 4362592311)) (node (lf 123710025195679) (lf 999900281473581064) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 909820588183601184) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1144000075715477532) (lf 1302559) (lf 1302559)) (node (lf 56630687883331) (lf 1117015860944044118) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577781959) (lf 891789696731185164) (lf 16577781959) (lf 16577781959)) (node (lf 3391859) (lf 7305703377987562766374) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 819749699509993516) (lf 7674737355146901635140) (lf 1409392645)) (node (lf 783720904639398026) (lf 1117018059967332392) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 134702523793446) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 828759098391920660) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 1117002666804314123) (lf 1695889) (lf 1695889)) (node (lf 100067571941522) (lf 9150485880549023481910) (lf 100067571941522) (lf 100067571941522)) (node (lf 16644776136) (lf 6124994647185017716744) (lf 16644776136) (lf 16644776136)) (node (lf 3408153) (lf 7969885235038023893014) (lf 3408153) (lf 3408153))) (node (node (lf 100065692762246) (lf 1144040757645852683) (lf 100065692762246) (lf 100065692762246)) (node (lf 1144019871287591070) (lf 1144024264971288648) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12986944728738600517712) (lf 7674755336560062316552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375437) (lf 972885277557686304) (lf 3375437) (lf 3375437))) (node (node (lf 14966841503) (lf 8486529180390187106332) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 8486529217773582450784) (lf 48933166964745) (lf 48933166964745)) (node (lf 136354878750920) (lf 7969786150348663422988) (lf 136354878750920) (lf 136354878750920)) (node (lf 3416479) (lf 7969876236634862157862) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 1026915282369413164) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 8265006130714777223212) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839151123) (lf 1103512762401538096) (lf 5839151123) (lf 5839151123)) (node (lf 136905775325369) (lf 7674737328758622568468) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731785) (lf 136348502523988) (lf 2214731785) (lf 2214731785)) (node (lf 135802505339063) (lf 8412697182392592056374) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245001371) (lf 936823494652723208) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 6272640667264605274138) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 774704903452196892) (lf 1269787) (lf 1269787)) (node (lf 106115490054320) (lf 9150611991234194735176) (lf 106115490054320) (lf 106115490054320)) (node (lf 1876195) (lf 828743704692031500) (lf 1876195) (lf 1876195)) (node (lf 3359063) (lf 7010528450110397169700) (lf 3359063) (lf 3359063))) (node (node (lf 11476967587) (lf 864791188308672552) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 1103475376321282056) (lf 14027399365) (lf 14027399365)) (node (lf 1648378493358686254) (lf 675621310113693716) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 85771235426332) (lf 7674755355251759988778) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 109960357789828) (lf 1008906381149601846) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468967) (lf 1026915279752036396) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 1103500669920936016) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310388927) (lf 972859988789952534) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5570224147) (lf 136348502523990) (lf 5570224147) (lf 5570224147)) (node (lf 12886417590) (lf 9150485886046581620800) (lf 12886417590) (lf 12886417590)) (node (lf 6241820701) (lf 7453232278088559411208) (lf 6241820701) (lf 6241820701)) (node (lf 3391797) (lf 7674755346455666966554) (lf 3391797) (lf 3391797))) (node (node (lf 10478164982626875818004) (lf 8486367050803601473564) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613893) (lf 1035951066443415636) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 6051225687487578062860) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342691) (lf 999900283352629284) (lf 3342691) (lf 3342691))) (node (node (lf 88255274378863047984037892) (lf 1144019866924613672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436432453) (lf 134700106776596) (lf 5436432453) (lf 5436432453)) (node (lf 140203773452463) (lf 7231817312605183361044) (lf 140203773452463) (lf 140203773452463)) (node (lf 1008892084880637963) (lf 7674755358550294872112) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 1597575) (lf 119855827861544) (lf 972891881070067792) (lf 1597575)) (node (lf 22542605918217) (lf 136347495612456) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 134705073340448) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 7231862348601457147924) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6346382602072256233604) (lf 109960491597896) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 864791189650931766) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510288981) (lf 6493920521460625080328) (lf 6510288981) (lf 6510288981)) (node (lf 3293449) (lf 882806692101259286) (lf 3293449) (lf 3293449))) (node (node (lf 85771907383428) (lf 1117015862219309152) (lf 85771907383428) (lf 85771907383428)) (node (lf 8523341855) (lf 9150593972437638709312) (lf 8523341855) (lf 8523341855)) (node (lf 140202699612319) (lf 7674701293364533772296) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522881) (lf 972874282441244704) (lf 3522881) (lf 3522881))) (node (node (lf 6375612447) (lf 1035913683047989276) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 1144039658134208598) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 6125057699778824273932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 882806693175001126) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 94567060373548) (lf 7969930296323065118788) (lf 4630814725)) (node (lf 59926672416811) (lf 7084369473998944649260) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396644407632502259728) (lf 1103492970520854566) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130743) (lf 882806691967041556) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 9328836692) (lf 1302663) (lf 1302663)) (node (lf 20669825044) (lf 1008906378532257846) (lf 20669825044) (lf 20669825044)) (node (lf 52232909905947) (lf 7453160220494521352200) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326235) (lf 7969930271034297679894) (lf 3326235) (lf 3326235))) (node (node (lf 1543675913) (lf 819740897712603164) (lf 1543675913) (lf 1543675913)) (node (lf 35738356162593) (lf 1035937872303800392) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 7969930263337716285448) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490125) (lf 936859778536783904) (lf 3490125) (lf 3490125))) (node (node (lf 53328528777233) (lf 9372062967922403770396) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852041) (lf 9371981940512506298464) (lf 48933703852041) (lf 48933703852041)) (node (lf 15235375275) (lf 909828289194442764) (lf 15235375275) (lf 15235375275)) (node (lf 3539325) (lf 7969903258232626429990) (lf 3539325) (lf 3539325)))) (node (node (node (lf 581639) (lf 1116987273641295883) (lf 581639) (lf 581639)) (node (lf 846773498580123788) (lf 9371810775139363586092) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 46734814781461) (lf 134703731900490) (lf 46734814781461) (lf 46734814781461)) (node (lf 25502253148) (lf 8191264177221939052564) (lf 25502253148) (lf 25502253148))) (node (node (lf 5436088337) (lf 139647305891924) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 9150593966940080570422) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253801626) (lf 6272631650169745866760) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408169) (lf 7305676349792728727578) (lf 3408169) (lf 3408169))) (node (node (lf 120407194837147) (lf 9150359765465805717532) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570617411) (lf 9372062992111659581512) (lf 5570617411) (lf 5570617411)) (node (lf 1859779) (lf 7453151215494289850380) (lf 1859779) (lf 1859779)) (node (lf 3391835) (lf 828759099465662500) (lf 3391835) (lf 3391835))) (node (node (lf 12013854883) (lf 1026920777309929512) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 1103489669972656136) (lf 13490495625) (lf 13490495625)) (node (lf 1958119) (lf 6493929535256949604372) (lf 1958119) (lf 1958119)) (node (lf 819740903148535836) (lf 882806693846089776) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 106507) (lf 1035927978913873974) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 981879282807259180) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151126) (lf 1103512765085892696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204243271870) (lf 828752501456273430) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12013707411) (lf 1008926169741606923) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1026926274868314176) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 7453250292487068925960) (lf 15101304989) (lf 15101304989)) (node (lf 3522869) (lf 747687700647411744) (lf 3522869) (lf 3522869))) (node (node (lf 86322065875085) (lf 900805693153017884) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 1117018059967332436) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 7010456379322219577356) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457381) (lf 7305793448880598712356) (lf 3457381) (lf 3457381))) (node (node (lf 125355869642914) (lf 1008916274136809512) (lf 125355869642914) (lf 125355869642914)) (node (lf 5033730061) (lf 1103478675661520916) (lf 5033730061) (lf 5033730061)) (node (lf 1712305) (lf 7969687075554907602964) (lf 1712305) (lf 1712305)) (node (lf 1116978477548142603) (lf 936853188446388286) (lf 1116978477548142603) (lf 1116978477548142603)))))))
set_option maxRecDepth 524288 in
private def p31325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a430051d18082018488b51cf808a42728e6c0412139472e1e98074a39303b48e3c429019501ee023807aa38b165410a51c38e4a1a6a847c059211d46ce03283cd2365083e10780aca21b09bc88647338f621cca8e0c08b04f6032a354c059015a1aa43d7869b00de000410251bf855a032a8dec053071146ee171833aa373019413e80caa36f10a429446af886e14a22edc0ad0d5e1dac3c785daa11f0884847910c8d5b1ab405651b581ce098a356c6ad0d3a01ba8d9c599074d1ac635880ac814302cc05c80a0a0eb14cc83a51b18d5202b2102c2050419423e84782a0a35f196417d47978f6e1e5c30451ad809e045a8d5c2ab06a546a634e86f0a34f0cfc15046878a6610fa107c687041d1c563c68714a34b02b435487af0dda0a8288dc00f015a446c34451a38ed61ba28d0c0fb233d04de0318136a33f018c0da8134a33b075c12f519b81f64442395c7170e55466617982fca32f456c8cad0e90571464e02582512323075c0fe518f8d5602b283ac0ad087e41d4354518da2e20d128c5c0e5056146261a582f2a30f075489251858c920c028c1c4e708a6141426251818a0a2eea8bfc27f066d45f614a8344a2f70c641a0470b8f6e1c2a8bcc5a30405426e0308043213545de15d86ff0e421eb48ad51758cb20c028b9c6e90ed61a9a8b8c7a50e3945be18c913ea2db1e8c8ad468d8ed61a328b5c27d042545a632691678cbe1e8c3db87b4a2cb1bec370c7930dc1458e05980bf22554586031915f81f604da8aec451094a13a487946958d2a1d4a3b8c7710a71456e313864ca2b31f143afc7b70ebd43e631690f8a2af18b432647a58f4e1e928aac6af0159454e222854ca1bb43a4846474d8f6e1d32846c13d05751b8e371908d05351c261a090dd0e114546318850b0ce1453e0d7833a8f831f0c3e090eca223018c0d99110a29b08c4056911b0dc9452e0229098a293018407583e500f1451e0e8858104211b563cf86d4a28b06cc8a1c2d502711a763cf869c8273018c09c509780c2010c84b5141867a0a82359c05b015a1acc097513f8572433c183513d8f861c2289dc0c7067544e615c9137a1d21932896c08701451a8e89686a2a26b1b94896d12d0539449e3d886a2a217442c14e506b8c12197c83587948d331a6487646d18da61a3e3d886e48d0f449c36a40038da21b64343868f0d361ca400151338d5a02b2001c00300dd1c9e3cf8726a263011483e512f812e0a6c351912d8f621bba895c04300e144a6046842501951ace35991278f3e1ab2379c68f0de5000e001839aa24b0a2403282d304251af63c686bca24707c45c95121810e028288fc5a704051aee3d886baa23b10bc29447258f5e1c9288dc7b10d55059e0448166a23302cc158511781c601c2099c0fb02651ad635a878d0dad445634786d8a2270104038511185aa04ca102c6d9015a1a3c35741ff83fe005c102510f87ba441a886c1d10415442e05686ed0f5e1aa2884c0b3016a0cea883c06100ed4416313866f20c34184325510380ce0d941d25101803243fe01581fca1fb011c03950638cde1a663e086990f671ecc32f416b811205aa19ac62720c50cce19a80c5066543ee06383368e0f179c33f46978d2e1c1a87cc3070e121a643d0864ca19f433c38450f783be078430f50f584123a3a879c46521e31d4c32786958d2a1eaa865c4f1219543be314864a82ef05640bb50ed8c4e19c285fd0bf0e1143ae15d90e98f461bde3db86f6a1cf1e8c32746938d261e9432550e58f4a1a4c38e8340a1c70a3c1a050e18872180286fc63f0c420bd432d41d983b200b286ec6990e31436e3198670a1b3070c1a150d78e321c063e18700a1ab14dc3a687b70edd434e0e083428df31be41a186930e3943463e090cf8f861bd2866c2bb210b197c84286f8a19710ec29b50c9825a0b22863c209058d1e663cc86088d8b1b143a7c7a70e9d431631d867ea1871bf40aa86b98d2a1ae2860c7650eea1c423a5c74b0ebb1f0c3ae50bf8f861e8285ec6930e0a0b2285dc74b0eaf1f0c3ab50b98d8a42de3d386f8a16b0abc15380caa16718e4249812d08fd42c61878666a15f0a1411b50ad8c9642ae29b87718f4a1e9c3b850a98c660c6c16350a7891242962278462a14700540148386a14301441c7509f83ae093c11b509d80c2426e0748070a133018484bc3e700ed425607f8116a0e70db48395093822e009c1015091853a423e368908d8f5e1bb2845c0b3016e148a844c30d0ccd0e8603383a08b2f0e8c2c6c58d0b2e187a843c65f0efa42163d387b883b307640ed861ea107019c21683a0a10310dc0654e5b9cca37b42388e5aa0ff0184038507d80c20f9403a507b8c4218ec32d507980c203a403a507780c20f7c03a50758f5e1d0a839c08d085a0fd2292c53f0ccd1486046836720e50f6629280c70a4101ce03080eb07b201ca839c42507e941c632f83410f6a1edc38d506f8c5a12ac327506d8622199a835c7c30f6541a60ee8236a0cf19342b487a30ef71edc3bd46eb8cbe1bac3c987baa0cb139c26250638c9a19bc830c7a120bf1f0c3e0505d8c561264327505b8212059282cc4a70ca1415e316864ea0ab0c5c182505383ba0a0c10d505189ce141422984c29613123c21d904c95e32c24248849515e12c2657784a71611413e5878b1f091e2bda826c3950781) (ReplayFast.packedGroup 6 0x19ec19b5095a28632fa849c359073542468e88cd48dcf0104890429b84620a6c373833d0daa082c16091eca0a7366488b90531c21423e11e81c6a0a700dc04b4fbf8146071a7dec28d01953ece0e881c784ce071a3e1c0711e221f0c8474f4d836604e26d5c79b20a6045c2b981010c3e0b5c32a82fc8f873e8c06e826723a236ac11e817100723d34022910720fe02cc0758fbd0f8638bc8cd8e8b028a3efc1ee84031f651f0e09e87c2a11f33dc7d181491c5e466c0a18e8aa09f039c896502986ca0e2a7f4c049014d00e601c81cd1d5b025c8b9823095e30b5417b47c3a2863a2a3dfc65f0e3e0d0a1b5c36b06d2187a3ddc1a50ee91ed616387b18e021bd2190c267047607340e3d135046101c6038832080e7010c83f4071838e1ed403980711f990a7e3b9853680e336bc78b833f1dc205c414f8f5b00e233fc0a181491d2238d407d86ef809e0472038cdaf1e2e0cfc770817101a60204134806123de01c214fc269043a0a7a30bc0fb22c604d214fc0d30072090c3d840738f6a09a40e381d10c2e1a3c37780731de23b3c6c2833f01a208f414f40738f6a01cc16081d104d2071c30b86e70daa082c110821d23461a9c3dd87bd860634723ddc7bb01a608f41818f311ef605c40228097220e00ec1ef90288f770c0c6e346178462185c11e8d848f7303ec09a47b78eee1c5685b82b88daf0f3c1d346cb87564782351c6a3012d185e1188303047a371a0e3c1c7064347947f441c7a3a2071c67f8f17029238d40a182f11d21071e3da91d100e6071c68e8f31028605247568e4b05e3012407d811c838f071c11083031991071e0e8808304d2017416090830da61b5c88a868f0d961c541188303047633247678ed501b2052419f8143033a37ec1908e6922aa03ec178816d038e14348cf8efa85e303ec025811685d30ba430b82f08f6b3b6c8f38fac8537099c14d47b180fe44ba102c05d0409083e02e820e8b2f019c2cb47af84d2423a001c05f00051a1e20a86868f4f09ac8d3479f80be451a3cdc04f21251e66578904e8f27019c8e54791809e07f2037c05900dd082e02e820a8463020c118415d810205721cdc05f0735025e03f80968733017c1cc439f80be0e7a1cec05f0739084602e8210841b0174106412f80b604ba1f6c08507d91e3e031912a8f131e9c3cc47058f4e1c123bec7a70ef91e1e3db879a8e731edc39c46c38f6e1b0a345c79f0d151dd63d791b08d0b1ebc34247218f5e1e2238fc7210e3d1c4e39087128dff1c8437f46c98e421b223b9c7750ee51d963ba87648ea71dd43a9473f8eea1cfa398c7750e611b1e3ba86c686c71e4c1b147858f261e1a39ec7930e791cbe3c9872e8eff1e4c3bf46918f861a4238bc7c30f09155638b85548f1b1c5c3c847498e2e1d223b5c76b0f1d1b3e3b586ce8ed31e343b446cb8f1a1b2a344c7b10d111b363d886cc8cbf1efc32f479d8f7a197a3cdc7b50cbd1e563dd865e8eef1ee432f46098f3a1822391c79b0c111a463ca86088aab1ddc2aa43638e460d8a007c691001d1a2e345800e8d131a2400746858d0a003a841c05d221941e621391b2a0d301948b5505b811642ba829c04f212940ae045909e87eb02341fa40a7810e029a109c0650425086e032821a842f019410b421580ca085210cc065043108de04582368dd3022c83443a380ce0e8a09dc063027501e60308078813f021c04f40a5810e029209ac063026915de311857680eb018403a465b8c42196a372c08920b50596044816482c702240b14169811205a21d2c06707490e9e03383a68dc70db484146ab808a41e2056c0eb226101de032905280e740ac03b8fad1fd23bc47e6805d04d202040e88f31033203743718dc7047a05c411886e50dd21ec43b586ab0d4e02b404b802f006200ec0398d1c8dc73cc48488d1d02924584725429b8dc608c2099c063026501de03b902b053633fc78b814922c238d28afc55f00590a6e03b902b00c60c0c6648ecf0292457c6fd418d861a096a03bd1e5205609ac8f4829b1dc2020478b80dd067e42446d7817123de01da0c5c18d0cca062a8f7c02f008a3d6c10e8243225d01de03180719b5e01c403b80eb07be47c214dc05d04d6018c04181d121220c0c6c28ecf01a608f40ce82310dca1ec435586ef015a0a6c10e8ed5008a01c403b91e381d60f4c77b84131de9445e88b817102de357a88bcd9902e6384214dc26b01ba0cfc14d50918082018c88b502ba3c642447d68fe91de23f34756805d04d202040d081d11e6203748e88dc7047a05c411886e50dd21ec43b586ab0d4e02b404b802f007601ce814806100ee01cc1e49031082640aa848d09123cb4794772509184d647448f491ef1d2236bc16190911eb6011478b814523eb3f648f9c06100e201dc07583dd23e33f5c2018fd0a123034c02e81cb043a090c848820aa3df0744041826b0606361476780d3047a0cfc11886e50f621bbc14f51ed85ee3c9a8f1d1e31a3a47ae75681431e61028e04382390145478e8f18cc91cd2050c76751e99f220c0c76d51e786063e428f2c3031f8d0ea603383a8a3c70c0c74891df19fd478632c84b8a3bf050c78b47358bc21a0a36cc7170e691a36007868d0db147760f89066a3b7075414591c580ca47128ecc1d50405475e05980b70a51444e0749112a3ab01840228074a3a7)) (q (ReplayFast.packedGroup 6 0x3af23deceb9082a3aea347c0370d1e332466a86a70f7a332212bc2570ccd1ef668883031a3a0d2c8cd8cbf028a45d469c46a799aa32a409e8fe90f791a3e01b868f0bfa1712347c03719ee426c137868f239e3b3c6fd8ed5239a36140ba80388d1f473c13781d100ba1a3c8e891171d151a3e8e780e900c2020c889907f222e004c01783031b8e09fc1a58fe305623e2411c82310d1e468c8c786a71cbe414c04b813d1ae13abe321867c9d1736fc01c8f709b8f371c01c8f7a99ef3b6c7d68cf71e2205240a18fa31c5e3a2c8cd8eae85b70b4416d837186e20dbc30f4fad806e426c01b80e91db638bc788813d1f463a2c1818fe31f59450e66480cd239a361406a8ef722830f9403c4dd1a282034406f8dd0a283366406a8f3ea2231e243b084c2a1af420c84bc2c1026d42562ff8fd6a10b421415e509180c606cc065508f804e045a840c34d0ccd3fe686b83409fef01248964fef8be219f27f4ccbf1f8e344278dcf1b05613f8e888801520fd3f1e0d9827f06960b541984f998bc217127c4c199034239d27b2c26f03a2020c02e91330daa451a78dc23904613c1e0d181991e613b96064844a9d5f0c0c7d64ead836e0cc274bc31104c138e613f81b723911f0e0db87c28f1b0d641cc403b8bc6032a01bc03700763f8a36dc78d0db536d609a8029074100ee01b803b1f9534b627a865e85bf0b9416f861e9a0f10cc1d447c3851a42021eac433074d01c62ab85c6807700dc77587c303a209a4038823d0462468c069808300ba00dc783819902e242448aa83d5005e00ec688900921fa407420990130792441a038c0371dd600dc6df8f07006e01c48e88d110292050c7218ea303661ee2674c365014710cc1d0403780e2028c01b8fc71e3634b46748d069a5b36d47cc826f1dca3c6c0b880d100723d940228e3923363a5c83f910701d63fdc0a28ff907ba34b271ccdb51f3209bc7728f1b02e2034401c8f65008a38e40a5907f220e3fe407583dd1fee34b62018fee8073090401c43d58062033c7564037814601c43e1805d04d23fa406e83d51dc2361404181d1047a08c434780371bf6466c734819b231e34b40a18cc89a5b09a47708d8503a200dc6fd804320fe478c883403781ba05d401b908e87ab0f546968149028638d48cd8e909ba7197c38983049a5b09a40e88d2d00624242696c1491abe466c0a18d7087ab0f546d78cff1a5a3a448cd91111c6a00540a591f49a5b04f40a28e351fb2010c8f94d25a19e0c121ead097005e0f5484a8d25006e00ec8838d2d23360f7c7574d2d87be3942692cdd31ae2052c8cd8d5e87ab425c01781d10332020406e826900ba04f40a28f89192232a469c823d007608c4692868f231e04740108029070e0f540778d2d1a6d3e260a2802f01ba09a46e9823d02e200e401d91071f12452c1ef903c9f130f9c7c44dd3a132374a84bc1d104d242446489097228a35c284bc26903a2424409e81451abe425c6e9507d81d641f284acc91197e00dc8cd8ca8a12303740b8908f847a3ab27f4cecf1e0e3c5a3e1cedb0f863e42051c07123a2028c6838ce91e3536ae21383a09a770ae437b871b068133a60a481431c72466c74b429b8b260ea2051d1d100e2028c67f829b1c6a466c8ef8e908537052478b40a3a3a201c469d80a3053608741108ce917c633240258f0721223ef46d58fbf830e199a7dec0e703124482607c5af03fd0a6e05180e71f79028e69d91d100e23efc05980a3043a08846748be319aa012c84a8ca9228236aa051d1d100e20a6c0518cc9029237ec8cd81431cd1028e7df829b1a7601c460780a29f670d941d04c0f819a423c8cd8143181e3ecc11c8fe92283061c0c48666a25f00ac1c4508f816605240a191431bcd3efe69d81d100ba099c04191d1010e01c47de821d044233a46648d3700963c1c0cc80e11a5a423a7decd3b03a2474414d80dd1f7a33240a48dfb00923efa7dec29b1a7601c40519163002a012488881490286379a730c659096d34f6310866685370a6c7674d3b8f863b6a051cf070f8601c489780a3016a02cc05b80e301ce34dc02480dd0332074402e8267010634ec8aa91150de6082c1609141066134ee8cd8cbf01ea066420a84171a7634f433d833b0582420c36986bb0a52149c25e84fb09c20574080816d023d028e03887c31e0e44bc06e8049014534b620784150826105c69d8d2d1a7a06dc0338fbc9cbf103c72e8415082e397c73081b71f79425609e9094a25f4744848cca9027a451465f4f358cf60cca783c7c303a2099c038829b043a08848488c191b3233547838f27047a034c022823123461a9c8298dab220e05b41ef809700763cd2886c365075142461109090a11f45548d1910c85371f0c0e8829b01b244bc8478d98a28f082c1608330a25f0a6c06c87c303a20174133808300e2451c7088f27233645ac73a80b5016602dc07381a101ea3cfc8d282c121061b4c88a86bb0d1e45541188415225e08e47a085291fd212f48b951a5a33639d40d0805d04ce020c19d8331067a44bc8d2516b80e21f0c14d914722d638428b9c16d02b945ae024916381b2028e0518fb2a28f04fc73a91451e4d44d60259120a2633cfc897c417082a3d0c33d8f40a25710d41b283a2a21b028c118429b8f86074413380832122366411e80d3053542be022907ea13f) (ReplayFast.packedGroup 6 0x23404585cd10f91a66281831d0d3121f6038887ca0671ec41644d8782ea05bc6c350318ec6118a7f8c66506ad3fa62f086009beb37d40ba8d7e9fc705bc0b88d589fb705cc6ce4fd98506077410a4fd784fa3f2a7e8ca0f06fa27e27e6d13d0609078e0f181e50c3d3f2e0ea82149f7f413c18891208d0b01740e586849a8314c429a8d409ecf036406d8f669f7b01247d6c0e5049a44b27c8c1af02c53e26317866e9ef740341dd901e9ee339141dd8e3e9ecb10d41d34f5b84f609247a1c1d7046d1a2607a81a100b6463c89986b30d121b541cb82108f831f043d04f4187f63cfe1fb8d5a9e63459c82b4f279ac6051c6a444c5a2b2131278dc3f50b913c5e1df83bb1d653c4613f83309e0f09fc1584efd8ee61e7277dc08b050a032a77bc575040539a60d681030275235621688d49c9706bc14283309c7342dc38e4d719ae20d5a6e3d05f0cd935c671c854c926715442b447c9889e121c23247618ee61f22090c0fd02c5046e0908015023505e63b081790b6a24ca48cc5cb1ded2426143902a91ab0db41d1438f8c4241b21c2c38500320e3a458c053071d216e02687fd86ce0e1a3b0c8b111aa1d840bc89330c4213d433387fd1cd2020403f84c90622371a3fec8d509ea392a3b1c7530f391d8627287631232216c27d84ff0ec224243fe874f06f6114408a84688ec71394042807f09361d8c6b887fd08760dec205873b0e9e0454235476389ca021403f87630e7a10ec1bd840a9df31d343bd85670c0e118a77bc38108190c2618c830882f305e475e87a2926f079c15c417982f2456c49b4ef586360b22778c4c91dd71c3485b82ba9db71e943264ed5891643ca767c5570b813af638584c89d7702040428d3708a23ae63b0874f08c93a8e313864e9d230a1419b4e8b8f4a1194302864e91eb0a948df47d19a7218020bcc1790ecf1d9c38984c98102020c185417982f2246426487d10c2a22062f0867c8fa305e448c84c910b61f4403e8081010a235447a87fd1a6e242426e888102be397c3414d3789d234da440c8f50ffa05e448c84c910b61f4403e84dd02be397c440867c9cbf17ac2f480cb0892152247ac8d502f22464042807f09ee397c21c844511620dec205873b0e9e429c47a4e758bd6032a72fc1791232216c26485489c6b45c41a148818c7624cc321888101020c5487c44c9810202142818515121223d422984c89b8f1c443fe86c7124b04540bd48978916374242dc081010a139427d889682f3397c32e885b124a1c443b28d710ffa01fc3638081037a05e26b8c081010a13f444b49259ae2020404185e11c6a19fa44bc9091a6e235242dce5f124a39d43fe8e5f0cba020404186231d16216c84488971b8e0c2c360d13d0d813a2e2e78e5e9ceb397c73a89258b96249273ace5f0c46199c1888e698b9e216a72fce4b09de2352725c0810106390e3d9913d061538d618a83089c230aac3004dfb862a379e2f0867e9ba3459c3274dc7810201fc6ccc1c102f135c647a863b126612443128d708d271a4c3b04d718102020c18586930e1934e62148449019534de22884c69a3b0a148a74cff802a07f21e2c365078a0e8267bc04d22413356027820299930e6c8e1806e9923188c1014c198aba1702609c4ff03291ef63de8ff5077a3fb23dec3b1076e3fc2372c1ad0206058a178c4d50dc90b6e0748257808e41da01bc16302ce042426d4031806e095c7c882db19fe3c5c0a4814f02863f2c71a8fd91d2203ec018821f0dde3d6a018d19b1f9a09d406b8ee10332020402e82f11b5e00c484a80fb233e3f6c20a859d0d591e7e34d806e8d4f012408e459d8756398216dcf1701d2018484d91131c6a41fc03c8daf0296011c7ec8fd107c6100c7eb4257806e0b6c066825701ae036c0678f3f1b323c9c2ce80491f7a30647df91208b3b3b3c68e83031f8e3cc212bc2db006e450c16d80370b3a1a9c066909b19aa034464880491f7a426c5f18fbf04ae027a353c6a7019a45022cec2db006e37442ce91cd01be34da347c3e300f1167666a91cd1ba10b6e67b826f00ba020c01b868f0f7a304c7678149029e050c7758dfb1df239a407d919b233e3bc477d819d0b3a3bdc16d8ef5083e455488a909704de1e7c2fe8efc85b70f2c09b82db1b55167677581491bf6050c734919b1de2067407d919f1df609bc02e80830b391ef601b8cf70d1e17fc3de4cbf8ac2457a578c4290a4d1ef613781d100ba020c69c827f15e202cc0cb81b3036e33240a18ea30f7a32fa664c27f0106379c7938cbfa2aa0d2c6644af19a722bc465f87b904fe09bc02e80831f1235c40a18eb91d461ef475d834b0eea3d943a1806d0d0d35c613f8f2706960cdc19885fb1d5d32fe57891a11a7209fc137805d01063e2465f91550ed635c40a18ea306960cdc334867b0bb23af26b8c26f010601748aa876b04fe3c9c1a583370cd219ec2ec8f42997f09fc6b881431d4632fc1a5909e9ae309fc8988f2706960cda69ccaf104de01740418f071ae234e407d81b5060640c479890330b3b105429991550eea44543a190d700da10fa2cdc59b0b3a187a6b8c7b91a730c0c8f54af19b8e35c468e8af11a71379e79f84151e81371e6b8834b1a7135c672181491e4d34e61818e4b02923cc268ecd1d1cea05246f34d1d827e050c7084cc9a3463c6a65fceb9082e))) (q (q (ReplayFast.packedGroup 6 0x2541bd83871b75024e1878d3c81231f5c04880930a062014271822e900b023404484fd09bd1fe63fc8d7307ee35ba3fcc3fb07fe3ac2049c7d70fc2024c271c63b10e90e4604380210026022427e91a481271f5c76380bd017602e419d8527011602247779003060604b474940918fc21f5c05e80bb017202240498523012218ec19d822f1dde400c18e909b02b22012117c22f1202142c487422f8a0a143c49140918fae02f405c80930a46022404887eb119a0e4446240919d8e1f5c04984e30726196c242844f012208bc3fc48158176008c10944e3817a02e4291808910a21f74426839182b2141477740938fc21f5c04680890126137c2708503089a20f405e80af011a021c012801301160e4c225838707221fac466889f012a10ec6e5837d23350e462e7839109de21f21c9c0210026008c2d98201023237744138e1c872344c43fc422f914e13dc2e7822d86f640c2049c7d7110a196c24287e10c72139427188cd089e46fa048c0bd015e021c03e80250026022c01180890742112c1c380910fca02542d788ad040220541c081ed1b4902461bd843b1de63ac47e990371b96068407a805b045a08bc1c883930126024488d483d817a02ec01280130046210c2d785a90b6a215c1c68213101221741d4883d070208241ca8fb089c713943f084e30fba210c6f9879d0ea604443e444e3910a18e4046808b10da138a43ec76310f9138e044808d09c6140c2e784e50fae196c47e87eb090a06f444b48fd8b9e139431080210046113c835854f056e187a442c0bd0172023404486150c76149c271487d9bba1f223f0c6990fae22143f0887c912f3bf429c487d90ea21e6046808b0c26171a43ac65b10e316d4259483788960e1c21d837b20151f863eb88711d161f840ac906f106d21c6046808b011221d427d84e110db18642e3469991fa381c43c869910fa1f8443684f710e218ac44b50f982b241be0438089012a35f248ac65f0dfe444a46fc4eb22d11a6647e8e0710f241bc046808b0d32233427b8071122a1fd62e6865f0dfe43e234cc8fd1c0e1f5c43c87f520de0234043808b011245cc03888d10b9a025427c8d7d02b223146c784df0d32237a8b9c8fd1c0e1f5c43c87f520de13dc316808d010e022c04485c50b8e174430c84e10b9e02546be85e10f66056484d890f20be19ba837c7eb20de13d432f86ff011a022c03891728feb23f47038879234e13ec272862d0fea1f5c04680870026022c0118071040202544138da28feb0234045906f0fd61fd422885c70a9e41aa8d3c7d70ff20254466808d010e0094009808b00e224541c683811b7521e674588cd10f218b425291a709ca13f44808451237f023404580710b8e24542a791b387021c8e39191b18ea6118a8d3c30f010e00840098089234b04740c951a38ea61c8a703ce0711f945ce3fd90f983e60ae2837c08d0116173403887fa9c0f381c046808921f2139427784e7118a41bc26f84e10f4222fc281844d0eae42ca87cc52b21f212748b950f9811a022c87c85cd233701c44685173a0ae1e8c2e787869c0f14ac703516b8ba219ba47ecec711fa20da8b1c4fb1b1d457e37b82ba91fb0084009808b0112210c08e811305761bd438088fd109137ce046808b1be5456608a914f85761bfc3d6864e9be7172c03888569b27021c009808b0046080c1304d7b9af6364c1818df2a28f15a48a1c77f0df54506186808701160aac12f5113821e0aea745c30f010e02248894e0790fa21e47038e8b10d935fe70081711a9d35a66b48d79058635fa6f9c087011237cc6c94e058dee0ae2413c1eb03e6209a3ebc7d705f9363e04680890a2a137a6bdc08b1af6363c0b881731c09363e6bd80870116354c0b78d8ea22713fc0c84e8b89de12743ce87770ea63a2a87cc86d119a459c83747d7a13e1f5a864c49f1c1711442324e07822621b26eac12d1ba91f5e6ee87d70fc221b415d86fd0ea613dc88b88709bbb043c08987ea8faf377427a87d69bbb008400981171d8e022c04482bb0dea1c0445f88fd8c7204b46ee82c88faf008400981170176008c10980af20fe3b1c045808911fa1f5c15d86f50dfa1c043a98e071c16325409687ee9c17050c0a78ddd059218142324e079c0632646eb82c30442382c1a58e0691fb008400981170176008c1098ec711fa43226eacdd51a9205c46eb50c98116022415d86f52192377409682c311ca05646f84ddd9bba0c0c6ea50c98e0244f4183815911ca378e31c90c891fb00840098117017602bc83f8ec701720234044911309be1384281844d2282145419d90f911fa0aec18e86fd1bc6328c3a9814708c9450689882bb0dfa1d4c24f8464a26343e447551138042004c08b84fb22260aec37e875311d6445e227848d08c9444e24f81bd0cb2385287cc4f70c7204b4246811108fe42ec23250f388ca435e15d90bd8dfe1d5284fc0870042004c044811d0315399e009802303f937ce6f982c31baa399c0ba8d689d8f02e4010813a8b17162c30f4df3810e02247628df102ea35e23cac7950efe159a6bdc087011602246bd8ec702ea37ca84dc90f063a21d284bc0130046080a84ac2c920ef414c3264df5811a022c7cc4d93810e02246c98df49fc718b483b4d939fc6382c0b98d929d9342f43e34df59bea3b2283bc2c90c9e414e34b87ac90fb) (ReplayFast.packedGroup 6 0x5cc6cb4d8382ea05bc6c151a58c46199a898c06700c639cc09f8e0ea1d7189c33650c1894e123c47b506b863243b2662c1f10571321687586509907320c64c8c8102e2325a641cc83190a05cc6624c8382ea05bc6414e93875621dc25c4de184ee09a468c85fb1a0133266b78d0e801b1be415d4001801a00046644dd5861a0aac1ab4da580ce36941da83bb1c9d36960338061194e0eb46524d7380c601846f0487790e221da094d131102d04960948125223535be1da83bb200d247e089846a90ef35bc43b90c12396004400e890b043e247c8d24d6f90ee43040308d4320d635bc66c85b51d2535be03180611982437c6d290df00ca018467d80631982004400e8d73040633b410e8d090696348416181f110f521de03090c110ee01940318011003a47848358d6f1baa437c8ef8cc119f636942d7820319da0874684834b0bf643128f1c2c3101537568ef806119b2019c6988dd5072a478c2d48916a3c7070c2d48894a3c3019c0308d43076a411a8efc06700c60ed48e6ceb702863cea8e5c5b51021470e0328063028e053c7364e7b88e239ea8dfc1f111253e5e7a582231f2d46ee033806500c20ecc1df8cf4a35346a4452848911cd46a6243849b114135ce2d285b31ae5469e10e821f1a1142ee8a182b89b8f1f540e08f3a853b46a414e4d6f818602fc29348778b5e21dc6b780610022007410190bb218246948d38d3f19b2371c10e85ff1a11469e031821f1042371c29d8e770ede04fc8af51a580c601848cdce8119da050c78450c18b6a45ca85dc011003a080c48590c12336124c41081f11225242e032806300c2469243bd0bb1ade0194031806105ea242c43b91a599f63a3c0a18f129bb701940318061234a32dc0a68ddaa34b0194030814702823272860c06500c601848604877a2e616cc8cd8011003a080c0328063092621dc4108913025a07c473d519b80220074101806500c6018440d88ef03e2430666e81471cf5242e85d82f5121645cc2d690c120dd45ce8b988e7095222828b9c493092e2292898c8d3041221aa485d0bb05ea35bc0318061002200744858cc11a7e36942ff8d09043a247c676490b9ade242c887c0631d7e050c7a2490ba1760bd46b78063221e17fc74d822110362084405890b102d443e4878011003a16cc10182f51b4a17fc110821f1ed143e60a18f46a183124c43b891704122082661c06700c601846a18cc308e234ca85dcd6f00c241ac68b8d6f20d6018c033902320323aa41db8471213716d4450506f91e621bc104881aa0d7030c05f865b0c76149a801cd15028a32ea6f0c6b51bc2328403180611fef04f465d4de180c61ad40308cd08d6b1ad40a181491bc11ad6704813f1ce104be10886b5025d3f4e00d801102393bce0a18f2c9c2f04fc0a18e169ddf018c0308cc319b604f46574dc79042070c406490b89de242a3b6cdc70ed93b1e18d90db06823ac638f87ca9d2722940e188889c0f050c0a48de89bab239c0e1888e9adf19646b7485583d607c442a4dcb89fa199a6b7c5b5018602c42258d6e9b8b019c03180611d42343c0a18f249b4b206c096880a9b1f088410f8f5e9af720446b9c869041222ba6b7c06300c23a9468981431e5124ee1108fe09247004400e82028eb71cbc3ad491f8b5e080a487c0c30162112a485c44f121242ec859490982261f22480c3e700f1081613482048007000c10648fd835a04d21ccc359075e0e62475c99d092226ba46dc1cb119b09dc10648858082221245fc047221d22e621a83a2915b0a248dd48a786ce0fd2451c6430cfd135626a816a913f0dd430f489784de0842442c0e300e921f62dc861e90eb04441a184650e9e1c72436c3110322304c430c0fd02d521762ae86051832170c1f5822b098643041824857826a0bca428c10f022626423f3c10f02261f9a426c1f303d62092424c7a30ef6159a421c5e70c8219f23fcc5cb0ff120f60219106906f0dfc41784670c0e15b48a182ba905f1d54413c6ff0579205630290f2900313fc2a447fb8c860c9c34047f986fa159a22fc60708be15b23f7cff7031d1fae2ab8071121217023f2c5510b96159c204873f0f011f862ab82330b851f7618d83428faf01340534707a02234641d8901a872733bc7cf83b11f41024625384f31ba100c61fb8f9e804b3b1c3f080911d160e4c01288490fba021c01080130112046442181111ba900963eb8e8b1d8e00c43f7808d004a004c045807110f21fec32d84af0fd61f941c5812d06fe3a7a018c7d721f21f5c40a8e8b011a022c044803110f2196c257808d011601c47638087004a004c1c5870709f6150c472812d0ff11c1e76380870042004c08c870711ca231404a8111025a3522383cec7017602e46c7833b1af51a6627b8111222d0e4e0488e8b0fc21a643eb886110020234043808b0112025403887070726242a383c92b017602e40438025002613ec6c788db071a0cec49d8381063a37121c9c1591af908be320870681231a6404887d7045e16c41c944e3848636b21c9c82f11b621840128013004624ac1c68201070207b47b6422f91b6247c05e80af004a004c41b88b881230244117830f109223ac45f85cf093e021c044839308a2239427e8190872713bc04380890f3a1d4c0c5810b08c908be04887ef01221f5c04380250026212445f83931146)) (q (ReplayFast.packedGroup 6 0x43943284d979dfa14f26c4c4d702c932ae16b82cd0c3d329e2a18666994b07f42bb4c978c4212c2493c74d08c5248e40b81150fa9211622e861e8f9f05d40b78d888d97002c09f800b02820184005813d19b11a26005810b1ae50e7e0588011225904960058125073e042c898439f80160524092434d863247b2162c21f1ec5049603080670016018c65e813d19a5002e1d580c30162002c22587cf124e019c03081251a1e34341d68d12824b0d34365800b8f9e002c0308fd31931002e6cb87cf124e0d34005806700c2067c0928bdb1a1e343420f83ad06b2344c2a1839f0d120b14647468980c2015c03f80d11bc21ac21cfc06100ce343c0318cbb08f2107c395839f0b0217e468c41258f9e019c03081251fa6329a092c34d124e1f3c092801b0022150c27f81191089049649387cf069a1a240058d97024a199a422c0611b4a32aa344c0610036004408e8bca824b018c0308125192a379432c8922824b049433286630022007432c81fd21120c02092c4790a0619942a4841f016200447df86650a9204942ff80c100c2007464f8ce1191a47d442282371bd9049603080dd04d2381c0928fd31949049605f806100ae006c1ac8845062237940b18c9b1902325c0e5803f00fe04943444d978f9e01940308fd319391f3e3e78dc71b2d379600d8011022d371e03380631fa6050c6f24d9780ce3f4c7074d4189fe12ea3e7c3ab069a39841d8892700c63a7a29dc1cb041511ee23d8d0f077a401a23dc3b7075e34321a6c34d0756007c00d801108f613fc1c387cf023e14ea487c62b0c9d1f3e00d8011023e019c03087cf194e0ef472747cf876e0ebc652447b921e11ea29dc06700c232b472c83b11ca911ee1a6800b00ce007429d8d971b8e35043e78e57208a3cec1dd853308f640e272bc3ab00ce018c8d483bf1d6a11bc45d4dc79b2e0eac6e391a908da22ea6e3c06500c600748fb83b1076a40fc7e08ebf23d611e47c5821f1035365e00d801109fe04621a6c00b0a060d346cb8dc71cae398c2a291f69cc7140c1d5854522e5395e03380610a06018c6978d31197a14bc237854511cd371e03380631cae1f3c73183bf1d6a3fcc2378dc69cc7019c03191cc9caf0edc1da910e9b8f088440d4d979b2e243e1d5890e9b2f002c3c8c5030a8d0d361a685ff0a77019c29d87911cb20efc72b4791876e0ed4731453b80ce01848e58ca6869b002c2818061003a365c8fd91e90a8a1e441a68d4123ee11b41d988e70a62335a1a6c06500c60d341db83b51d7e478423c881a869b0d3406080b100ce1f3c29d821f0562206c40688210622123c6e351fb8a060eac06180b10a8e112a8f4c06723d247ec1db91fd876a407a8fdd0171c2f0efc80a4d978756019c3338d971c2e17fc8fc83b507620edc81f51f998de0eec63451f780c6018466c8d3f198214cc23c88e69a83140c033806300c2334c6988d41197a11bc47351f5803600441888116a3e717340f982bf23e3450c2b7479184a61e428f7c22b20a947b63e0915aa3d3019c0308d0f1a2a0ecc68951e7996e051466651bb8486442a7dcc3af1a090b1605880110589385e033806117ce2f841d78bde840b08741024e078182018400e8239046e381c643823b1915382e89b82ba9c0f08f41218cde9bdb090467e4d97803e0044311838a996313a4705400b9fa6002a657c62b229d32a679483b51e49328e10f8f72924f0eac00f8011070d11ee8f5847b0a751f3e03380651f7646ec7dc453b9f0e0efc7c2400b8016019c0308ca700c637940a18e0e858b3efc333400b801614ec1d582c5121e0ec41da8e530f9e365c71147cf80ca38c423dc21f10410b1600583b7076a018c1628e0700c615046f581431c290b1603181d39c2e37b2005c061195e0eac005887722e612e4656400b80c2019464e8063192a328406180571932066c0a28cad0a8232ac6d28413075a037c32c800b072a11dc23d81d30f9e0b1404280811952325c26b88a68f9f01840328c9d04ee09a465885fb193d0b160cd9155222a0b120e9c061195a328432c8065193a072c0e980f719361de43d085750ad6192c49342c5825a084207bc1d30d21002e0308065193a018c64a80570f9e23dc1628ca304ea0b0c89986b30e4e002c07b839f0b0615fc8ef4ca380c2328c65842c58b0209dc8998727073e002c1b0835f0d660b148efc64b0d221e828e5ccad076632aa651cca3066a19ec47d453b8a5614ea860c20910553a4e37d86e1044914ee1d580c3016214ec225843b10ee018474990c11a7d248e18783008a773a4c21d83ab23960edc49186510f561dcc29d80c30162112c8ef51e58aa2159a8efc06302863afa491d1cb076e0ec4491843b10ee019400e91e71262477c8f491e523d715d466a51e9a07e17e482151e780ca00742d18cd523cb20ac8f0d1e1043e088c7e085ff1f3547867a78f8b044217fc7b451df876e0eac06180b100ca16042258fc0a39721dc860843b10ee019c03290451f7617fc7fa8221190a20aa6f4c6f7057d248e21d83ab018602c403389230896395a491c43b07560ec41db890f1ca6472c6f489231c4537a60328e3100c637a443b821f105619443d58773028614ea703ce071c25472e0328e3110ee15d4711821f1056194427890aa9d3f3a7c0a18f229d9b0ec48054d978aea248a6c1cd831d9a) (q (ReplayFast.packedGroup 6 0x477e31691dea5c31e8c97053378386336409f8e76a17b42f4234532ba16a0d4a3acc2bb0eb211fa960d2092656148a94ac1f325294a360f892c08f030e04243928c8e631cc43c050658c0a41923b6c76d0a714cd68fd90d1a1a20ae2999c28721894cc686c932f9c720aea996c6f70d6d4cae862843724114ca62178522a28f451c15c532783d62802992c113219940f681f903d07f63732991c18f0d4e0642990c113252d4c7e254849316554c76251848d16754c6e063844aa633041c09b53178c8219fa98ac017004e0472989c37b0876126c86a8de0a193044c86b90c8a62310ec6cb50ff80a643fc1c3530f8c5e2cfa986c02700561172944c11325114c2e05b8526a6130dec85353078f521e142c35305894a4a6a981c5030d014c060e1834496db13d45b652ff89360dec21d846308121cf43a852fd8c5a45a2878c4a106f643c46f052fb802e00ac1c34b6d89e213ac5b652f99ba2181481852f789e22cba97ac62d0c522b0a979c1eb0f6d4bc65bd84a7166d4bbe56f849b156d4bb614a8340a5d72afc2508ab2a51b113c8185207a51a481c2558de516d14a36976928d25d54bb65b18b79092a2cba975cb5109122e5a974c6270c5a18a457452e7826a0ba2652c02b0032156465252e5885e10c494352e3893212b459d41938112021c0c952e18c9e4b7e316862b15414b7606485229b2f12a46cb52db8216453a96cc1e722714b5e0f582b88eb31bdc3ac52d5a45219422cec5510b394b4e8a18932a4a3141c92852d183e607c44e652cf81ca1802966c1f303e2274a965c50f0a0e2e5a964d2c9175613b44d952c989ce13cc4d552c780da0552962c4f109d62c4a961c4eb174d4afe31392bea58307cc4e552bf8c562e4295ec6290c562e8a0bdc10f23d205ea95dc367257301441c452b78a162c3a95ac1eb14594ace27c894aa56313c45dd52af96ea29d48b98a0ca1cb439432652ad8ba20a3c30052ab88a62da2954d1b10f014a9e2278b8ea54b07cc0f889c2a547084c2d052a188a240c294fc3811df14a762878b92a537044c40a4e278b961e1a710ce191c4e1604710529983d6283a94bd0d708d549a69348780a52b07c44ea5069802e41a2833c5510c52419a949c6370d214a460f889c69b2f070c6cb528fa1ae1f22946c48b09422cea945d19520ad4a2686b91cca50f18ec33e528588721744300528381d20ac244fc373113d4a060f9908486eb00ac00c8374a1c30a3c870437586ea0d9c652527f8aee16c41c3527d893a49ee08a8814a4f313d427c84f1131d49de27c8994a4eb13e44b8527383821efa413c8270f0549c6147825aa4df0e04464526d893a205640a914ea4d7045486652698ea611aa933c6290c9949963148e0aa4431094910526383e224ca3f2c43b0fc9498608a8e0aa4bf190c340525d822a0aea3b1c76308d549069208bb8a4b711442278b8aa4b3421c2b45257851a1802360c6c109914956914864ea4a712ac2568b4ca4a3142c5c5524f861a34f2926c317242d22d600588b49113002c44451ff8c5647fa925c1af066d492601480190239491e013816aa48b042c15d524382260aea8c6d18d0c9d49062438b9ca47f0c04613523d8c660c6c337523b91ea180291cc31922b648de85f8304a46b11a4919c7530f0148c632085a0a42b48543e3522fa32a1942916c65919a13dc67b88ca0a4571bd415c52299bd21e8a913c63b1fdd2e562878b94a433141c8f6515d889e48627bdcf7b1a290446088915ca44b006410152238c16199a910c4310c013b562278ed4a43f0aa4131521d8616433c15c47c18f82193a90dc37f214d486608a8ed58c563b5290bce3520ad48563d2915aa2db1e1c8b65213822a483a908c00b0fc5483e417846aa41b002c44e520b96ca123c59852098c761a02903c49b093a121c5a0520183ae080a60fd2010a5e14d460f52058c4e3742901d1670ca1480660e853318f947fe2488dd090db13fc43647e586fa1f92150c0e105411ebe06c87ae921313bc48450c989d24322343c0df0d0d1e9e06e87a69b1306c46c448ad836622b247ec10311f947ee18d90da8f9313bc3e44ebb89d23aea727c0e90f2504260d881088b1f163c727502b850a40aa178c1b105e11ba614186e88003160400051f7886e47ae14380caa3d342e415d51cd8226445a8e5c327114546a618a88a2a2e707b42e68932a26309f410c510f804e00541014fdb83aa085a769c0d90001000e07380a480030004001489783a2225a3e7c7cf1fb63b4a830c6350c5618c45e34ff3966204544c1410982121352105c1cb04ea082a373c0e30dcd3efe2ba81d7040104860d8812082ef13b40bb4dc78c4e371a7cbc59311713bf608484d902d50b167cb822105893abe19b8eaf06613ad675a81eb03e2257275ac93d03e62532731c4ff20d93986046806305ce0b8487b861f06ea00b272bc30f06a1393e309860d0c3243dc13e82149c0f020407a81a122353796246849309322de2473c0e91201233603c9107016e00641d048c98b96159a424c6290aa2212432646898d12232424888ba8d13127424588e68b3b172c83341258b022332005c0630b3a1a24092800b1bca0edc6f6c1491ced3796031806119821b2e0a58cb28d131b2c2cec59d0d113786274845108c5249e3d184e908a2249a6e3d0610cd908160e582049b4b) (ReplayFast.packedGroup 6 0x491e92382369f93155c7e493baa77f3fec807866b20213f262bb80511b613d7627884f516f536de04693c49b634efc93f4da79b4e3f246db82411ed1369e6d3823b048636c26d3cda7047a3d729f3c319060d4f960f3922ea7c701148835375809e0652820d0410cd6410a0b0c16126e94f4e06493d2a7c309ec14085c2a79f155c9e793bb06ea17ec93f85c327bf005c9eac27b046d37b627e93b727aa4f446f653dd808e441a9edc2ff20014c6e059931a9bdb4f1c6f693baa233031488c53d5a79e4f52783d39d1e0d4f662e79204a7af17ec76753d58aae15dc2fd8ecf0b860d9c13d83f527a702dc15853b78c460c3c9b4830f0c464edc33353d1a71e37b49e3c5e324423b3a9dbc4fd276e0c3c0c38623278e07ec1558dd504be0d4c2ab82fd220e0b5c16683250c3e4f442f185f901de3bec00d801f08b94f467088ecf084a4ec29e3d207278d4dbe05a80c926dd4f3e7ad93cd8aae4f2e2fd85c2a79306bc0b553c7a76e33fc37793b719fe13f40c3818b02d602cc0d691d509764eaa67fc02719fd4ede1878623276e199a9e2c36700594f0e1b393c1a4420fd29dfc3670aed4eee9df8ecea76f061c1878cab09fa4edc9dd93bf8aae4e6c9dec017005649fa9ddc187061e32ac27e8ecf276f0dd42ab8f3724fe0fd400b80c9046d4eae5758e15195a050c6f54f378aae170c2e385e31bdb0dd41fa4cab8556098a575c85b1bda330242dc13d027e33622accf371a52052472a436985fa37520c3c187061e188c65585a3277213fc799804d10b60e1c851802b003e15641b48d8f01360aac12d835304563b3c18a85d10bc63bec1929207056e187c31293b727562baa9dbc66f0f8a4eae3858304a1a343443374cab830e0c3c31193b7277213f49d582ab1baa0d4c2b98cab05f92bae38187a30c9628f45e390c715d54eae02581fd0ab64eaa9dcc30f23494ede0c3830f0c46199c27e91930c32170c03885e327630dcc1fa53aba326012c0fe802b2762171a965d2cb171e142c5d552eba5d6129c9d5536d9a2a3f941108fa6a5ff012c79952f189fe151a955c5d10b85061e9b681871e67155c2bb44bf8e161e5c25f83069c9b0d0411d9238830f061c955804b209e13fc25b854c994b0a2410a4187994a4aac9b686230aae15dc9c79207009644b49ce80b3209e0fc41f581e709fa22143338183030e149c26e844d09624bfc7268319232a3a8c9784e4d9e6639340a48d20a5ff48bc54d8bc1170e2d7c2e784f125fd3bd63198ef4a76b0c5c5754ca5994a4aac9b685570aee012c9d8938ea7670c641a153ada75a4bb29d8d12d016e0fd29c7c5571d9e171c0eb939a994b4aac9b68ca4924f4e3c4934ca999523342955c55727614a9e95592a716e54ec69b6857704a24daa0afc15f09b94ebe18c86f8a75b381438d53ab955a2acc24e8ab6a753160451d533b940a10ec5184aa986322aa24fbc1eb267527964f2831713ed4c462789310a74f07ac90e49d7863a0c644eb4d8fa7363b3a5a9cb5319c6363c7a452e389564b8a9d2d2d713d14e8e18c8b02a7430bbc9cfc1070c3d4e7605a80b3066d4e6e2e385e5046d4e66533849d14c14db642d936ca7130acc9cc536d8ae24db476785c70bca08dc015804d070d2d4e5a99388a6d74dac2e15399856a00b29cbc42908954e560058810a7270a2c10a4ef389e24e4a754cd171de63aa2554c31d15514e4e21d853ca6df112c300536d9242216c7674b538446087467749218b622d4a486c921121a141447d535b91ba121c47d5359a6b64d625a9c5af16a5350622580b302d61bbc0c54b53a6d616f411583110c4617e42fd866709fe35049b7826303ce15d45a99207207a4dec978d36d163d40f68ca8ea296a740f45a98b1b96364bc281ed03d245e4e429b7c4ff110a06249b74d418c460c446a08666a7232d7c1bd8b86a71f2be41bd8b04a71b187417552efa5de2b125a9cb5f170e126c5e04b1b894212745a9492796522c9c5828b1b124e43ba9c5c31906094c7e24f931ea7133e546c78d00a70f014408e5385863a2a7a9c1c7050f8d040627f8d3c81ff03fc080861ea7030ad4175537f82d6062a9bec4fd09b54dee15c83191a491be637c82b8a6d74dac18886230b5e16c42fd866704be062444284b126df481c180936ea6db2bdc581843b26d94de615c86ff0f5a4af25deca3104122ef29bbc09b032121b6065809b10d94dd622d84dca5cf0c0497352bd8c9a456c95e53738c522e8a9b8c319066934ee18b8d3aa6df345479581491c8d4db61bd849b207d4dae3118e62a6d313fc3335215a42a43aa9b3c09b04bd4d9627f9088a6c729fc24b8a64a6bf4d8c251935ea6c72dac24b8b36a6c34d8c2519360a6c72bec24b8aeca6b34d64581535b894a4d6a9b0c48d15dd4d7e2468b42a6bb004400f806100ce0e341f4535b89322bea9aad355094612345a05359891a2c3a538ca710942122c5314a7194e21254530535795da125457d535596d2125c59a51f1a3e20ae29a9c4eb0eed4d460f99196a69f002c41d534da5d2192a9a5c44f142d4d2618d8340a52307cc94844c58c62143c22984c50cd94d1e27584f516e54d1628c86829cbf13fc72f867ca5571144955534389ea2dd28abc6ff0f5a455a9a0d0b506ad4cfe2488ac88f83189c3e0533d838604b4738533b80da338a99cc3eb0985))))) (q (q (q (ReplayFast.packedGroup 6 0x38442d88835101645cc43d409f89e21e1a01ecfc3104211d4106860b0c2a00f404f84fd2151027e01e8615017e02c400d801102c6137433291210c4a190c04f87df22b221aa04fd28b229e079c49181eb195620fc08a87d8807b1894321864f0f461d7c0588011007a0c34187809f01ee21bc43987df02b2460a07bc6250c9e1eac3b984730a7202fc00d816b0f421d5c8a780f7062a11f43f887ed08a642ca23ec06500c605bc0ba8d6888e7139c27987f081ef189432787a10e024374164403d8c4a1904321864f0f561dcc3d087010f4611cc18a867709e214dc29c80df0aca00f43af870b0c2621bc828830507d608ac2e4403d8eae1c043af870b0dee015c16382c90b3a23cc229905123060aec15c830508fa03dc1ae8419007a09bc703459d8286019c0308d330b02351a2b2c873120e411c163447388e61a0a23ac641104212442b288f288e717ec1a9420d90423f0c106847308e9159600588a10c4a16c440d88ef03e21672239c4ab0c8618942398565025a14243ef45658a121fb2239c643061e1594239886f0a0a21ca239c6250c9e1e8c37b812d08e515963058dca88eb20847e1862508ea12ac2404509895639d223ac20d08ea20842858fc309221894309890f0f461bdc3a682b90f2e079c46e84ef214a0ddc2b28577125d08364108fc3041a14242858491121e1e8c3a6890911b921662e591fe8a133f0c31286890903193c3d186f708e70aec1b0c113117508367e186250c82190c106886f20de41dc165420d8c8619044108fc30c4a1244284847310fe243c7f187a30f421bdc38082cb041a113c469420d84ea1d5c005806300c2120407b869106c20e6c3949115041a0ae496b821f043a21641558cb888e720847e184910c4a11cc32787a10e021d5c2408e89059615fc8ef4e898c4a1244321864f0f421d5c240839510d21a442a885b110f511ce321864100ce0194031844f08e604a474450478412207a7e1d0f5127324e4321888311ee4bb446b80630036004408e84b5025a044c6f54939904243d449c92f7018602fc29388d709de23dc976806700ca018c9ab8fc31d82411c9ad87c50e9a47329adc6250ce219b41618581110619144985357896a43d6410801b002221dc87a93098cae04746b9490d90422434285850711c143d631d863f123618f4032801b002243d445d906f023a127c0898e32a1eb0194031850b26124d6c49a90f5106142a685484dca613019c032850b08f211bc49a883104123eea97bc9390a1623da854c0bf0036199c1878162923721bc2858886922713dc23548a5a47a4e0c854479f99de1604687468580661a143cf48219042244c48d800b0b6a229248bc317058d244e00588a50b62245c48952ef8bc23b3a48bd2ef122e47762a886290b964772977c00b0b562292976c68911ae121c48d468d8b3e4e4a105c1cb0d1a082a150c26d0541058627e81608ec314dc3b08670a5d70aa415180ca9fef13ec7fb52a180a2428c08c52578c7619f41469208a45f12dc631521f808601d22fbc6410bee19fa8f4c44920c146c627a9308a26f42d4300510d80a20e1a0bbd1e902ed38d671a864c9ceb043c8a745e98bd239d287fc27f24ad434628c8feea0c30cac19480ca9fef14542a44feda65e4eca7e4c1c109e614e279bc09b243d39362e186e90b4137b616b861e9b63038c8964d4189d24a82609c149027a32e25e3c30f18252a6e0db8336950f13d497b4a4f884a112a490d2eb25dd061e27891fe807300e4188818723491e760ca819101fa1bba0c3d3b70072061c27e84ff150e155c9b58a4f0f3a24841f78f5b005235043004a879e66428c9c38a87114e1e72543c0c726fd29be9da8b2894a73e7410f8d0a8ab7156c9de4a4f89fa4dac3ce8f5b278128f683093728f3b2484767434d8632434201cc34d26aa00e21a6c34d26be00e23c8c5e527c2180235ac5e50b850d3635a8039090a37b49db879d0f220d323ced35709161284577473f8c5244da35ad2070073168c01c42978d6a33447fb8ca0807300e42ab93b7279e0a5c1bb939127ca15da14bd3c70aae1e7487f938f11aa0a5c5948a9b147a2d7c5e382950e7e3fb23cec577221a0a5c5948a9b147a2d7c5e3829503d63d8c39fc39517490a5e14b86510f461bdc2e7920309ea19ce96b8a14852f29f454c8a6f09ea43bc3d1874d214e2a1a01cc557007215dc0f385571bda4edc79b8297245e19cc39f83190b9e0ae414886ff1a5a284a39fcb0306f62bda339ca7b06f629b214bd22f052e393418c82b905221bf45098a050ea6287c27a90a6852f29ec52e84f5057219cc37e844d236107be0f782b880730ddc2ab93b721fe3f249dd8db1008e0fac0b68a4f14a6393418c8039052213d4509429183d64eb201cc3190b9e1ddc32f879d20e242dc389873f05220a5c15c830500721032726cb0325da173c27a87b694a729ec4e98a6d060201b40898ca0949f3a8c3d187ad0dee1c7c5278a530632393415c53a584760d02529cea30f461bdc9ec84f52749293e75187a30e9a293c91c831904564aac8824a4f94a2293c27a90a714a54fb62ef85c2a7d708ec182467386324dec8b782b90456055c37a85c309ba417c2e885030ce54fa611592389e6f3cdc7ad93d0a78b08ac18252ed83d627d27e2c31925d93d5627a84f116f1138e7e284e31ea9) (ReplayFast.packedGroup 6 0x33ac1db8f849bf3005c8974df185120b741094ddf82b244fa6e2c1f1106936c62f691ca9b3317b49434d95863a18b4863905322b5360621b842f183135e628390ea82cb13ec27f81649ad3199412f4041808236c26a3c31d0609350e2ae93ec9a6701248274cdb8bbe3062661c6630cc2063a657c17502de35e264ac61527192a9e593831d154d000621080009827067406f86b0936318dc10489168ebb109c1d3466d8a0e417c3ae90650cd925de8308680927324e40b9816f1b2924e66c081751d95246e48d8d5c926b24346a84931803201d2497cd631bfe05c470a49239bee05c4706491b9c1e05c46fc490d9be205c4701490783e207ac52448fb84423a3a479c8f3200523de47b814f02863a6a47bc8fb1971074e47b814f03a523ee0a28d0891ef33b40a28cb491e7053c0a18ea691df0c3c0c841e383c608da46ed0e925ad235e21788a691a70d7426083ec9183051464a41dd83ba471245dc1e320b50d261a4866691170054445488f836a04e22cec59d1826327a445c0290711221e09e8d5691073e841618ffc8d1f03ac347487f8622040243dc9b1038625da141c1dd0506084a3e9c7d30432041c062813a90ef086406281388087010c08e4873885a0db41d4486f8b1e3f5c2bb486b8846105c29b486388461772426c4fb0a2a137241fc28b043120ee089915e906b44e430191469043045427b8814853b036414e806e8d2b1a54487481b89564952405c42f07e920262e89104900748842f185c08fe30fcc26d47ed89f245b23efc30d23551f661348ed28d5b016435647d3a1ee085a3e0c08b010e0974404472d883e0e62361c41308e20e62344c0eb00c206dc8e341e5846e07942e0459d8292050c6ef45658aae170a1b0c5e10b8508363a6872c807b00f410688f7104212ac32887a30dee0aec01e836088eb0c9c17e433989fa34f2106c03d08e9074e0a18e80807b074c01e882100ce018c10685650d1221dc281867d067221dc410859d0a6604b403185f91d7d1a26410820d092604b42b2820d0582018c17e8ea68acb08340e984b5025a00f443b85030d020c5441085050c720b2438186f70e9a242416088c1057600f443b85030d021f9c27e80c1017e024c1984345862a4c0a106c20d0a060d1443b88210cae235c410849300c601842b24345841a140c1a2468589e214b60f8847d8b961eda106c1d3104208343fd865710d50836106882108fa14b40e192891115195e277928888fb08340e9847d0cae11e48ba8dc48caf08340e9847d00c645d4738459d80ce018c32b447d9042124c033806300c211f42ce8aeb195e22640e186579cee11e479d459d80c601843fd88830acb18ac575914e88fb002c904831508fa120486f85b510d112062da888888fb20840318061266e4cc2106c82100c6124c1a2820d19850d1643b84b483a70d140e98649096911ce2d6906e83a73f4c1a280c3017e149c410847325ee018c77781d3027e052473c44738cb235ca202c6311d9245421a2cfd3018602fc293882100ce018c1a2847d080a11cc1a2847d0c4e120229ec113229d11f63448473904211cc249847c88e70d147e980c3017e149c239847d91ee11d6005909a88e720840338063080b142c6618ec1027e396a1a2cfd311f62084031806109264eaa19cc46f08da14c473942fb89de49b2106d0f91d8100f687a803d0d1224e207bceb1276500f601e80f7041a0ce443b8345080a190c441882100c60bea202c03d01ee0ce406180bf0a4e21dc106882103860c04796434581ee0ce443b88f6867300f407b820d1042030405f834511ee18ec31f8339123623ec18d84050caa4002202c01b00224c2217dc2fb26790d161a280f710424bdc321803d0c8224c417c8883018202fc033806500c610147508fa105860cc4239440580ca018c23c90c11d090d1601e80f7041a18fc410850b0c76221c03181c3025a39c432b8e76841b208444c88770c76226c285888e81ef00f41a2888f007a0d1410688210c921894285889b0c8603da1a2c20d080a11d431288210c9e1eb438f8649007a01940318061038643641a282fb19a23c34738822123c511d6321890c880b192403180610036004420284fd023e12d49d544059042070c2024457862e0c1a202c20d104213c431288210c9e1eb438f87ab0ee614f41a186150a061e8c36184dd02ae115c23a8d99080a374222bc6250c9e1eb438f8343062a140c39a86250c9e1eb438f8343068a03843d1870b0dee0c6422b82b906420c2a23ac3150a061cd4401850b0fd911ce03380631d3a11e47fe44578c1613f496b906d10c503ce079845708fd083601e820d0cd202fc32480c300c60184293847305f63aa2239c20d017e00f4324806500361f0418a92e6841b192401e820d08e60bec6b9862525b511ce32188fa841b00f405f88210c4a030c033806500c6018410686450c8624d444d85270fa6070c0058e791e2a3cf466d918d024e0e5c09f822101b21a1496a420d807a189432480f78c9e1e8c37b82fb248a35ca01ec03d0d123f0a01ec0c3017e00f4293820d1f86192403180610036004408e84b51d82350c09f8e64807b08347e1882108ea00f433a86250c82190c32787ab0ee61e8c3bd84f10a6e10e407b928b1c22002c239883b100e16c442a447383d621342d8939481ef10e443f843b10d2)) (q (ReplayFast.packedGroup 6 0x35940da8f268d3b0b64361469b8842105c20e8d5d1ac2357c1e586e28d17352426ac1431a990b8e2698f1a83bf163c209827d01b60ed40ef868b005e00cc01a8d4f1ab6075477b41df80be2fac34d869d0e4a0e6c2bc8fd9042a08646a9802703be0b8c173861f1ab209c40cb81ab0346359426a8d4a8d170ed406d841300be09f403788fd1a96020434585790b2a0e6c6b387270d860b8c6ac8279034644ca361c213004e04da345c27d1fae08648f18d4e873300fc1ac80df0826017c3a287490e4e1b0c1cc839b1a9211b42bc8d651fb206d46a98083039a09cc34586b101e24bdc09d46b3802e0852161c269025f17ec6aa4007828a358a002c1a700b60b0c00291330d661b540048210800b0014003812ea5ef066c0ce8d4905c63562976c105273d4b6e6a680e90286320296acd5f10e6357283ac41520e94ad6009808d015e357c03a83e51ac20f4c8ec8d5ca4e3018407480caa4db0674135877484e3020c1389132a45f104420b8d5d1abe359c2c98872a3c7087c6ab82d91aa147668f191d91aa9478e16d8f40a3b347648efc19b0332352447e8d4aa3b3077402f80850822037c3ba874323b2037c1ce8d62a3b322fc7a041dd84ca099c134826d1aa635440ee8d6680df036c03751d381c210fa8c1c2d91aad41a68348074a2cb0b4c6ab50a9843a08846a78c810e8e02b46b0474784ee160421080e1215232048a58d631a9a0e743a3876b0bad42a6070827704420ed400050778dc6357a775c1970271164677583068b1716442c55057878e3e5a81fc31101360652801c0cb0bd2474c7f74f619ec234a41da903e9ec30eb41d88d3e9eaf12942558b749ea70c6450a4e9f86322c8a553caa7062e2ba2738cae5062e2c9252fc319063a2a92526c319154d28fe5268a3f063a297a526c319062e2932554cf2b19a2051c7384a6f955229ba72ed05715c916262a885889baf051c0a6814f1bad2fb66178c2b08062fb2729c10f0226255a0afc4fd02bd31ee74f8d0c98cb3d047294c37986e39741ff8d60986f100c1fb8d5e97df2fbc7a9826b1ead2fbe13382711ec11a9606e83208a6b00ac0f093bd0719025e29a809705561a948e34535a0ee0aac29a804317dd167e21a859e8d1b188c8ec459f8d1a167c01583a897df1884180921f180e318a352c6a50d1e474445f92d120062fba352c621060114d604b82ab238d0e762098535076610fa04bc62105560c0404b40cfa15231da04bc09720ee0aac3538c170292487a04bcc7b01b6033c331916500661884155823906024ad48c180970d4a1c9c34e806f043e30dc2fd91e30b3231942bc85ab18ba105c936839d093248ba8c1c62102da460a63dc62105560c0493840cfa2ca188c3108239075617fc2fd85b70af24b545f98c7b019e31042cc912798de1b361d891de819f033c1d580330c46087c0e588db0da6449c366809703ee05b4087837d070a046c60152d58c420eac15583bf060248ba968c62125a14ad6310830117dd459695a9164a5a30c0462d4c5f8c420c0462f52b5849218349e5523f809a188c91f411f80a2047a91fc367071945961558621247d41de31082ab060241dc8b280fb181a49ce0a18c16a4e317fc6305165a0ee0aac3109164a4db188c3108b5703e2281290fc6210602300283bc015055a0aac90f4fc38c46188483b8fc309162ee40f88a30a0ef188c3108487092241da922c435075148a62458b3ca43f41fc8e351e39fb23f5c13051df870a31aa8e3c62106022f6a8d5ced3096e31b25f8c38517e13b4e0268ed2a31b188c1c25183823645961808c17029230028afc1131325133e0d884cf02cd3ae6073939693df114475c84c2928327bc0e181bd128127be4f781bb12954566075921ea29f2b1c18b8b0496232b4c18b8b10a27f4a944f844c582b21312897c631261d01ee074807aa24703a403c50bf899a235a819c44f09161192739c1151ce524be82b90bf20a91f3e3e7892e9d87129440a4e97810e022c74b48c589ea13ac4624e0189e649ca6f7cf2102863a726c6c639025a40ca6bfcd7f1bdd362e6c58ec302e638026c1c1731b1933868b282b89237360c48d4c8b810e022c6458ce1190e08ec6464ce1847a090467050f9817602e4012833099fb023404585c699bf1c9c1cd4c8b9916337c1218cfc9d273a4c15e50f583e248a48ad42b7805600a415b50e98cba371279ec3111e794376045808d00e143067ec858f0b8509563118254a167188425b50a9876a31c241ac5cb1069426e06d80d918a141de5bf81f1142541964dd81f112a1411e3169138a0534b4495a8a8e9d97448c50c425584aa07fa603c4850cc2198c31081410296053476584a50956305c6038bd106020bf416a8353239e03a460a80791f860f942a65003880631827e1c62316ea07c45064ecb829a052c0858ecb0cc2198c7e181949d97044c7654fc3a3a22f4279ed2eb06a53cb68b392669c0717347014f15877a0efc6354c1b890a307c60d85310a6a31e277cc5510f291ad630686b49ddf18b471a4ed38c4640a2765c621021e26526eec1131329064e08586610cc6064c6ee4ec9870a2f7a750c55d0b853a260f891969cf30c5c82a8341045649c273bc09b04c539ce27b90cc9cb70bac17781b3274204d2703c3150609380e0f988349bff3be48734df18c3e168487b8df099d7) (ReplayFast.packedGroup 6 0x1064107c20f073306646a6420f8102083c1608f4c8713008400d80050346032c06680a91ab2084c6a8805d0206352c0408107020a09940148beb0cee19ec30f8d65034a16e46af841b09821ac436c835d8aba0e620dfc1a3020e04140148beb037e0d6e6ae859707a60f3c34d8c80837f02a46ac82131aa20d6c0df8d6686b700a40818105020e068c010801b000a032c5f582131aa2162c10880cd0152356402e8d4b01020994172861f06b619ec6b281a50d621b6446985b91abd0d6e002833b05aa355a172c67705ca0cea0dfd0a91aae3f1c6aa41a383464c3c6b086d71a99068e0548d590346355c16a8eea8347103c1098d5100ba040c6a5808104ca4554358876b0db2068c6b381bf085a0d6a0dfc1031a960204132840f0426354402e86b10db2068c6af8d67081e0204132805d0d621b648aa876b1d9e06fc2608d6508660d6e6ae85810bad06fe2078029002a0fb41ae835b1aba356c1e383888347103c21a8437086235746b288d31abd02a61098d5100ba040c6a5808104ca068c05481bf07a2103c21a843708621ac46ae8d651abe1b6446943d18152041c0828beb0b1602a40818d4b083a0f446af441d805202a420e92451aba06fc0818d4b010209940d182131aa2017408281070042006c00280cb04221ac436c835d000a2fac1f684bd084e187c2dd82b4884f19d4294441d815206fc0818d4b010209940d182131aa2017401480210036001406582110d621b646b2841d1abe13041ccc3ed06ba0e6220ecd4b07a316f415a42118422359420f8399a48a3572108c005248a35742098d610892178429341bf8036008400280cd261e032c2158d608153040c6a581a30426354413280f1003600840028d670422033498780cb1ac2109c2148d5d1aca160433580a90f16218a054d30f1ac210a46b284251abe130405486bd0ed2057428881bf1a9908466b383990206352c04082650346084c6a8805d07a245543b580290422359420e85811aba21cc1d282711abe0f1c79f8d60883b19ac132886284230f440148d071aba223c1098d510b0201740818d4b010209940d19155222a0b0444b8211041e354c0e590a91a9e3d6c6aa43d18842107496a4399800a0e6432281388733041c0828beb0aba187a15ac3031aa5084e8c1821284eb001409c4213804e084a132c27504ca009c1098275056a359c13c9164856b09d41328027238909d66a882691aaa0014010826507a249c464082751ab2006c6a680cb04de354c13b8d67004e2fac82d82a906623a4415a8399020e3c9a1e8cd5104de354c1348d5504ea356413b8d6704ca00145f583d106760cdc15a8d4d069616ec9d082e5110e35221e8c2770be2359a1ccc6770b76187a1b6c67d0c261702161c19f20e909c61e68daa840b35442ca8fd883bf001409a419d9aba0eac0ce85790b0235441f38fd71ac6353c1cc8686833b35741ac841307560e6c39387450d0d01566ad8d5d06b2104c02f808d07564c3c002842f0bf6359c6a6805500c203a493891b9238209fc6a88d531ab216040ce8cdf04e10156046842f0bf6359c6a68d5d1ab60eac0028beb1902077c2bc85811aa23f5c13e91b90b1e01547ec9131042a009c01592db05c639846a441df86b2104c02f839b02861cac6ab8d4903be223c47e8d5105aa352c13b8d590102304a097c435000a0a0493880131c9d02ae987805d1a9a0f9c45f8d5b01560eb46b2881320e902ae6a691d91abe10bc04680050156355407491b90bf635442c08d66815715e4055914b1a9e08746a88079220e02d435940ab9a9a477c05581dd0af235348ec8d5f08264c3c02f812f1aa616f46b385811fb23542097c0830476442a06bc0eb00f102ae8a58d4e800b001497b8c80800b00148f18d611e36357406383bf07763bdc6b14005a3c635840028f1b245d00169818d4d01ae32040558d590366352400291e31ac24c3c78d8d5d0d3a35440cb80b3028a358c1e891d52246353c1028d548157478c6b0930f2606035c64080051a9a1a746a8805d032e09d43928d49036a41d46b24005a3c635849878f1b1aba1a746a880c7010a02040558d5f1a960db40d681af036235246ac8d65000a11bc1d083d11ac5035e6a680d70102352c0d68f2681af1a746a880d71ace0b0c06b8d6723c6358498793030d3a35440cb86a9044204ba987c0df1a994c0e2bc8f1b1aba4c0c64083d31e36357406383a6a60715e478d8d5d23c635840639303074623541b28f411abd4c0e34d8f1b079e357278dd1e31ac21a746a8805d032e3c6c6a481b3035a06d46ac8d4b1aca353413a808101be4bdc64083b520e94bde98192f6a6130eb43c65303a3c6358478d8d49035a352c04081970d3a354402e8d4d01be06cc6ac8275036a35941d59074a3c7478c64083e525ef02cc03c51e381ae17e46b34ef7878a356a1e5c3cb0eb91b0e06e8d4c8d3b1b0c062869d1aad1b0e3618ef71a9145968b28d588d871b0c6b380d719011b0e36180b3002e41fc6a68c811e4f050c6a44f1b9dee135626a8c809def3534392c0b3028a01e41f38d628daf03742ff8d548d8703148e240d781ae1a6e6b1814f1a99035e6a680c5028635246ab80d70d3a354206bc0c70d36050c6a480d7032e01640d98d5904f206b46a5808122aa1dac0da8d650cd6218c2bc85810dae357234dc4230d36))) (q (q (ReplayFast.packedGroup 6 0x5c4351421b80ee086c14585649acb05bc9d94a5f94be39c26b1c6a909c13586316862715a5357e9658bb4845b172c116439d81be0e724f7c4e913dd35761878f36924b13dc4924d4d8c1a35326adc413261135660749068831b0aac0c6472d88da1cb251ec6491479355e0738cf69aab13bc989485b8282216a51ec627147932ae1868caa9aa7221c9aa4d5189ee49f23f2c4f10fc9353e2e085c7086a47aa1b8c1ff0406075c6b442e589ae0b920ecc04f03b10b9e014813705c20b9c1b84d2f80b6069c8aa40d381a646ea693c1af1df51a8e06986a28bb706ac33585da84eb09d47b083b707660ebc693427584ea353c1de83b91a5d353e81b83bf1a4509d613a90389993332480a4d4d8c26186c2c64289851208626a5c4f1070212746ff4d498daa098a398c73116111d8628587609a0f0c546f14cdf8c6e431a3b8c771121d320615586d51955304e18e840497d718c418c917b1d6219c25d4c4ff061e35c472b4b8d89fe1532583c1bb276508b627a929e825713d411641278256049c88d45fd8d0617f41a94af98cb23752554c5510b96421c3fc4a7f89ee457213ac2752089244e28a928684f70c3413d41db83b615cc66a48f3822a244a473cdef1a152396065851d0be20db201bc03709bd238637580cb0a3e25da375c51d1fdd091e04a84f90dd6091a46dc5ed1831234e2928eb904c5225e25a8445096d221e2568499094a2caa431d31f263a2cbc24b8b629037020c8a64813856e0dc20a8c12d02a11f4602890a302391e4e8d187c88f173c34742814319dd1db62a8926e8e97114c1fc840109861d2c85247698dbe08923a3c31527891d160f98e048e67153c3018729a2d6170a392c62710351bce248890e8de3121c0fb46d98632454236bd0b5025d1b560ff919d04051b4e65f85c68d9f0f741c246c38286051464946098aa218d430446bd8b2a20fa2fac6410a3217d433e46b38c5244e2354c16302d206c426d469f811e08f4271469d85123ab234dcfd10d360dec500469b87023f42345c10f22bd1a1e27b92128b3717848e54597862e0c7457c458f884a0fd20a8c10f02a24cb415d458d86e20e922c5c31915411446283876c89ab173c2e58a8a88df173c54644278b8e107621888a688374b2c5e044198a2e057a1e8c1f107a20afa207c6410c7616da1f6c3ed081e333c10f8f0a881f088c10e8ccc87db3c0466582211dfd00ee2f2803a873718ac5c483998c562d8495f839b0c5618b456486250cfe0c9c5838399065a0c5433e851b0a3223944708291081e29fc08a83ec881f4afc1cd862b0c5a2b24312867f064e2c1c19683150cfa146c47288e105761bdc38d8341051e1f421f6c86d13310f468a1856a875307c4515439ba57e18ac31485e717190e663158a16871300a400c811686bb044c087898c86b737941ad84a509562d8a1adcde5172e379424f8b6885db2e342858ba885d719941a842e583624ca215ac6150c3a0bb2150d3930b8509ee155834e84eb3d841dd8d3084e323cc554426589ee045494b42138ba21592108c2c908de436a107c48b03ed0816896818a83ef113c1c084f508c5077e41d87a320b907760db8526837f186c30982ea833b046c14b412f861e0d4a054c04d1b6d00160548d49000a1352055c5931ec901be1da806e80ab087c0e5803300de07dc367869e800f43dc10a4005800e359c0028d5d07a63e5c00c9106800b001c6b380051aaa07748a48d61261e35340548d490336016c20981451ac60f9c9ee914b1ab6353c1d6805522661c9c0ef82111aa2087405540558106204c6a9821d0409001e0028d551a9a02a46a48055000e35748a48d61041e354485481be80ab0f4c83b91491ac24f747a040059a9a4ad400280551acd00168a48d611a9a001409782131aba47646af4055a2460b6c6ad91491ac235341e98d5d033a47646b280551abd084e218828124e1084620983ad2125083e1f3841311ce01e488381df1aaa02d400b872904da08543b585790bad06fe6ae81bf1aa21d1c2c08d4f11b61b5437882a1067a45d46ab41bf87ce06fc378872703bf104c03c88bf220e02d46ad8017075a0d6410a8579073506fe6a682a10f4e0cf46ac8d5705a646ba0d1c36520ad02a605481de82b710bc26b83f4815302a46a4801502b632046a681452132358a0adc0a90d15041e21485410a45040e05b83a0815302a40838d670206352c1468d59050e0ad2083c1031a9602a40838d5504fe356413d82b4820f041c6a88d5705b209d2083c0a9016a00540838221215232043c98d5c820f00a40838417084235841388d5c820f017436181a30152040c6a58081020e0414132802922aa1bcc88a815b1ab21e9c6a6415b81920a146a981d1024a056c6ae41a382060e646a5415b97d6056a054c107020a00a45f581a301520d6a0adc58d075102a60ad8d67037e008400d80050346032c06680a91ab2084c6a881031a9609942c08421041d056e0df8021003600140d180cb019a02a46ac82131aa201740818d4b0102041c082826500522fac1c483ed1abe0f4417282110c3e16ec19d8d530582420c36986d50e6644cc0ad835c85cb001405482e51ab10f465f58005020a041c0548d5907da357c2bc859b07a235721f6c5b905ca187a1e8c1bf0042006c00281a3019603340548d59042635440818d4b04ca) (ReplayFast.packedGroup 6 0x1694005801f0b6622ba00fc057003a004410185b3002200740338057101a07f443f80b1040244847e987e7000a030c00f84fb07ea002c17a80bf03ce0194408886924222274104868707fe38ba05fc03d00ae006c008801d03fa080c43f811700ae1694033848521be376c094848d20dd015e7e98d73007a015c033806500c60d2c07c80bf0fc618448cc40f980ce015c01e81191056182c31287e30faa420427d88170222207a02bc05701f20f842ce40f9817e00f408c882b00ce0c3c1f692f105fa0d4c2818315064e47b441840bf823220ac08c87e70faa205c27b8ec280af16742d880bf0232167445a87cd00ce201c02b8011003a209410188291c22063431492670aa2174411587a30f521e8437b870b0f0a16142c3830b05720c1434880f903ea0d7c1054807900e380c2d88824817f167405f8119116a18b432687a3090a302c40b822d1049302e2d8859c97ab172c9a948b5823220aa42ac1e72079167608c939487db0c3c1ab429f8a060a7a08cc119116a046490684a5096e018c030801b002204749d5439f843a2f52100c011003a32cc0fe4119807a019c032806102320aac1008cb31fa642242ce83ec8403019c2d8830d0162004427f9121190104662d88c0b088a13fc1cf8011003e0e3400e8201003604643f388551c3e388c20180049817302c64f80110036045c00e81fd00ce16c442a87e717f2420470e4c9f8022006c6058117003a07f42d888550fce327a605c0670162006c008811d225a2f1a2cec06500c601842ce8cd5181608845e64cd5828604f45e54cb380ce0c34008801d1922199a64fc06500c2386464d82211c35242e7148c9f043e386a47dc4af21bd1f8e03380b100222f1c731912c8eb304b43ac4067901a45d403340c189f6199a033c0670fc63ee403088fb19da3be40608d0891f723ec7dc8221018246ea47dc7e312150ac60a68147043e3762033c01d00ce004410182b110191f8e033880d00c6018400e88fb0fc639c465948fb81823ee4032806300c20fb447b814f028a074c10e8cb68fc73354158c5b30601030603385ff017f16c49ae4067807a002c03380bf0162006c00880c10562025c2ff8e630fc615340dd81652242046465987ce8563018415891c70182398c72742b181823ee4406801b056223ec09f8e6f237638ec8d6887f060139be0608fb900ca006c77c82211e9e310c71991f526d246b247dc06500c623ec74d42b19f720ac411091c28563051c0a780631cdd03067dc8067018202c4031806105624d3c14a8ccf91ee333c73781471e3d46ee7dc80652376051c7b4821f1f3546ee03280631cfa3a0e10f8e82a37312f41fa5185a11a0b228b2c5ad102120a641485ab27293ee67dc9165105532ce03180611bae32cc0a08c98a2cb16d49ca4e4f80ce018c030801b0022393a829c317274a41527dcd1851019393e9088117021e393c9d54ef980ca0184111821d19f5352e188825a9133172c6a5469589161a5427b9052912b172c77c4893896e4032444c8991edd219e31e865a901b3f4c6b944819a063ee468440679112019c2d5889480cf1204033806510ce224c406889b9ede3d2444cc5811ef1203644485b1237e2032449c011003a459444448679132018c240806511360c5417488670ba218a444485b1101a224c10492670aa24c1a44dc5d10bc2226419a889a913322242da8898a35f17b4918505389164292709c22319f5120624083009b3717042e3828703c5362e4478f4d24111ec632e920e85971ec41654d7f862e431c82992669aef35dc6bf49b5936a05cc0b88e12936b00140b78d9a933726944cd850f136935de6c5817502de35da22ec4fb08b9468e0578074a307198c1ab51718476368a1b2c67d0675040e1b283c90205447e022911f00ea02d47e581d522f1361603f80851b0945ae269842f276145962d882029ac318ac6b0515f8c3e116622d84590059447e022907f016a3f2c0ea911ea2af04f40a08f3aa29b19fc29451398916127450c5133882e10fa87fc04b040543de27892b2a153112430050999d5e1a0a849c5cb23e11dc625587709c87172c721423183a209bc11850878ac208d42e14f13828e3c4a83bc08b23ed1eee04087ba8fb30ed43ec456b8aa207c42b55075a53a2eea834d1950c954176250849d14cd415e300867d01d60f949cb503989f213d44be4ff989f2260a7ebc4f524ed17262af83f30b913f4621b86009bdb4e246f64fc78316065427e93c89f2f020c13391329ec313d41c0926924dd3d062e585cf15290f060f892d31989083624490a7041a0f0279fc3111342265479bc4f525113c9e18c93c49367172c0f891f08ff315443fc497992f2070c4d943458dee0d124d8c3171ff226c278dc1b102cd3c2e0de810f05764cb425492c69e03172c552434386320d0a1a2c76f0e36070c1a290d89dff3dd47f2821d1f4d3bde06e881a868b0d1429c4eeb862e485c09e8fe29d7310c41fa4eb1a2ae0aea74ec2210d3539c66eb814b1181398687f833686870d0c8b8915a9caf044c08789969c9f06ec6eb8c989c1708ac6a1497b8736382a4b7c96f12f60c744b04dff85761bf435c815500da28a26f7d0d7196137760878ddc8f7f0c5c3df4de5821e359a4b7c319062e25ba6b8c1c1276535a682f8f889acf06ec7f646a39c7a3c8409e8e9c8517)) (q (ReplayFast.packedGroup 6 0x2c6a748078016349a3f8c00b17511f9e00588e08da7002c36946d780161b5a01dc00b00751f8e00591288153002c05447cd8016400a3e1c00b1e791e4e00589768f13002c9754781801641823bec00b226d17a600585e88ef3002c6db476f8016397a3b1c00b27111d1e005886c8de3002c9a0469380163bea2dcc00b11e916b60058d388ab3002c3e1454f80164722109c00b2169032e00580ca805b002c01641fd87ee42b205fc4f5260900f641791cc803700f400d8b310b9627e42d483c11665006e01e821303fa153c00d8385001613ec332863b0dd618842f08df51bce4a1c19584cb099a42d47cc85c10c02415c1ab88bb11a619640ed88630702156200dc0bf03fa00f410985ad0f12153c31d86210cce379c00d834720f6121434985510b7225fc08a8f608d27261450181f107021a1a2dcc44f0aa218d48d945ad8bc2244a2a7c0bf130613dc3bc4213842602fc598803d03fa2bb44be863b0222379c59783150b71084e10980bf03fa00f431d81111bce16a418a85ad0a9e2bbc4bf85b98b9638022a7c5cb0f121e02109cb3d007a16e42d48b550c6a07f405f8213169a178494384cd0b82153c34945b98b722cf2349c44f1fe61e4a2dcc1fd007a02fc1098b4d090e113c579898309ee083c2818fc90ede1d347f984648427260c27b8af30c76145427d801f0d022cf42428315089e06ec43a40bf83fa00f405f8b3109fa0e3c53085a90b722cca05fc1fd08be07f401e811109fa02fc34984ef071e16a42e586f10eee1df43a7821322e61a6c8f246f18b9613bc3c08a628d2716a42d6cb3b089e16b205fcaf30c7618843338de706220c54032ca01052229a201ec1fd007a2cc42e580650d2640e405f84fb0e8e110c3b1469380ca172c14f869280cb2cd42e580648d272a1c05fcb2f166a47fc595406582222cac54391ff165d00f637884f5017e0e140fe85e11bea01943b1920709621f3401e85cb081e1a4c0948a6d130e02546e6440f80064b3c052403d801637d42f0830d1c224c6c22580e7007a4d046559187081e16dc46d855d0fab1b8c2d047cd9bea01945ab8b4d167a18ac3e68a690b9e061a3e6cdf50bc20c341558e112636112c073803d04be192c18a822b246d1d8e0058df50a2a13ec39a91e90e8d1bc60fe80bf08bf002c18784fd0bc237d4333860b0c1a1bac6f3867d0b82418426b82af19864ddc4778d330c010a7e18784fd053e199a032c00b019202dc063806484272d3c3788b3e841f178439a867d0c2a184c32184dd1c960d8205fc21309ea117c2e5821309ea117c3bb90b70e9e39cc05f820f130d117e5ab8b3d1fe63b5214fc00b22c61454307860b0832397a109c1fd09fa0e140888a87240e12c4109838118da199c188829f0b9a1ddc81887630efa07cc22f429f94da299c42c8a62842717845ab8b4d167a18ac10985cf14d20c44333890f0c1631b43d5867d08020a7a088c5e10a2a02c408887350c2a190c1b08e4b109900360dd810f00191e2627b84ef13011de69448b3c8e8f145425b85448d271ddc6e8877d0c0649ba302c4f507022264301860525522322346c22d21cd18260f88551252648aa2dcc59d13f116b65a789ff1676331437f86088b3b33142c3d14322e5130e2ae8e4c88e7002c8688d3924750f8614281e5040222ea0fec1fd07c22cb459884eb0b9617849438061045618ec6f383151ba50f860fe83e10c7617841fe8de7250e0c54030822b08e60e042e591e50ade07c450144739f9a1de21f0c3fd09ea2d545a285e1250e018411583e10c6a2cf21f0c5e1250e140c31d8de7062a11441f083050a9e1c442e08765267101867cc806106c10ff60058843045e06dc2f386410aba336c6a18d8120e608041fa8efb246239346f88019055a1a3433191b50c010f863c491110e1a0fac182835f84563e620fec35f03f90ac62ae8cdb1b0241cc15883f486bf17842cd85b70c8215744218cdb045e202c8398329056300ac95141fd83fa2d145968b490b9613d43bb874f041e2ce20fec2b10b9613ac0fe8b350cbe1c4c7968b33045e1d1c6a141fd8bc20ac41c2838103fa19042ae8cdb045e41cc10092d11be107f615883810b9613ac3bb8d410efa47940fe42b196622bcc5ab845109d617841af82b116aa210c66d822f0a060fac18a84c310ba1a4a158c4eb0c520ac4109435fa4522d5a158c5e108a213ac87787a30e161d343af8de107fa130c281867d0c26190c1b091ef1569084e3c387a32452192a105c00b06a20cac9758356840318549d8916b1fdd07f65ad848b167d07de186835683eb029c3eb92fe82532cd41c08b568233002c22c87f10059044627d85150c32184c26d85b9016104068698fc9062a140c39a40f98aae0d82061c00b197d02fe4bf925d165502c628a867c80cf49bc91981f680cb0fc4472406385ca1702030c55f1015015e1158212807b002c995401f8a2a151a00dc55d0c7a18846cc867b183245ac3718df080234bb409a400b807a019c008801b00ae002c08b801d861e0402005c80d0016019c02b82f5003a01946ed801e803b007c02b880d1bb600742da800b00ce015c17a8d7a803b376c005806700ae0bd400e806300c216942d6916510d222ac158812d03e232d2032c05708e6228200fc01f00c601849d5401f901a196402b401d807a007400880570406) (q (ReplayFast.packedGroup 6 0x157c78b458b96220c742c542ed85da357a8ecc5cb23b10f862e583e0a3bf0df41bd8b7ea3b3173c53b514fa29e0c649c251c98c263c5a6f9c5cf1be547160de81bb163d470e18d8e6aa3030ec47925143874622e446a80c91a653c5e9cd85c09ca346045d84e0f87e6358a176c2ed176614145d14d5f85da2efa20dd2cb0836357c2828ba49c1b0dec5ba4df78aea16da6cec02b27a933e667c9142926b24d46414d779236320c1d88939000a35dc0b88df698cb235445c8ece986f30dc6328e509aef38341d88e0e9937326c10e8c9c9aeb3f1c1a94cc19d7e3c5c66046c39aea1b0c6ce44c38bbe130a3f6ca0512861fb450345fd8f0217f249acd77043e24d28ddce17237546d63718f651d9d444614186bd0ac913162628b489d9b46d46774d3f895a3b32649cd291926100c69f447b88f64442679ccf5075e33ca7dacf330ef201c267cd1c319f20ef47da51c3877e0ee46794fb79f763edc1d68fc0a38300641d251bf9a8615942db51bba02e47f468a51b59f420ed47d251a78dc6164c7674f698b86171404680c29c27384c8d38ced04423da2709cf9b1c263d3a8cccced1f160ed47c35175a3c2087c1dd8f82a287450c67d51659ede0ed47b951439f6e0eec7e04fdfa28633ea680cfe11fbe0ec4680515f8f7a08848a1cfb707623eea89dd205142944e624283bd076e1ef41118f7e9d9b125c50f4d6f973a2ebc2878bc4999333246b78ecd1a25385e70b8d130766343a70bc3b71c2d44de23c901aa2670f547b29286a2234444806415380da054a894c9db025a28226b7cd6f075a343288ec0c92275444668a83b1202d1b7e36f8228a1ff0dec10650f9a45a3362877c4fd2349439e8eb854aa1a713c427584f9134913a64a484e912892c36314862b161935969f38d65057532be657920288d3181c2344e9789161a32130c08b010e098273bce970b7239dc06546738ce629f285ec88505b6098a85ac4d703624472858c5b1155d42463d190818dee331283bd131107e180283ad131043220fc9b7506f83ce411a762c2211d8941861bf846692d3006c59b4205827239a48b080b3040925864b489608c0b1274302505d861a4dda6c2c0e1226535fe3148d7e86e707541b942e3885e0b8a5acc01b16b11d2e0408d84824f016c09342118c620842213c4270b851446275874a89cf139c28850398c5a39d234fc28f0d3d14d606e926c86e7005c29a42e386e60b8a000c277000121768b0885c92d3070c4b45031a73241742538a749bc30dec8d88de11715407627892c281a701fc069500b890a15341ad48ef89fe2f1c07e88eea00732c45c54ff389ea13c45064caf9fe632bc55f4ff3893a124455d499389ea264a7e9c4ed21993f36214842b06c93f26315862d15993b16134829c9a73494469c4d838c5a18a45704caf89162b2a553c277058529365268aa6926b24d46578d831d893ee627a84eb16dd3be627a8ef8906319ec4184e4f86a2434419586f0972b18a472742ed85da141c5ca4f3d89e24d0a796c4a517013bee2528b849df313e44c8499389f2264a779c4f517013b5696b8a589d8713c427a8abe9d4f0bf41a74e7189f213d44cb4e6f89ea49d22edc4230bb539ae27a84f912c9374627a8dd09cbf07048be4e4f8c5618b45674d7b9af6096a726c6270cdd358e27d8d629c970cec1a94e2f83d64a2a47bc62d11ed38a606292dc9c370c448d24e018aca01c42f883f49bdb012c9ba4ddb865a17ac4514dd989fe42c26e9c45909b5374627c8944998744e46614347868e199a6e6c449088642426e0c1151b0136fe2e78a5085433f641504a9d91fa2a726dbc21527261f826ccc1c11de536062e789549af744d412f48998c860cbc44c409f8b96027a6b9c0152259353e5cd8bb70f922df215ac2b5000d34e683a8ba69a6707942e247ef8fde23ba693cd6301fa1382684c0b3261532061868c8099ab0cbc19684418882111c0654ccb89b6198430f4cc3941212445064cbf865a032a659c5270362138264fcea50286344a60cc25b21fe097a605c015013a3f1a5d4c62709ce141c8564b99895a2d0a255c49909562e6259dc1b701952ce63fd84372395091e2e78246803f13ec00f4b2d89ee13a44d34b2b857238e48bd45138a260fc426d4a9d81f61f3a543c325019520be2278115105e1192533d23d255a4d22530c4eb168927162748451217a0aea4c0c4f5264925de18a87de9227223c753490f87e6170247bc4a50a79101609684048fe33a2c3f892f0905320a44be459791ee165c54e48f7862e0c6455c47d58faa306247ac2f5064e472c472c5fb06a9238631d85e11bce4a1c0db85e11bea379c030828508e5234e24983449193145439a48b583da419a1f0c5cf14d10d161a282ba83a7379c33e83e100c105460de849302a1051e0e988b51e12051c73548b583a6332a455c8ab115f22bc1fd83f71b7522be80484031b7d22ae6e0901d07fe402a450c32721f21e0244ed3c902d6226628d868088eb04bc23a835690eb05ac47747478a32146c194874690db07cc4e2486991ee3c7a3acc6390eb12176734818e90b306bc0c748318a360d4c415c2af042617a49a24829930e122c4bf454fa5e22e3428d854e904b18ac8b4481f81ca02922b5d1430ad5002e0059076902f002c8af4459801611620ecc00b03b120460058dec901b) (ReplayFast.packedGroup 6 0x1924061830f1e66155c78b926f257e04449e140c38c464da2048c30f1e66188c95f85b11b9617849518e110be5015634a83c312ca39ac2d192f50ab6015479985b112422ab452185cf22da2b1c04880c3157d0f0e2d888870b461a5497a864b0f461bdc02a8f3312421cfc20484f907863742204c3770aae1ce437b916d0ce6178407c85c107d6102421c879112c11cfe2d1869525ea192c3d186f700aa3ccc49082bb0fae38bc72946958d2a122c250873f21611a5639f8e6b0b46156c10b80550c9223cc1558cab0dce49ec34a893e91e71cfc73585a311e616c440a811506f6258a479c8f30f46192c314826512d923ce37b874d11e624fc96b89528bfb110c2fe473f8e7e19749824921861a0aac655818d046633dc6ab80b31fd2392a39fc73f24f23cc4414c6490fdb16c4903473f89ea1cfa061c0f901860aac9ea473f8b46156c10b80550e7e16c490287ed0c5a192c3d186f724ba1d3431188291c5e255418682ab195622147098ca71fd120a64a391b112851fb6316864b0f461bdc92e874d13120dec038473f8c92128439f85b110511cfe31692608db708240f580951b3d1a7607482628d2b0bf45a945dd8e7e4b5a210cf751a2a088c7f240c38aae200c86e85e11fd242a49518781119101c648f899680ab01540388f3301860ccc11c83770ac6192417c9111110e0f1c1eb83df0d2a385a02ac649018601540388f3306660ddc6b0864b0f461d3494f8e6f229e42942c5421ba1464bec1c384591c1d072e2c58597072a2932038c5b100e10496332826280e30494324895b00e104960618649024a015611c8f330ac60eac1ed83d707be0be48888054824b155c09291a70d3a46ba092cf3325f6086c2ab912b214601c433486490bc2044484a82f90962011c7ba8fa7202e409495481cb0842049413b85810db6177202acf751f4e407c02a8d1480e3030c79980710466178e2f085e306ce3b3a2f1c5e123c63b3a061c5a301850f0e96b8956818716c432486230186178c4ad92e907863ed4818892103d6411a1e1c6491ba219343d186f7078645b43f684a11429256e088920687871f5c2508dc1057505d62f092b28187192417c85b11e660ddc950817525d2192c3d6871f0bc6030c1e18fff24f24be49028e5e8787374497c913a8187178c3248f3305f2156c2d892a102ea4ba432587a30e9a428c1bb91eb1ed60f0c061804709624aa21e1cf3306ee192417c85b1254205d4974864b0f461d347b591eb0f5a1c7c3d0905f0f521cbc88885f90bf62d4c0348a67104236044ad83c294cf397c6df8a670b9e290a7b5c65d1ed547ae2f18fff8c463ed618980c09ed71f5c85288f3128d1f5e2e789c68bc7155c2ad8f332566178c4538f1682eb1f5c88885e1256604447b5817492833cac95489409ed70f6c25845f39e66155c97d90a324a217cc8f582371f69385e6858f9d1ffe3dac70b8054a57f16c401c48099012159272fcb0514fa265c72f8b7aa56b155c9ee92fb054249bc25b8e129ea73d4c4f452b39d9e4a8c30093d3114d4ab67ec8b52a55334547ba821f04463e9c7f285fb21814a8e2fc85211d9d4a7e25b8d5327b54a762e78a48a4fb189c93bd16924db172c936527589f61372937d3d5279949b62e789ce94a7294c7b552698052009c78b85c30b1e1e4411b52518aca3b3c11b80c9114d492e2fc8274a48b021c7098da70f8132fe1978cbea3df029c052801523dd47262f091c91f31420e8e89082a483180422285b6a107473c12f46d18abe17848f18f988463420c3688230a47b27e44a189fb14fe2812682c42b08521a0a4e9c94f012a274a67ac2c519ea0874682523b8bc219042d587d58aba1f5291ac5e10c0211042db495592ae25648d88954a12b178406146798cf219ec23945f7865217da46dc62d212917b632085ed246a236a91bc4f909d626aa91ad1c9211148c6228934aa45f3d343ef522da4822dfa44ac381112948ae3ef85e124530ca4195921788823842274c4e909da13dc5055213890e2b120f0c217050607841b05211998628c450f84871425370e2f085570aca3b3c4b083f11b85256e6c085cf0876256a6e1c0b50f2216c422549619e86156c11b487b818a08da0bacdc31f4e391c795894102ea2584104887aa41f0cac0b151f78bda3a844219317046647da362c6c50d3148364dc84f3177147f6146890e8253477c0944ead818e059a700ce9f178924e62f08ead1bcd1f265ce8b7f0f922ee2038ce0106ce01c2491c939124600128fbc51b066147d625d9207275547be0598162a3d7006400b85f30be208dc1fa85c68b8b170c2e2855f07e947a64478680a3cb147c0af51c387de17c42e04ead9d5a19f2037c03300dd21161b588448ceb19d440585c0955313e45544f698076170a54dc5cb2385243e9258a9b09b9030e7b4808b0186243c01651c9899a19f2819c5e12066074c300861327aa0d82819c1d30b1e4722801d0332005478e40583f50d06031c75751e18c5618a45cd469d8bda1904421869d0cfd074e2f081d29fc70c5c7f151c58b96197a4bcd1c512f1470e2e78a969f131f2c7c45143870248d493744198832032a34ac96f229e162c34a8a6e9cdf39c48e18e6ea257235489585c090d31b0c8cd824310d12c4646a914300562c428c0c497202d1aa66c486a89abf33448c08f229623)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48ea368c6d106c1180e8b486030f29205627c85cb24d51f6606282851ed11de62e78a8e894b0df45994327894a0c9c40a91d88d53126481c403d822600f2178c2f10d51144e11085128abf157c8e142e38c320b8a158c5df0561082e186820a8ec313fc0c745db84f2176a161c0df05851b5e1888c0a8bfb13dc417454f9d16153a08cc5e30231144e20987d8881f18c43b043ef82da0d721b6c37d10910c9e72985cd10a107961d88c6c826718549be40d18a2603440998189a3960c9c2fd812e8267086c28980d10c9204cc15591411aba1de419583290bd21f3491486410b6d04ce28985e1081e086c28980d10c9237d422f8b6d0bfa0c54195832907fa0a2491a85b7069617fc10983ab172a079433e836d0c16042c099834903121b5c93b81f107dd1b5e7bc8f031b4639fc7a48f731eee037c03f805b154d0fbe5ca8f570c961e8c3d0874d0e021b5a0f2c061085e07921b6c32b1bea084c22f830f06da19f41f7860b0c2640cc1b09269002e3eb47e346d79eae400c6a78cdf158117f622f87790cfe1cd430986751b3a0182207c51301a23a2c20783271672226436b440f8436144c0688649081e3a2c18788310bf9103e745840f06560c3c2fe851905fa1bc22fece8b061e200422485fc881f08bc20745f5894249ea068c0d10a2617d436dc3270fbd17d6324836901a3144c2cd80d10db6086c404926d21ee380c97e89c081a3009428985f511e61b6c3248513043620ac18a882103e60342410c9c113923634410482b804a20aa479c6490436144c36d81f101a120ae32485130436103c2fd82fd06a9103e34185190a36084c92040d1804a1784415840f06560ca443a8219246a0d2c1098f491e06368c7bc85190886017413b85b701a201fc7bb8f7307560b0a415c8750e6a146c41585b7110f11147f4477d8b9e1eda2fac5f70bea08bc42185e7065616b43be46db8a26166c2f0840f10ea086c77c86db129a286c8ae8a0e90eb48ec3748d428db7086c77c887503c21b6a43ac96b1582457456646db84363be436d895d132226742458e2e8db721d48ae8a770db62df243aca810db62e6a289c9550a2621d440488f290eb221c324887526ca183418682ab031a1f7c1f6880304660c9473b487592aa144c10d8e710b9621d40f89065142a45745104875a3e21acc43a83810b562e12289c9550436250a20cce8b09fe144c20c495b89ea389a4abcbe718a6088c6184955910e0634115915b0f461c2c4bb830492a721448bb43ed85fa0fb2477cd79250a2ea2443c21b110e23bc54d8e031b8a2752477c8870436202447748878436221c4a1cb8109ea25065c08f2d253524fe4dd8b811e5a49ea493ccdb0dc6130a443c21b124e456c3d186f704364b5c443493d8c9216da493ca7709ea456c3d1874d239a2a02490d029057123ce50a8605146523be936915b0f46221c9a889c709ea1e1a443ca0f09ea49f243ac38106fa25a2414cce307623dba410d113127920262e58dc48fdb36545244779861e3a9a39cd0e91e791cbe1be8e0c8be721440f98e528bc7022404684de894b12948ec446b83e207cc4e84427861e372a20eccf71aae439a10dc5a300a901c63bc8dd280ab16c402a821b00e23ccc2ab86430c46376c07c85e10b8219f485f916b1c36078a10dc5f300e105ce1ca8dce818712645cc40918aae171c20e856480e3015403880c30c923ccc6ed85e3022220a2038c64900e21fb40488a3d018601c432687ad0e3e1e8482f87a90e5e1e8c38586f71e6616c41bb821b02e6109c5c28b3716122dea213c6d91aca263a0b9c7ad0e3e1e8c38586f702e62daa10dcafd15f62c045848aec812328f4038864d0f461d34385927901863ccc1bb90a5084e02449c58319045620220b9cd651315024641089a280e3030c3248f330b6246d418084b71aa64f7480b92a91a2a01c491e8091076a4a8c80f4091947a192c3d1874d0e721c2c2d88f3321460ddc048855b0aae0a848da90dd0186086c023804d10ea08ac125846b09ea05ca235ca3d0c961e8c37b888711de48e415c8b85142a11ac59b48efa4722daa443cb0515f627a45808aed232e11ae1ca8cf482e7118c23590a5089a109c0b98d6290eb15942fd825c82e70fac115824b0b7a4e2c1858601134605cc21c840a884f49ec4b940718186188c3248f330aae16c441483770cce030427292a3084e1e4411585e30ca21e8c3a6891f10ea221c91c8070910f043c64248758c92249c3138e7512e102460618649012220a679985b127ba0c0490384bb12811fbe8b585c0812316c404842018402170239fc0c921f502460618f3325f60c4c0484695858a33d467345f38c9200e20bacd7302e9149e27f830f0fdd0dae2938af11fa105d627f88ef10e9030e0ba80c3105105d62d8805506d6168c79993dd0c92030c25d92fb0aae0a8432481751e660ddc9378e130be5030e06186490b62354a061c05501860dae2ab8f330c4632ac0268dd50fbe49fc16682d706d519ce19383508187188c6ec8f3306ee192406185f39ba2194490187a30e9a3daa061cf330b62168c95a40918c46155c060926f27863c5a02acf330be6192402a80c30aae02422f9c05509fa386c0614091884e08cc79980910bc64afa204c31121dd0f0e27e93b88187156c06180550c9205d67998091257e370c0ba40c380aa) (ReplayFast.packedGroup 6 0x16c401c85a3011a12e415c86ff0f5a0a740f382b90dee1c6c37a905f07262d7c5028af716b6261c123916f063235c431781fb03f2055c3388b5108b2140c93a44b983ce02b42d885a30862079c2d885af015a00e44c384f90fbe1df45364431a32e1acc5ae429d8c9a456c14e439395ee2d245af898702b245ba14ec62916b9000604680010ae60a7488082b787ea032405b8430853b16bc17e8239000215d405684b90b5e16c401c85a311aa09ec15b91d5226a148414e859712de275c1c98d0112da08846688171198d14862fd82490ac90ade2d780ad0b46188c05b83f5056e191c44f429d9ff63e747fe8d0b1fba00d413483b104420a72218c0c7122d000605685af0b6200e42d188d504363ccc4538521016e10c412b8cf70a7e32ac17c8a6f0eb640147ce8ffd1a1636e452980d5076a000229fcf33015a16bc2d88039114e02dc12b8091018e203400b802702760bf408b8296897316bc2d88039097200a40b444b99d5a0fd2241d31909b902b607c84830aae178405685b11bce18ec39a86430c463d6c7f484b905f214fc4c787df1e8514fe29f85152112440440544b99fd2379c31d86430e6a12e42a0851b110512e698d84b88907155c2f080ad0b62379c31d80f9045e190c39a842f10e602342bb821b114e147c28a848304260be425cc4b9110704e4138475b9ee6344c7d290152042087c9d4448386ee379c31d822f0c8601dc39a85030c4a3fa421c898f09062ce417c448396a628ec50289e3143e274c1ca904d11061d6c2414b398fbe2c2697d823693a7281450f848f14611aae70989d30d8502b62d880ad0aee43f416d8600815b02b43558600808706540c880fd00852b9e952913f03d62962553c3df27b9239e94c8a76915f275c473480d901a494242dcd111a2e1304663477990b634e45cf47338bbe16da2b5c5cb0ef10dbe7938732850715ac6624167861a0be479f83110cca0a0c371875d074e440c1b783a5016e031c56c801902ce056489088af1dd90a0e5688ae7156e0e544f1830d05f20c442db8aa716123dbc59c8fa10506355c83b4b39843e087468782db1fc12c265688ae7072a0c3417c900706f62b12553c25304b23f6c2ba8fe11b7a3e8480382210806343c0569014951f15742e18a67849207fa4b8c0b501660cc2460c5af0035216e69c8e5088e304dc09c8015016641fa162c971058a216c10e8cf508e232da42dcce708e232d2162c2c50446088473d46cba756375c460885b0d9523066eb88c1193127964f28e991ada100c74a49e5828a27924b8c97108e239f47418cb893cb3c746c884031e31275e4eb89e4949344e44b883af1a0527568459396938f0f543ae854a85070a0c898825c936b27740968a188d3b474434e8078932f01e4075854c931f02d4772497784ea19542c6497384fe43124b8ccf51ec520fe144883f2189254e6418953076a246a498c3a7074a02dc498496d9b7a323c1d88dba92d3390465083b11c7d25861ea8f650cf9257e1d29016905320a47b6461d8c2a1872137ce451c7e0eb4720405d80ba09ba4aece9122fe097a4aac31504f505ce5028a3b143e274c69f8172848f261c5368295048d09be0e8826f1035248e491891b075a254e4da8ed1136a361c6fe494392461f3c1d7891a928337748828e568617141c185493f8a0e4354658486f89ea2cd21b9c86f06e608521b7c3d510e60e941b784da89a7134c29149179e863da2406c5bb0b7a363a216c42d1019245624d920a91e70854986800682fb42e40be48eb94f604544af48db8b9a4a02339c30d0ce50ad631f8621056a0ba230ec6190c3a396a44ac4a3123d212627a88948e630df439887f8905f1734417472389121c8a417c1f324b11c8e22786350e4520ae27884f514e912961c084a48f5f190c0e94747846a046239cc03b242d17be39c8ff28a9f3a842e385ef2761149e5ff8bcb17f61ebc5fe42a388921f646e6416189ea2bf208cc4fd02c204620ecc17503b107960f28c70803f007c151854e82eb00ac912401f9d164bc4097801f0e8d05ae293817502d5209691485b687db192435482ab07da180a354c56308af07fc068432785fa09ea185c50b1331080631692d90201071e0f388348203180c10d8ef90436180c0808915104a26720e2c6190401040610d8603038a071c068865d06160c9c22b86a90c5629fc32687ab0f5a1dcc38f893f1eae04045ba46a98c06086c5c98d5116c9115e4d7899d1376190c2f08de70cfa0c54281882a864f456c3d0905f106226bc36c899c861725d45858b1d0c5614220e3c327038b1aa42e7830b0436180c7e4864d0f421eac3d687010ee61c7c0e2883108ae2b3456d8ae5092204020e2cfc9135e23ac4b59047249a24bc18b8917038a0734872821d038d0c2e354821b01a2180c7e4882f0cba19343d1870b0ebe20c4185821b0c06115e7e4864d0f461c2c37b831708ae3bbc1afc16f05750c2e5668ae502222b5c2298159098e0c2c1f5835e90631eb438f87a30e161bdc6b2482f8436180c4b58eb1062e236c09e8eee8d53034410d860312ea2c2c3548f00864f086c3018ef9064e254c2398940864f086c3018ef9064d20ae32e862b0922439487090ac88e7190c44c85e11bea11ca301c5cb1b8a37442e58dc50c060e048668821821e2512239cddb08e619f23cacd430506)) (q (ReplayFast.packedGroup 6 0x2cbc1e285a916ee28341be828287ff4f8c34e43e38b5e0f121eec5b5078b28341e28b7510122de21e2c3c5157e2abc5bc43c596f20f7457e83c50ba24dc42f08b7a878b2de41ee8afd078a2dec1f18b750b962de41ee8afd078a2dec1f18b751b8a28321f1c5650456086c0f382b90dea228c89e8e06878b0f145ba93e90ac90f161a1831923da067c19a915b0f5a1c7c1a088c7078a108c465826d01ba424488543dd96f20f1453a86db16f60f268ad87a30dee1aca1e2c239078a283496b86fb0efe16a42d792af16ed0f165bc8e0316ea168c5bb86290c9a1e8c37b92d714190e767898ccc86cf39a4447848285870f1c88141d989fe04020d9c51501620a3434041999c3a38dc1118ca082e31e9c29a86ec82b732cc1ec41558dce398c020410389ae3624014880a819b16dc2ff80cc806300c478640f5a12e0762078c0fb270d01be35b8154806300c40378cef01e23a1409e80731c5503c60378cef01e238ac0a58fa7117e3e7c07a83e31f4a100c8e88da881eb00c403c40f180de33bc018878e80df01a403781491c561e2c078811b0366031c07d93871f3e04dc64a815f24921a9c6d483ff07ea3e8a078c06915dd00c6786803116b633ba018cb3d1f4a038c6d4803108063e7a018c03102063e82018c0e31b523c341618fa700622cf47d283c51f3e0fec7d1836711ae056c25e8ed902e206641ce815d01e203d48cf8e84873b1afc3a4839c878b038c1e48da885870b0c6d483c51f3e0f2659e84031f490f1659d82c31b522cf47d2804707ba2d02161c03101c601ba066c57516a501be7868b3f19dd00c60188b3d1f4a3ea42998f0c80633ea40188fa100de36a4786807f00be2cf47d28b430586033459e8fa516b633bc0748f9504ce3e3c2de83c8819b3eac0668f9501d22cea066c07f00be2cf47d28415168603341368d850e861dd43dd81a9105501be0188fa11f520f147d18b3d1f4a3ea41fb8f9f1f46021478680e51f2a017c59e8fa5168601bc4e98f8e80df013407280e3167a3e94350806f04a23efa037ccef16a601bc7a446a18d421d2459c43c5967a3e9420a8b43019a0f1421f4b3996862cf47d28415019a10fa1e2c0e300be2cf47d28415019a1d0c59c80e516c500c61e280311f462db467780e916c72d8c7ca4b6d9e1a2d6e5ad81491c552d8e13682671f5616f47c74b5b80d202cc5ad4031967a3e940188f9501ca0fec6d44b5b8f721e2a018cb3d1f4a09b47d581a300610f1659e8fa51f5210541e28da901c603947ca8b5b19de016459e8fa5082a03343a18b398f762ce43c54b5b96862cf48e98fa4878b0f147864b3991fa3b621e4c3fb1f450f1659e8fa5016e100c1fd8f9f1f460f143718fa707922ce25a1cb3d1f4a02dc1d58b431f4e0ee41d98f9f1f663e825a1cb43016e2d6c1e28f9e96b72cf47d283bb19de038c2018da896870eac59e8fa51d9a3e8407183ad1b523e7c0238b4187f61ff47d14b3f8f1605248d08e2a967b03ac59dc0b319de3c34577c78b02922bba59cc14f19dd2bbe3dc8e2a90573b6447e8e848bdf07cc8a341618bde20ac7f981eb10562bbc0b08ff3052a2ce4761863f16560a446fd8f5c967320ac57781611fe60a5469d47378f461cdc10d4aef95de20ac93c84e52772380c79e4aef89ca49e41878d3d1ea91ace35982b8955f41bc10d482b905617be55785ef0f452abe7aa864d0c5613d42788b628bdf1bdc7aa82b903ce086c2f74709851e1c241824a638cb23fd20b0c4f102c11d1e188826304b602743a3482b905649e4272838e94a709945b44a3b8d26002c8a649fb8cbe1c4c3db81e720e20c14147822b1a95209e0638519213105f6279810f222606f40be4469857a209c37e856d0ea611a24e9c267058525fe3118dd892fb2e0c79b8ba092df409c89b8eaa906f4ee42db47b182261ec441b49178226043c4be48d58aea0e12162c2c51c2522ce2148b3a91070eac4989103074a1d7401481371981203600b908e8eb71d6c4068cd707663362406c3b5076e3d123adcf3919a60efc79d41739c2605ca3a0d2cd0e7728dc0f58a948db3079c10d4647a7d643922cbcd25057513be31982c72706436a202c31d08090b2e10482cb25ad0d162778113093e0d1207bc0f70db112e625c859715de191c2cd8aae8c8f191c5a0859715de41bc06846b383ce03422b4c31d19bd12e65a18647168215a459e84b9232e079c02a45978b2e2d0c2f086b28e6f079c70246b38ad22cf42b2822b0b2e2d0c25c8b3f0b5e2d044fd92671afe1e8c557870b1c0e228a323c5690b5e2cf22cbc4b9225e0c642cb834d0cde079c3e287cb0e161c7c206938b22f625fc115828f0476352c53145978ad22cf42e88565045616bc91c8b408ad315a40f889fa8ad312e459f853f8aa20ae437d877f0b9615a225cc5a30b5227ec5a08b3d00363a245a1440b86322d7a14ed19919d60efc1d98ce68527004c8d14247990e323410e8c88811f091c2d7821b0b620fac0568b5f140a168c5ad8039130e0a745368f3306ee102c149808f1956379457b440d8e3e1bfc3898d648817261c39d87370e8242dc89e871f1aca1f7c57b4293930e13e431788b711660fac20587df15ee0a4c92e8b3485270c6437a86f720be1c6c8bd93b305260b0c338429d89f24b5c2e780950df61cf420683771e65091e0f380ad0b5e) (ReplayFast.packedGroup 6 0x29a41888339168a21fc5a690c9166106865ac831d03422bcc0e886f50572079c11f87030e160c14115818d0be908fe5ac85690b5907465ac831d0e02378c25c41a196b20c7431980651152164433791fb08461a5c32f86ab0dea1bdc380913d0e360b24163905527ce45ec9d981a103a209a411f8ef68d57490c5984697863a18cc38f86ff0d2e46149d9459196b219cc3e287cb0dee1c2c38f82b920aa45ec0f390530b2119ce5ac89830ce6379457946738b5a19cc15c86f50e02260c35590df090a2cc42fe84b88d5716b45ac8ab50ad328042b485a916a919ce4c185f516b2191c55a831d03ce063411583050e1a42dc889464783ce0bd450085a903d629a41558cab031a221495645ad96b22d5c8cb81e702022d645ab919703ce16b40688af28beb4c9c53445ad96b22d5c313864d0f5a1c7c3d1870b232e079c18c923922f6191c2c8c22b051e16b2032cb590b222bcc18c806516ae189c32691972472439441881e704560a3c11d89830b5b352c534406596b21644579831900ca3fe4188833914c116462728591061a34f42d68b568b232d64534859109ca1884333830f1ff116b61e48b588b232d5c99391968a432ef456f427b8b5e168c13d8adf12fa28c410482fd0a4115960b085f5078909ee32482ab061a0bf413d85a30b620c54144852107fe16445a78565145d164631485b10b2227744ff84ad0c961e8438089b50591164632482091566159625684bb26d914a67ed80770319148613d82890061145617a867289b70cbc2dc44c5a2ca338a241cf5f2246338a1bac2f909790ade2ab938f06ea0ada218c5e101f23b3c1158e07015910762e590cc82af40fc82e810b02ae1642154c1e702010a7e0f882950e8a1b7a107c37d136506ce18a832682d70f140b0803c806f13ec28a8037041d02c66ee860310a100de7fb8449006e02c445088c8806f02c428a87fb09f6032405b80c71fee1094682842b02d600da058c4fb0a2a107414f843109b6458c18686670c1606cc05887e70b7a0aa47fb80e704bd10c630a845b241e1a0220ec4fb109a183c844440b975e0e4e0f88a28870f027c3d1437389ea486c91987f8866b103432f42f18b5e4afa168d3e504350a8e8c482fc85430b4409b424789ea083688b891f06f612e20fac37b0d0d05ce35791b70c01044628c851b042502a628d8ddb0b59025618088aa81230244088809509f616bc022804f002a16c425b8547233e1b2a04ac111015202549e84111812a02442d78017015216c42d1855710060e9c10d85770542011c02681111fd24afc6a984b702e5044604885570aee013402880470b5e02a42d1821b12fa005c1508095002a16c440183a70bf24a8c2b284fb03ea20dc08892be83eb0e1c123887b02c5025604a80a9012207ec2ab8577009a086c2d782631e7e199402383770c46398c7eb85a312fa00642d8910d002e36dc00a8803074e07d421c85f91d9e151c2428a53048e3e4404783950d2a08345094247926a1acc48d41f58b5e16c41c94095815202440fd85570aee013412e8233043616bc1318f3f0cca011c00c85b1221a188c73180150b46200c1d390dd05e2025428b92a312a6102a04ac0cb0b5a03ba048c5b1220e0a8c04885af0152168c2d88557066a3fa495f81f506e6023c2e38fd92322086c5028a6d130e02540f582471b3e08846d04373854616bc05483351fd24afc0fa86010b6243741b98393896e152a1b9c0ef0ab10cd615185570bf21594767919106ea49fa151c0910152155c40185b121ba188c73183350bf21594767808f05460dcc0608ca707ea0e2436543358c46398c05485b1097216bc3008fe90ba2102c0f3841d07261f7c18a8431066a262453f8b368863261c6ef8b488727107420581e701523fa43118e630b6216bc2d184310725107620581f901523fa42ab879121ba188c27d80c108b242243f5890f011d102e05486010ba23fa43118e630b6212e42d785a3043625f44c38b5f083a13ec8448af7081a102c7c4441d89f21312048c5af012216c425b4387929e120c34a4373a0561482048c0a9012215342fc85651d9e11242a385b10aae200c86e837307e6145c06587e1070e155c8c8857686e717e476785650c46199c2ab92a307ea15dc1278374812302a427d837301223b3c9e185570b5e02a42d885a310060e9c180847a812313ec27f86650b5e02a42d885a30aae200c1d385e10bf2492c2a585750122107429481b50436098c7ec8d530d550dce27d86650b5e02a42ab88031fe20d4c1b986b70bc217e4294854a8d6f155c401856521521a4a1b9c32505f902a62d880a9055617ec1b993df0ac90dce9eb82ab06ea155c1b9927e81534f5c2ab80a906e614863fe857686e717ec2b28521232102a600b93d70aae4f8431183730bf649bc2b2824b0152030441386b686e7155c2bb852124dd02a62d185af002a005c9eb855727c2188c05483730bf649bc2b2824b01821adc063895d25ce000235bc55707ea229c1ba85210aed1ace4be8a1f072a2812353c21f11111a8648389c103e6277a34ed295147207ac54b45359796301c5f344199e9a47a21b2c1b7067505ae1b2816b0c2a1062299c041008503f644280428093012407e817f022d12f61048030890726841ca898687c734641108fe687bb1e7c68c43c5878a0f8c5ba43c587ba))) (q (q (ReplayFast.packedGroup 6 0xe241d2880d042e01441048967159612a40de8cd880a312e431086f10caa01423e9c06d0c4232b425486551596082464e87d30d951ed625c912327ba221403c883d27c611c406b80b504321f643da8209043a2b2c2548e248f6b38c471983b91c5918de25c806d041e024c86f863712ce082474981eb12b20c341ff811b195a128c4c54637897218dc9ee888500f220f4883893101ae02cc00a892302ca265a31bc4b900da083c04990df023632b42518abb0c6e08243da8c9d107e0c749af46b78b5e2e6a049c0930b5216d4107c4b90b5e083a234c4f503e2172c1c08468841f083c5cd45918aba164c83985c0851307c441340938b6a15e404982890126006488390df0af200ac10b84b907aa0e9c7b291030eba4bc405b8e1119f216bc431912d03fe1adc649428989720c3c31086670032441c86f802b042e13fc4318289069f16bc1c2428984ea16bc2ff81751c25024e049828909fa0d3a144c57909720e9404984ff10c60c3c86f912327ba22141ff859100f2441c9f180eb0512005c7db820920b6369c522434f8b5e06642bc84b9074a024c27f886321be18841c282750caa17fc4c788f30de2457c1048d2906fa2b3216dc263008a0dc20c7c30f21be13fc5c6818f229239a436542bd872a125c4418eb722c239620ccc5b5057a066443142bd857a0b6c2d7834f03e2391c7ba8405a21e1bba16dc5b505b60d3c43385ad080a128c24b8a08880b391c41e847b0eba3dea15ec5af0b6a0af443390df00ca1fc44ef8a1b072a125c09684048fe316bc2da806505b60af41a78867113a1fc46ea88a1023621e43ae8f70913b16bc2da8065057a219c83d90df113a2b345728adb072a142c24b901707aa408a44ec8a905790f462e692d285b716bc1e885b500ca219c88190df20f60b6c15e8dd510f307fc43c8a1b13ee2a0243cc3952301159e46d8a4087a30af42a88377069e0aec1e886fb0efe159c2b18dd524d90b6e16d82570f6344241aa4729a08a412c2c08fc08de33f7c67983bd076e3ec2176c2ed2092410c1d88d4485db0bb481d83b71a550bb61d783bd1a690af62d7819902c20d3c43382bd0472236c51a889d25e50af643382bd1baa274215ec199069e219c83d90df05da2b3c5748ae115ba292c0f882bd0dea417c4aa915085db06641a7865b0c4a184c433907b0de207c46f482bd0f8a1bd489e82ed177e0c74182822b0e510bb637881f1069e37a43e287b109260664433907b17462a0c927831d21b60bb427e8b67102a267a3d8cf75221e0d3c3778e468de306641a7886721ae353a175c5b5070906666ea87f1023616bc0ff865b10f222842d785b5069e184c86f81990bfe17ec2a6854b0b82199417581b7085e1bc20ccc35503323d343d848a18b6a448c7f88996913b172c2e785af152522265d18b85137a2d7422784f7091243ca410c9bd022a2e121a7c34f10ce1a2c3f885b50b5e218c1c2811316fa1294806434f9112219c86f8113069e229c504434f869e05b4089888910ce437c4508031041220821a7c86721be2284463834f02262224018820912890d3e089888910ce437c18787f1078a142c1a78031041244a4249889c918f044c444907b115228521a7c28922620d3a454c86721be229e104803111430a248988354913b244c81148898b5e437c0898ac10b6a2ab44338ac315761cc41e287f1021e259243dc11512d521b68e88045190114a686f85a9055632ac29491d11c2521365cf8319161520de2ff825c905f0344415c09103fd209e0f58a808ffb14144d647fba2921b2a3f3c90b1936088c1108e1885030a044b947e19946344a3ecc9e51e3e3a6c09e8e3a873b0e7473647bd843a33923d8c3850d3631ea277d33506363b1c10e84ee86bf0dfc3d8430786be0c1a240c7bd09011ed63da82ba8faf1544417462d8c5a3b6a3ddc3d50a911e9e310829d116225da3cfc17507491e3e25484a307891e2e0898820822f0df4428405180a20e2408b92b90ae203fa3bbc7310e9316d42d645f58bea283c1e285a90b6a284439885ac8e4b16cc2d6471d838603da05dc0bb0fb11bb667e8f688dbf0c449bb4509818e142235fc03711390a8601b88e0820b041415046b7840e45d2355c08b248919e628d86788d2f0f7c85e46758c2619d22f1c30f1ae901c62f180708c8f0c4473b450981923f3220cc4f5228510164419016830f10642599289141a16b424b85090fae10ec6cb818713d2284c86f830f0809106625992890b5a125c20c8509941a251408d8821037a385220cd2890b5a125c506843b0a12284c25983110c8e365c4f490df080b276c0968405142a18ec20c8ebf067219ce2fc89d50cf9191e2e586338b5e283a284c62b23fe142485685cb128a14145078409141517d60b092888b5b12e479b89f88b23448c09745698b5e01921f0c10f1fd908fe50283e103ce086c032886d140a0f840f3821b00ca172c00d8a07020208fc4f3915b0f421eb43d2905f0e3e41ac8bd93530a060a3c3a389fc86df0c641b743e1940a20d403282b9232e1bd450382c9a27a10c211fca0501a2079c15c86ff0f5a465c823864d140e27643148db1140507460328ab901222acc2d792bf156e258c08786d90e49068638e90e280cb01942d681a1156a074457982f50c8e0ae485b8dd507c21dda0e8c5ad140219cc5ac83190522) (ReplayFast.packedGroup 6 0x3b7c2c08ca51dad0216972863b0c4216f486281b709a622ea03fc07d0c760144310807f0b7a4a1c8628109117501fe03e80bb05ca18ec310807f010648249439257035e0cc477e8dad059a21f203ec0510c4201f4052815700a2020404280831dc20a142f08d3282af18ec6f340bb8c4202960c181850ccd01f631d8621010a01fc0418daf0e9601f490490c5021216ec6cd407d8c7601fc04280831b5e1d2c31088bb050a06bc08485e11d5d01461b3805102c202040418e4280a3020404285af1206132438887651a6e233a00ec87f088202040418841243a07ac40c40038006014400e800300a202ec0528005095e12140ab830d00f9055e040807f0fb6055c423407d8c420304040807f02263aec12387f300fa1d520abc6c5124902ee3f480a7821e3bc2052c441014a024446740a58102020c0f9921c80a323640288711099101f6364892480a301443ff808100fe1b1c4924051814a000c9b2860d00a20c5427f830f00fa0aac4018ef102ae042c05d885901950296416885f000625fc49481ed0102020c90e405189921c3485b87df10be4b5c416400380a2000c05387670149029e47186571185029604080851a6e414445e40518006247447f80a5061e014427687f6814b23fc69e88e908a6020404284e50ece131a001c3d300060f0a028c08100fe05ec3fb40038b6a106431080050cb2194c213808100fe000c05280a700a235f430c8d1d09b223942e0405183c60a9c4c78050814f01fc0418dac814b207c3d880a48007109c040807f0106000c6d691ef1db9000e21386e9000603141928c9503c5000e374808100fe029c9c081bf192a058c0f18d7d00061e42053c08100fe22ec82d845b002e058c0538d7c88332be400243c3878624a4042807f09921c3c39e88d902c224621e1c41907861ffa20cc8d9010201fc360892487a7020403f83d30832132438886c708be1ffc49288d888331884213841909271fa4220d243219e132220cc4f3010201fc0bd43d3810201fc48e83d30fee13e40bd43d386ce213c0408083243a07ac411436789fa0e3a19fc499025a3f8a191c5cb02c24bf46574119862213f43a38ded02310bae1918a86858b0984101428780260a1a105c2fd04150af68ce826284c300ac13042878046437410742618ac208d4102420f84060982102c5c31d72171a0ccc9f5129e070451841879bba382209fc015004e45e209ccfe11ffa0cfc79241058fce035a076c6a707b9035e51489c5142502be24e8b7080e702cc05a80af055e11047f44051850e180200fcc010ccd00162d485af003e00148e8820f1956014406b818721be11c42da9107107a448c00a84190bc61a2a00fc05101ae061c86f800508e2474400f85b506ca16bc41e93e3118232ac1ca841922ae3ada00fc5af00a2035c0c390df000a11c48e8820f1956007c0968e812052304c34e401f800a47441078cab00a2035c0c390df08e2007c48385b506ca3a0441e80791f0e342423c8204800b16bc17580d721be001403980ed21be014406b800500e616d43ae898f0432007c2ff82c480e704e42da931a800b035c0b0801f00a2066486f86210b6a04fc7349161020a04dc039922f12ee009c00a82bd014e245c10b8004827f16d409f80eda21e03b209fc1990caa014406b8863003e437c3108529027e09d440983a4827f218c0b0806503e23a04676812d027e159a1b2c3d31199063e4cd850b0ff9035e00e819921be035c8a2888f031e152c33285ff06a5035e2d480d6857b046c34582bd25122cca15ec06d092e32b206bc5b5057a035c08d86ca857b046c15e91d10d950af608d85b5057a4f7436542bd8a9a046c36584fb023616d400f805121be01e4883854b016a006410c880b186e024c3458209025a3a1c6b584031d1908167328ec1027a3d1a0c7c88f0a8d061e24684930789048e08d8043a3a2010a050c16102a24a241e2401f80a2437c00f8123014237448e687550dfe1e2c15d40a18f16046c4a291291bd604dc09c8a9d002a0282091c12300a1007e028801f0247125c3a4401f803e169402890df0246061c1028a10830f437c187801f0216061c20484fd06ce14cc57541878246007c0288a0b09d616cc0c78186840b44a415e872482473cdc028401f85d6007c86f80731d6616d434d4073826e48bc00a8204803f427c02890df025a277c03981ff024602d405980b70f861ddc4ee801f25e1048e039910f024642bc076c6ef0d9501ce02890df0fa603b443f807281db2e349788051025a048c18790df016a03b407380eb06a621a44e0801f803e0d923e9c051025a437c4ef8777136901ce09681230d42466c7848073027a10623bbd0df00a216a43bb89e0883307fc6f58e25025a1a82028c0511412106450d87d30b6612e23e9c4f502260dec25192968833014450486210b5228742a88381022647cc20c8f61139248c424f830d018228623dac6fb0efe1fe231bc37b112901462d4805089533e1c7c183ad1f15083e43681fe80a316d40284005800a07fc1078e230806387a107ceb5120e08244864093821e044c4b240518972083c04990df00da014425482090c6e4f7403c893108e2035c05a82191f6e052c0a08e6c8c6f042c86f8637042e009c09b86ca8c6f33ec0a58ccc8953043c4b34051897201b410780930332437c31b87b50fa6)) (q (ReplayFast.packedGroup 6 0xbe404885a30b6241d479985af043625f41b480cd00f6095c34b90fd02ce18040558971006208244fa86b302710336799821b0b6216bc2d1809100621484243803112fa08240668ab708761f821b4c36901220bc428e8623061a1404333451d8b623754204830d0fbe024428e82f505aa0ffc08d91f48a3b16bc17e436989b216bc1b444ed8202079c249405589da2e6c02a86b709db13b45b3450d8b9e34b2276c11308d22872112cce10449015602a897c89b31b6c22f44d39c7245f202acaaf159e06843d186f7126e01520f6c821111105e64f481ed15fe16bc083c107153e27a40f68aff02f22c0417c91110979041e4f481ed15fe041c0bc8b010b62134c58189e903da2bfc26ac737034107b60f881790a7e2c02083c9e9020e2c0c0488aff02f24774580410793d216d4576806d01222bfc0bc8b0109b22bec9b08635072a07c4276810722060e94498817509a9041e0f68107042513b611285890e2e1b7226cc09115fe29440bc8b010b3a27a226ac37d19c90cb657f8a510b9a05e458088b513d105e62d48b0309b2024457f888d13d2135452881791d122c120bcc22f108619e4196817889ab16a426a8b0289b3168c57f84ed0b522c0c0d087a30dee136415c44ed8b462bfc19185a91605135670184d489b307c44f444d58b462bfa269c3c50b5e2bfc576873115f513269f18f86898f0aec3ac86f50a061c0468386808933484c5684493a32a0682243c1610b5a284c50f933b0d6643fa22fd2ef01f2155c22f857703ae416c056445f812216bc2d880f90b4637dc22f8fe90ab649ba22fc98f16110ade15b821a88b74f8c9ee85768883459c0d0c44103420244326862b22b62e7c4048a208883068422086508343068432686290c5619448ad859b163616ac5d141a18ca2116c971864d0c4a379c18a8df50c5218ac2d885ab19aa28748f08b0d1fd207c438a81a088b719448ad84aa88830244324848508e621d42db81ff03b2454a0b8c1ff0201000e001817087a7000c2ed41278006049a1e1c0031a5d0ea6001911a8733000c356400f8006003a1b3c0030d610d06001918e8663000c3ba432580064552184c00322150b2641a81f10b590b1e7748ee70762331a153c0910b6d09361268ff080c70c4427e8dcb24461834031867c848f43142fd8246818b18ec062862103a5091e002865906a9090665486590eb506f60de81bb1625087632c8cc8818b0a8406241078cb2265c33283fe818b106406292c1043a041c17b82cd0b5219a408883ab0ac644cc12081f11fd2196489187a6818b18ec20c80c48483285c5118731144d087610e8419020d087633481110ac6087417b83ab0482090e2fc928684832754054808b010e425c41b423d88964e5c9134107a0f608f42fc90c5250e06dc083423d8c7608f4062c0c51bce0cbc49c423d9bea3fa42dc92e50cd204441d58563070a16a48998cc9110a22aa10ec6590009084e32c8d3083db343c9f191231ede08747f041bf89460d7a088c163015e06bc00d85b5175e16d40888161175616ac4be8b730aa22e3c9538635090e46ca088cdf50b5616d42228fe9037e044440081b3a46e06ca0dfca2912fa06fc239859d151906fe0f081be83bf1dfc9318a28837f25f451482f9097a2b620d7c5b1035d06ce5c7928916e506be2d78b48815f192405781af037e168c5a3862903be08fc93387a10e021b6c558820903660b1a0efc1af0b462d1c314864914ca193446e823e837f02bc2d881af835e061e0c380d0835f0fb45c581df16dd061e36d81fe815f02bc0d7801a815f061c0df80af088a02441cc83fd0bc23fa45d6828f144a26c487291a915ad02be0c381bf03da079c10d8101174e13c41fe8bad0c521784482864d22d21e8c3d684d50e161c7c1888e7915ae190c4518cd5015d07b615c86ff0f5a07b41cd864c83db0ae437f87ad0dea44f40c386f308622e2a0dfcb15035f086c0f382b905921bd20c3c1af0b96061c96285ab22d218a458b41af830e0c8c3218ddb1bea379c368831519aa08ac3848fe8830f0e6432687a30dee0ae40f38101088a3fa494680971cc506160f889ec815f379c7f48315051e43946d28629015d060e6a8811512f505e68fb832281432af44c680a116c1058e0bc8bb502c616d45a5417982f22ec40b185b1169505e61d4883482c728ac0bc8bb502c620245d8416382f22ed410d8179176a058c0f385a3176618a492a810f05e226b20bcc5a902f105ee104908103e21da20bcc5af176228ac0f885af17622ecc3da82b882c7125c5c84109847a090c7ac40bb89c61a7c1208f5e814f4c8c08d40a5822a4a3a042cecf099a199a041c51d0a3e084a040cbc5006e2ee2028c301023625e40c3401d8a1a174c90a4003803a000c75e87a30c9a18ac0408083103a0144478401d80063af43d1801c80a307c490e401d8b46499c0bc40038006029c2494003800623e400184c90e1a1d3c89e88d909ea46c43d988b70b9616c4494400380060074028407d82260f12028c0a500fa01440408083010a0c2418c870b0e360d049d980bb052a070c42740bba1b2208a042c0810106021443240a580a220e40408083243a07ac4074085a74e20ca03fc42501ce16d4225407d80fa1784943407d8c76379c03e805100fe021433d808301023b8c2e18081010615742b0817910e6) (q (ReplayFast.packedGroup 6 0x21ec17d40ad80c216ac00d84ad05524a2a031c2a9057101860318025010617846f3867d12720a140308025014a018c1918119010617846f38939050a350c6c1864d0f561dcc3d186f70cfa06dc7888fe908721ad4281816109fa3d5c83685371241018e04180a5015a02bc6f3832f1bea17846ed84fd0dd6018c36f80ca815f020c6f383151bb606843d1870b004a4f1436840ad814a058422080a50232020c6f3832f062a178433e8ddb03421eac3b9816123b21784699842f004a0464281852309ae15ac24e853708723fa4147918b1b4a062c2e5810b251e2c2a054c387034102960528083015a06843d180a91bb6226404190d1012213fc18886471cc6364c04b80cb1bda026c36a40ada1a200dc01285e11bce19f42e2851b12e228ea054c037015223146f987868153376c44c808321a2029427f80370ede032c0548fe90f5e039433180ac814b040441580370106379c8688df50bc219f428d867900c202d43494083810602fc05240838106024430985e10b82020c01b80af088a03541ed88d70a95035604180af006e19a41d581110bc2190430985c110e60fac321836100ee061c31d897d014a035417e8113091a00c44f785810a0639248b0896e81ab020c05784451fd217841d586410c261704439864306c201dc31d80a50c16035417e8113202a39047de84031b79035629586691f6240dc81d841704ee17643908743087e036c06a8d2302aa3722057c63b010600dc9a386410c2617842e088730c860d8403b818712fa029400d8129070a0e547d8903b0afa0dcc05741878c76020c01b92a70c8225f43218ad1173a182450f40af8e462e72052c0830122020c01b863b0c861904052897d254e2b145bf86091425029604180370c4a182c057864f0f461e9437b818716de0ae40529352830f1894057864f0f46020c320860b0c06061c27f906d003647643a2836d14f102be041860b015e180c27f906d030e380c53841878106180c27f860b20da476401b86250cd20eac46f8110815f190c04180370c163ee4560904725fa02960f391d903b241b408040838106029401280af0c8605e419181191582184c0c340af8c860294191808302c202bc08c8025089e190c92d8acd1616065494540af82c2020c05286430646063c31281910c9e1e8c37b874d023202bc0ca82b8815f3784057419583ce0404321861306c208ac312864f0f46182c6e58311125e4a743c341918c86009497080250c161bdc3a68465022a046458a897509fa41b457382b8831f04642288643004a1894309864f0f461d343af846308ca063c0c88b0b0a0a07f482841918c86184c2f085c107d641447758acc831f009456d8b1d030f0d84115892e814b029408cc00108bd029631d816102322dfc31d8b9d177202940c387411e821eda0c3c63b13722e745dc86430c82182c79f8dcb175e14145d78a3715c624ac4be8d550036078491583748233046431d8a13143e020c31d864102d325f42a88066823318ec320897d01f3172c1e040838c76481c3218083064616c47ab40838c76484432180f9093219044be81e1097a0be40418685245903e631d920701f216c45dc40f9878a18ec5cb844f0c862b7c320897d0c1228c205dc5810061023e27180bb22e236ca041c36908bd00960478369011e13640478083004a0ada047c08f06561f7c22b408f811e115a056c19110c20652047c08f061e020c0568119065203e430992230cee1704143858f0fc610943c4801901360dc46ae40f9830e023c05681190a120c3c041864904c203e4105412fa156194208cc08f0106046409787890be2157c33f86750d0502b60478119015a02dc2f48e108267443c0684119861e364a07cc013041d02b63c4808f0c9202b2047c1710202023c84b922a811f24f404788430bee190404182b0811f36c449e40838106023c01b810103ce03e436d83ed1f923d5c83440ad861e11d2041c30f0c9211d41878391010602b207cc08f08ad02b604780ad01f204cc22b80b3100a0c3c3c4809b057a0462099c0f9100a1e043c986830c2a47942f440f987e204cc37540ad9102184c04781010c9233f442185e10e6a0d8419488251e85023e28e845e810b063c4cd830b1345014605586008003000402885b106d20244311808f01f24bbc2f080ad049208cc9108fe92636112c75780852115023e04785af06d201440f385b10b460244178816912fa0ae437e8773035e2bdc5948799256e432a0d7c2b90dfa1dcc0d789bf16be36642478ba4835f18bc1a6937b0ba208ac8df41698b4601440f39378811f16bc1b480510ae6079c2d1809105721bd437f913d0f5a10c495e897d163e2f049c5862f069a08ac95540018b4601440fc90dd0b5e0da42ba857303f616c404886650fd6093c8da80f90b8617e4000845923fa12c404793e304e900060288573049e03e42d185b104a6200c3f581f91b6e16bc1b4809107ea05a4199800082d30c44014816904b2079c258920707121f3c2498f3e82cf147c92f40cd9146136c30040518b6216bc2d183690122086c4be80cd00a20c4401c840902c2156c24392070962190c6ed89610ce608540b38e130bf6228c394867d062a14842818af709722cd40d7851113f514863118275237615c485182cd1089059e34b8f3280a302442d7821b06d20142066c5af06d2) (ReplayFast.packedGroup 6 0x7f43a080630d3a371c23c8c4d04462f820fecc3308f230b20b4c621032a07540fe8169142507f600f86010ba206540ea8063147a192c3d4878503fa284450a85511b8e11e42c241fd80c6065451e8e9703ab188c3108a37141e478429e41ad90761e8a0cac01f0bbe18020c9c01f0c02177c31081870c46064c50d8a1f1412018c51e868c8327007c31086230b6e016c0c386010cc602e47ec859f04b6063c1ed819317a630bc6198c25184630b4615909b035210547cb87271ab5064e3118288831f007c4ab40e1803e426c0708bd8830f1984242854502ef18841ad416f90f62b0207dce03061102e605c80fb17a6088461040fb84460e7a05cc01f17b2309410f8c34812b007c311866303aa025204bc1ab083e06bc396403f803e2f641de8c4a806700cc5ef803f17a5025660c81fe80430e04509401f8bf6007c31186210b6e0254010801f0c46183430586210bfe025c0ff80b90b4203ec5e9874114e2050e25b8be681f7188c0ff801f0c4203a403d888500ea00641d08bed27a6115c3a040b9803e17fc2cc91230c46025400f803917ca2f841d68ec8812b17fc00f80fb0dc6188c310809703fe02e41c28bed0e82034404a40fb803e00e431185ff01f60e148fc40fb8bfe007c01c8623076a1b32010c623047207fc0104033806a00cc6154021803e448c11c80210bfe03ec00f86230c4217ec2db860d0c162f245e987410286168413e84572315050e5f2801f0dc63b4c5f183f717bd03ee00f80390c4602e45f983bb17e102e600f86230c4216dc05c8c2f01f616647698c4118d6087c34d40fb803e00e431191268173007c01c8621076a0eec1df80b9096e31c205cc01f0c4246aa010c5ff004208e400f86610c4618842a68161240e30c412292030e810086859801f803e02e401080130326427409a811d17ee2f2c0a18bf481633d5c91640a78c4618849088fc303e23d5c5ce401f8cc2198c00f8043003e02c405380fb17a604c660a813103f903ee00f86210c46082c0588621014e034418040b18cc2198c12a879c814f029c0ca401f816205dc08d86230c16184431080e5003e0c041a582f311fa063c6ee80fb17a22f745e7816f06062f5c0c38bd3012e3ad20c7c6610c422f2c07489012292402c602417782361884072801f05b205dc6ee8bf717962fd40748901028a30120bbc0e5040e046c14781a10f521b84113878b01f62f2a00fc11b0cc2198c310801f17b6377407dd1cf0201039631082fd01c902c607d811b0cc2198c31080b117ee007c0a182fd05b22fd2058c6230c4202c207dc069023618840bb80fb096a0d6c60e8149180905de30586110c420a5c151830081f7198408d85ff0a9a0f3c2a486230c4206d48cf8195004e0054648830101f610dc3c480d11bba055207dc11b0c46183430586210b42025c0688176814f2f6c60b86610cc6063c0a481ad003e03ec0534195982e19843318bdb031e05243dc801e8263305431082fd0cc2198c0a4819517f206b409880a68417025c3a041fd832a05243dc8bf883f718841808c17238e05240c787b9243d0746311862103a107e63118621032231620e8c41b06461de20d7c72b06cd0656311814902862fd42028c08831f063c60640e58cc2188c3318621023603920c8ca6f0646297a0c7d27317b5061e3118a6682ef25f43a08ddd1c4105563a08bf881cb02c400f406595361e1a01cc039031e18840328dd90972039448b82bb0dfa1d4c0bb8b330d322612032c17701ca019457a411785761bdc0c34065831e00e40728065022e21fc535411783220c6408b406581ca261427c819102aa019420691c4832300e4072817711822d720c7c0390b5e019401c85a90b5a03943428b4e830f0c6c3818de282ef16a401c40e58b5a00e42d7806501ca14b20acd115064905562d7803881cb16b401c85690cba0f0206dc6591ed900e601c80db0592019206dc03909aa00e42b18119155e074201cc0db007200045364039847203945a481550122117c5a88b5f007216b44c381eb25ae056437a866d00ae487208bc2910b5903960728a6d022e055603281f30b9a21bc3db4117822e046401c4117930e045c0488b5109e6039453685ad03d61df208bc98701ca29b403284f90fe9039607284fd0622469406dc86f00ca172c06d40e58002261c03285cb1ce62cd206dc7b703e208fa06ac11b1eda045c70e401b80c623445bf8621141e02942da801b01b6398c53b88e703fe03940bc829500da120c0318b7f0cb20352072c083000a0c3c32c8e4e81b70294041806316fe00dc5b780db02f20014242811b10a22d94229841911ce07fc2638e1d05ea2b0206dc991014a00dc5b78851037605da06ac0a50106018c5bf85b5003616a45be8b6512c20a841ca88e703fe125c7c340a580c62dfc0528179017f21c400240a5878a070c50780a514ee134c96b40a5878a070c507806316fe029418880bf00360ffc036878f21f102fe03185b516fd02961e28a0f00c62dfc4c88f0b014902b62d78b64814b16d400d4063815a018405280250106046405f8063078a05e44c88b7d038218a46fd8e3480c7046401280a5017e0184056806301aa25ac4db89751afe253206acd51022a49945db40bf80c2180a057c565135d02b62d180ad00c706843d186f700c2018a056c061014a180c0568ac115b6))))) (q (q (q (ReplayFast.packedGroup 6 0xec005862107ce0d6c631403b8bf200ec0558c5c8077318401c918d075a316a01ac5f90016198401a83e7007631742c987ba8077002c01a83e70072318431183ad0d9e316a01ac6610a9900ce1dc80388017182c0058033006a17e433f40358c2200cc01f800b088a00d404a860b15e206d41798096806700d401f800b088e10a430681b70d261bb2005c00b006a007c330860f0c0200cc270803b0cf606dc357403b8066007c310866306a6025462f91c7060201646308c4718b200c460b84110442000a019c01f007e00ec3008035011a10dc019851f0bd6032c01b80510c4203bc91f84b507d100ee046801f0c0217440058095006a198431186630c4216f401d8315051a06dc2ac833b1cc20b0419e900b0092096c82e879b0a4e18844a04049803e460c30085d1006a140c31181ff00ce04c405c403b807600d400f80950c161844331862106d60d4c0da82f305f207e201dc033006a145c00f866306a607ea019c08d006a007c300800b0c1a182c04a86110cc600cc8eb83d90d5e16f40da855905e6081407292490ec100ce00f8fe8801700d400584d7036200fc00f82e5110e05ca005c0350362007c05380cf0c02002c077803b0112013401980cf003e18042e8809500b600d411c850311fa01240338131052d033e01f80a7006a06c430580ce811300fc05380350362182c04480cf8852111c22285f9100e19fc5784089a32600d400f860101de002a026c01f007e0f5c7f480350362029c300800b07b619842a68d08807700d40d88089007e188c3068be30b8200ec2238be507f60fdc5e48bdf009a0f6c1c6853502fe0e2205cc0350a06007c3318bd304b6019a053c60d0b8d025e01f8445006a10a400f86630c4207741a9809702ee225c63340978c4618840c84095807e183404a85ab1fb2170a04ac5f900a200fc01a8503003e188c33186010b56476c2e8939320ee3f6412d8017005607240338bd3185e30946168f671846309c02c841304ce0b641698c091852069c7cb8727071a00cc6158d5b06b2049a033c6230c421d04031806680a300fc1e6805080cf485434e405b807e0eac00f805b18963b1461d405b807e0eac0338ec5187e0fdc6204051807e007c1e383cf0b561804311862103fa167c439817501720144908803f0cc2454a028cc6d18ee0fdc63a403f80b600fc01c8051077a025a02dc03f00720144067801f0c02068c78a405180a200fc01c80350c1646345ef83af17c217e41ea90790fa9014601f8039003e18045f283b307722f840d18bde807f016c5f380350c4201445f08039231a2f7c1d6803f17c9016e01a805b012a01446748c6c80a300d400f8c970a82014204ac05b006a007c31080a7012a00fc629409580b60254053c01f00a1025631186210072477c031803500b6025421986610c1e1b8c2a0815a80b700e401a85030c4618841c2805b012e0eec1d891df18de15040b0812f0e5d025e01c8623070a016c01a862102be00fe2a084b0806b188c0708035007203ec01f838500b707941de83b718d100fe01f80fb006a038402d80cf012b188c1c28c6d20f23a74621403f81f600d401c801f0c46314c1c2803e806b016c310889700b61114070801f0c46182c310816902861a0401a80b1030e16ac1eb9211014e063c04a8c4b1892313462b838108da19ac5b5409580b203641108095187a30ec61c826b012d025600f8fd9012a2fbc6158c29012e30b20c7c01f18aa30cc1108c451fb202520c3c5f900b500d602d85f918fa05a4638841f0286319c0d5801f18a609ac07080d90756016402d8c7f0b560f4c0c38581006a310c1cc8fd9012a063a0a1c60b02d2016c22283ab0286038402c801f032617e433e817718fa314c6388c7f084603641368195182211e40d481af0f190656330860f05aa39a426e81d08327016c0a180e1030e111400f862107ae48440538c4b044230ac8c38c3a830f0f5c6364169879a016a0a1c05b019e016c310889718c503ee02d8621112d038602d8621019e225c5f340cf8c420d6c2228d5280b7007c067909b00b2016c0c386610c46182c310860f01c2314c631854518ee31f4608914505fa0b6420a88fd18ce1a0462184dd035609ac20d8779044203ea070c6610c42152425a40cf803e033c1d5805b030e18845ec8be517d22f345f380e1082a0f3c5f0805f096a23f45ed852b179e451421f81a517ba1d0c1358330819f061c00f86010c4202ac0a180390c4212dc067415f98d231ac1da8bde80cf007c62883f7189d016e0c3801f0c02188c310816903ce425c0ff910f02ea476c11c81fd00b6019c0c985df0b6e0eac0ca85e102bd06563108623173a2da40f3801f235a268408a868717962ffc5fd83831d89057e00f86010c1a182c30886630c42183c400841b02be332c01d85bd26cd064e3118063032640f45cf41938b96419c2ef805480cf18840c3801f0c4631e45f48c5518e6311411085131436287c50485830d19016e00f86010c4605a40ba81fd03fe08e48ed81870ba2188402d8c7917d231546398c450442144c0ca81930afe07540338a128327188c031862b0c961e8c3bd9215142a1db451c405b80b606a423c819283fb10d414d4193803e31bc6268be1187a038420a826904420c220b4c187003e18042e886230cc618840c98169017216547ec859f04b6) (ReplayFast.packedGroup 6 0x16bc0268b6f0226045c5c5405b801216a402d81f3001242ec03081bf011901865b891731415016e030805b0076019c0f880710011019e028809f03864eba02dc09f00b60144033809f038603dc028409f80c22e2402d8061174e027c0f88a22813f01840b5406795922e2c18d90d9013e1c6a030c05b00c2002454585b50072272c9b1806714e5025e2da800880c3002443f801e80a300240b180c50076013402d800902c6031431d811116de044c2518b8b24b6131a024c3111cf100ee00485af0076002400f804910fe2a2a01dc0490012014402d80610076025c0b185a9003605845d6843b072a43fa04bc04900a2002438e803a80c30234004405b8b5e0022028ca8900022e9a024c0090b5e28940f5829500922cac0b14049801216bc512863f1bce0c541484009803e0124004806102c500d609e8e348013012400f86690012016c95f8ad7006a2eb46ca8a24806b012402d80510012007c33492bf15ae2c5418d8d43045600d4182405b80160124004801f0646398c02d8e030091002602481a10f5a1c7c3d0905f0f461c2c028801f02da025c0508a5510960d0c8bd937120d6067c13680dd08464e2c1a0881b0d7600240ae93e6814301240d08097003e19a495f93510f461bdc0288a8b162a4b5c01f82b8812f000402481a10f5a1c7c3d1870b0dee007c04b917b051e4e2c11589371a95025e005801f0092014458a81791cc61814589407da2b61eb438f87a120be1e8c38593e724720d0c835917b26e2069413980dd0846206a028c049004a0f240b1404980922ebc1c98049175e4d1c23e4049803e046495f404386fe00e201fc7ad0e3e1e8c38593b322f61a949c5401f8086007c0248043003e01f401f40438c0600fe01f80390b6a06ca01fc03f008601440878097163206ec5c784971bfd025e028810f003e14ac1cd84ad0552495203ec09100f901464a4801f00a214ac02189ab073612b432787a30dee168c66289a680a3010c1d582a7003d012604889a680870144024804300a2266424b801f075616a44e389a9072a405c4a4806d03e2132410940518236043c021801f075616bc04b806d00a216a42518b6f15522dc204bc5af0236043c02183ab14162894251809586fe0e1472a4051995a22148838079132e1f3c00a80b302c9010e01f8485008601440dd817913da022603385af162901462428949131a019c024404382360d7432c8e08803f01444d28043003d014601f81bd0112058c1f08050811b16d401c4089803e16bc33480c50222269c5d38f0b144901c62d785f5142d014601f801f0b5e2c54589868513d9007e01f801f16262c640288b1500e206843d186f7030a0ae2028c1190b62058c10d803903ce129c81e401f80a22eac1cd89a50112058c08c85e100e2068445187a3062a1bdc385801e811301445d5808900720e6c046864f092a2e22046c05110622692044c9a5075616c4088807110620682028c08903ce0ae437b871b00a20ae437b871b0dfe1eb437a905f034201c408c8163207a4ecc298906a8113040404482b90dee1c6c028c9ab038235c437c8163062a0c5c0288de68113040420589ab011204640b14089838203dc5c740518c862b6201fc03f00a204040f38025232e058a02dce89139500fe05f803f11f600e417a805b023601b41ae808599420d94553914904dd016e2748a172512282a028ca2900a20da45d789ab021e11a45b9405180a22ebc04892c900b50146028897d151a17340f982b903be1bea028c03f0c8a1644261403f80a200fc04289ab175e20545b9408580a2180c4d3807d83062dba038c60304022b5a028c051007e0244964836900b72a3423792f31451014601281630202079c1b490470122434c56a8a47267e4f6201fc005007e00e4242805113322d842d7826506fe2e2a028c051000a00fc01c848500b5019e0f8835e80b716bc02d4051800a00fc01c8485131a2af41f7812d22261bf40288a0a80b7044c227924325121bf4596875320c1014635c8152809b16bc56b40498b5e269a021c9490b5e1a144d3403f800a12bc0b080a12512001425780a1090a2e244cc817d1ce6101c132403b8b5e2e2a01ac31d0e1a1c4c3d287050f963a8c1088b8a803f0c1c71a400b8016007c07583e500f2002a00fc035003e180201ac00b0c46198c01a804503fe32440eb9082806b010c00583e7007e0124085803b006a18846ee835b001618848e88bc70601012601d800b003e188c331862118621d048e88262807f002c33086630246007c331803f04c600ec311862102a9010e01d800b003e198431186630c424f8c44280fd04c6377408d81548077018c2e8803b0a06012490a80431cad0126024800b0cc2198c9f180fd0201012602480430236301401d850300c617440058661242a0f942a684aa80930f9c005403b8076010e00586610cc6010a01fd1d1001500ee005803f07ca00ec31084b5023600fc01d8049009a014463b8c1f00f901462308c1b0789013608d80630c4618846028cc3016243d42554049809201346038c02809b0f7c005404980160f7c636403f8076018c00586610c4600e4256803f192e31f463b8049183e31b41e2804711160e2c08f802b180a01c408a8084809312b43118c77183e0f141bf80ae807f002c075842b089500ee00586610a921a3c2a34035806a)) (q (ReplayFast.packedGroup 6 0x35637b85630572331401f80d4824f00dc09340d5953603543c341098212047a00fc11f0dee158c324801f0646111427f82ff00c60ccc3a28a3f0576042c2a4888f0d45047e2b187a30f8a068400f8323088a16ac27f806325d2047c242854524ce140c77d8a4d0ce1047e0d0934c8213158c4ad832c81530c8c70180a914ad035627a8a7c81030dec01c4071895e0012010c1e701a200340f88020801b01c4040800d02d102064dc8b7f022a13dc0a190cc80e302040b989b8801b01c4006833d178a38045ce8d6f0c622fac338828f0f8a1f2c37b870b081a0ae49c589b903ce08ac11d8d4b152901c65ce80710c8604244dc810f01aa2c8c08f8bb9241a234a08fc1091372043c08f4071821226e40878071023f00dc0a18fd3001104263348165010302040048bb921922dfa06ac59b15c6035454a8a370e7607fc5ce92d70dea1c042f086390f2a25f40f08209218e0b2c7a883151bce184c2e088731e9611dc2bd929281ab24ac2f087df245216dc08f83fc801b0cf4700800d010305b406a810902be0202084c15502ee0424591415582ee0554591417782ee0cf40b4417782ee05ee0b680d482ef057c5dc41438cba050c5bf4173821e0aec37e87530f9105ae27f808882d303ac5914165978a14ac040808301ca045a0afcf4109e21cec3db415586322ee45ce91510f961c7c86c4143a5122e72084ca37067a3a7c1488a9501ca003600689b881ab3cfc07e408d8cb2050a043c10919c90216807900909823b9a020c041095e00e40438155011a08740208085095e028c924851b0a3236d40468659052d023604285190a3601042578293011a0a04938408d808212bc4428155010a146c0438039054200dc32c914b06ca023403c883d011e02d4137815f1e6603520afc885248e062a046c0410cb20104257888502aa021c01c82a1220e20f413780151ca602340c54085808212bc1a785af00824a1c04384af00720a840ff865901563324034883d010a200406ac5f301a9055602084af069d021e0aa80418b6a0d3c2da80390082057c83d80050c760bdc44c8ddb0b524344899815b249617fc22490c5010e032a084cf7f076e3e0a050cce7075e33b2043c4810046022c04391250d56050c3e08c8b076e0ef40848dc880830d9400282a100820f9483e9159110a0054046818b0bf24a1c18980a0811b18ec35f40418a9a13fc2a58037011a0a8402085b5107a3c6c0b2408d854202342d78eb4811b057c0b1808c82cb250c04641638952058c7c083af1f09058e1d983b91efd057e1508c0e82bb0f5c8de415b84ea0fa401c41558a82090a0a9c0cb0d264cca0a1c6f11c261a545249139075e1ef2024c9eb009216a402a814301f22c2a0a8c37d0119050e2d78049961e19240248143161605e49ac81a1045a1e8a0a1c5a3161a19240bc935902261b6492a4049828601245854143a5be19240bc93590d19012601a8649043627ac17f8aa10b4e012402a4131893e044c49f400b8016204a097c00b20d904b6005861c800f002c003412780161eba07ac00b01e9048e0058426823f002c2f641178016074a088c00b113d03fe005858c8183002c06040fd8016372a07dc00b068d03ae0058dd88023002c00840e58016398a070c00b102d037600582de81b3002c40840cf80160b9a062c00b0691030e0058df0817f002c45d40b98016078a058c00b01fd02be0058ca6814f002c84440a18016149204fc00b0c3d0226005866680e32b8c5dc8b9d02a226e2024cfdb097900d600f821b11aa007c2d1821b0aae00048808c650c92024401c84b108b60bf423d401f80c200e400f8649070a00d4250837f011100d600580610646180c01a8e63013d00d6024915b0f421c043d186f700e20c6c31382bb006a3bd2024c06100c601c430180c30ca21e8c3d6870b0e3e08b45638e03106a29f40f38048813f018c56393511485025e5ea800881130bfc449407180c200e400f8089095a4b7c0384089801601843018e63064501c632585cb0f461dec1be92a50add019e06e830880c3007c01c84ad00ce018c03087ad0e3e1e8438087a30dee01c40bc8ac11dea42343ee407180c606b4030406780c62b9447b8b8080c33a8c72e403b95ca1a74823401f88ae0fb401c803b003e04040f38061094e411c56d40618202079c01283ed00c24a2c572406190aa040200fc03b07da007c01c8025177641643d1874d00c1007e01d83ed0c920bf49298ea30f42417c3248039070a12ec806801f0e5d018695880390c6e2e0201dc03b009b002c9b2403b80160c341f680250072199c06081d90012079c0268627007643c44c8403b80160c3433381d903ce0fb401c803b00b7411c560404d93762e0401dc4a103e9007e005830f055623bc6e58009801216bc00f803b162a00ec00f89ed0076007c04b803900da0134551800902f616a458b401f8012001404b84b3012e002400f84ff061e0134002885d01fa00e402d8abd14162d84036812d0cb232ea02dc09700120014242803909ea0dec9904051999200e2026c0090b5e002404b804d000a121401c805b00a20ae437e87531bc22dba028ca250012013417a81e703d60144545405b8012025c02682f50072172c1be91f103ce4a34028c18d19560934927404d801200ec4f68097007205e425180888077016c01d80510012) (q (ReplayFast.packedGroup 6 0x32fc0b385b8804b02fc04b80250c76007404d40bf804a18ec6c58097003a02fc123832b0a46220205fc0050cb218ec04c85b5226600e42d780b71fde24042148cc921420a5a05cc11b0f1638fa053c21d02b5025e012863b0dd617846fa88811bce147c04b83610b82054c14284cd22d625c405380b8812f009431d88810a3e379c6fa86eb0c32025c0a980bf12e20ab4002865903ed025e012863b1102147c6f385b5003a47240608fe9012e08f40538970818303147884097804a16bc0ff863b23923e642da80391bce025c2f08099003a3fa482b823d00fe25c407d8b53011e27244e689d10e62273a04dc9391c52220204bc09903c1009608c800d0b96026c04e809703e2003c00e8025006a1efc18b89fb01bd026e00685cb013202a496982b88133179c320822f108616ac66d855d22d61b8c0614097803a058204ac98f0d1100de1be8038803b00dc020808321a2178400e81c51bce171400780be803b007401b8083022d0076041803708e624e4868801c80e700042e5800c809b10ec01c404b83e200d2007c7df00960aac300800f06d21cca025c04b2282110c22480728097003c01c8369001a0c3425d920707fe012c032811b195a01b404a802080970c34007920709760ffc01c836901e60e1404b8d2900da008408980d4801f1f7c025800f04660134063914100e7375417582fc809b450439c404b801e0c34155836904be096c0258d7b01e60b12007c073001e0aac186825f013237543ef825b011245041b48c1902ea0b1488791090ac2036426886d2801f02d40598073001e0cec193400f86d20aac1868089228201342d58fd9088e18042dd8235001e03bc186809b013207dc1a982d7059a0384280404d81c60b6a007c2ab061a02241b4800d009a0304032811b001e1b9c16d400f81de09443f380d707020082006c00f001903ce007817a81bf003c0cc40d7801e041206ac00f01ad034600789788197003c47540a9801e25f204ec00f0e81025e007812880fb003c7eb4069801e3d02032c00f1bb9018e00793a280c3003c53d405b801e2a4202bc00f14b9013e0078b868077003c5424035801e27d2012c00f13c500860078a12803f2654007c057001d007611985e50b89003e0108035001e0aac09180d102660b1404e804f0bc5003e02d800900c201a40328507003e40743138063001e009495e921922d248543d187a90f4209e437b875700fa2c84448919722ee0c7c0f7801d03d200ec426407d86324862034c03501ca0082032c0350472007c4888b1d2472465c0e6807c80c300d402d801f00c600840728bbb0ef200242758063003e2c945cf81c30ee1016e01080a9006900ee278849101e642b41fc8401087a0ea422a8553072e0d8a01ac057006a018c00f803b00b6015c0078025003e0184032831d0522115c590406580b61774012406180ae00d4350919680b7015c01a8063001e009400f8a970fda2a4a02bc6490042018c95f403580c60084178806303421e8c22b805b0dee009401a805680b7007c7798064806b06843d6871f0f461bdc012801f1f8a214c01a402180b60004010405b803e13b402d82011599016e00f84ed001e478408081e700c2122c02d40618202079c00f928b02de495201ac2b903d201f2010c171004a00840f585b1092600d2010c10103ce003c08c92bd0f461bdc72982be801f003c2d1801f0b560182007c6450196003c2d18d430bbe336c0728021012e0402007c00f056615740348d43046e16ac4c78790812f05d4124858f0c0101a62d1800f1a86025c66d85df03421ea43708645004a022406a8207059e037c14782ad151e089c080806909fa16ac8398039149e0e1466440df83421e8c37b8d43012e336c2ef8601244216ac22580e7126e098a06accdb0bbe15742d085ab0dc5003e0078645019716ac493400f801e1574322809f0196153c04b80e519b602240808111027e1172065c0211a85025e12783110201008607280c1049e0402007c5a3003e05847ab8097001e382c010400f8aba191404f844d03421e8c3a686f70f42168c2bc8025003e032c313850b16ca23b4232846303de1a44086919706f2073c00740cb80c6168c00f874d0dee15e4012892d17022e7c232846303de18ac08682b906f21e5c0f4800f8aaa003a04bc5a303421574322809f089a018c0b0801f1eae1eac3b987a30e9a15e46a185df0456008429b84391c22480c04b8b810802118a04bc7ab0ee614e429b80df0f421d5c82f801f0c4e43ac876827910d6175c426876b078611fa010c01f1eae058403181a10f461d3438586f70c922e4c5dd83c5057242949c580211639015e00f8ed4807f32fc0b380ca804b015c00f806314720094507849d207a079c75180d1007e27c202bc2d1004a129c2d88038804b015c276802480af009400f809700ae03544f8801f03421e8c37b80e5057200fc0938a3881ab015c04b804d08ad025e00f8a2d00af1354012c01f012e009406a882f145a2774519831d0c5a1c343e38d4700ae393206ac097003e035413d8a2c81ab024406881e7003e411c4ef4097812e16c401a4097803e27c44ef833f1435007e00f8097064603943014097838e03540d087a5012d035600f810101530c4407e401f8d52180c03181091c0602a400f81a101aa047a084c01f0342047c09387450212) (ReplayFast.packedGroup 6 0x672009c0010bfe0d5418a9149009637542d485af0872018c3ae8013007e046c03280b8802700040318005090a05840098073081e0f1481485fd129501ce003806312a2000400284850d3a17f450a4035806a020a037cf6f1eda02a46714063803e0c3c03780010b5e0e146ea835703fe448c7b6806319c501be00085af003e0e142d48007061e375434e835106ae427c891827f055e022403780690a0e05ac814406f87aa22cc0284069870a403c68b806380da1a6a030cca1014e390201ac0350109016e089883b00dd015e0589386809f37e4028404b869e000201ac85b0152037a017c0010b520e9a010c5a90001007e2da8000801f16bc000400d9a2a4034054901680030004017800f003e058400680c4803f007c0758000803f0244000800f013a00fc01780c080030004003802f001a013c010806100b601f400f4021800e0034027800100c60082006c02f130100060bc84f5000200bc32f86ff01220032000c02f02c2197c37f8001001b003402582b8800300bc0b0865f0dfe00d496b800100ad016e003804f063200bc4fd803b81ca0582010c2910041007e19a801e805f01cc2e78069005e032c048805b00c24a3c01d40c5818a1eda044c30f00fe022206fd0191dd2130480940dd81ba3434053900681bb00e40508d0e81b7019471f40d99ff602a47fe40d7812e343a06ac71f260103466b486f4817b031c05b80bd0859033627a809b041901c668c90110152406a032cca10152390201fc0eb00e200fc075809100ca00142f981ff10a201941c2803701b501c60388064818b01840f5802081873a9409e8f28818301f48424039875a00e205dc3b3007102a61d88038814f0ed401c40a5876e00e2050c3bb007101ae0358038813f0ef401c406d80da00e204dc4a3007102661d78038812f0efc01c4095892e00e2046c3950071021e247803880131374004408389be002203fc4fd0011015627d8008807f1064007401b80362e02017c00705e100962c08f4e802701544e487d71435001e04180251bb6001c01785f920fa431494380130d1100be01f833d013600946ed800725063fa2003c09b010616bc0ff85b5007200fc04c801d1622001c04b902903860902003c09b010e17840128ddb1a66020c2da8099162218ec44085af03fe00e4017801d0bfe01fc9368117012a0fcc26b800703162d4c95c808c8137020c2da802f0b5e0e141888099003a0ffc04d91330966056a04dc02f01060e3c18885b50b5e00742fc85ff047a039c86281251a92443c37786d6810f007404383c5010600fc2da93110071025e14e86590989021e04185b50072025c24d802f010e0c4419c800908a204aa04bc01d010616bc2da802f010e0c4419c800902c200e43978d410f6e12247654087807e00740b080830c7616bc1a2809a8107020c22f80690106117c04c80a9003a00342a8809d126649643c184f10dfe2482041c01d0002003404180c10789020e000800d01322124054403f807e020c04c80a9010e00040068849020d021e01f8083013202a402b845f001a15442e685ee810700bc0c48024807f00fc04185150049020e017803f0b6a00e4041837d02f20e3c2728099010e429c02440878ea21d543bf86ff057207c43b689f2810700bc01f8179062203f400485af003a432458e403f8b6a00e431d85af013200740ff80251bb623d4573808302ae0c542f08df5110234cc5888087163a0ae437a86fd227a1d4c182822b05c6001c01f8377122a0292043c02511ea020c2d78ae7010e270c1e882b8810f009447a80830b5e007404389210b0e295a043c5b5004a376c47a80830bc234cc1f587e50071020e2d7809915ce2c8452d85cd02a247c201fc89b0cb200fc3448162807f20a432c82ed010e02843788581077a3e1a017c025005e376c32185e10b36220469983130112133408b402f813237d40418de7004a00fc044809719aa1d742f08083110237d4012803f0112025c04a801d1bce33544ea80a70176349c01785bf05ba027a04ac6190fdd00be0128083110202ec090803f0112029c12780971bea00746f38cd513aa00e46ed88b301ce02542ff85e1210e000411c8d27257616fc058809f212a0b340178b53058e1c1c6af896d1a0209b414540bb807e02240418de71bea009404b8cd51102007404a85e1017617048b5809f01ba0b3414b40bb807e02240538025012e37d400e80831102379c66a89d51bb6025404c86190c3616fc27086e5000e007417791f50cb21fea053c025007e022404b8df5003a020c4408de719aa275401c8ddb1166039c04a85ff0bc2000404c836104ba3e642e481e71f96057408181db1aee02ec2db4097810622046fa85e11fd20334125842f1f3100fe01280831102133c3328ddb1bce37d42f080010132007405386eb012e00fc26580cd20ae3354073875d00720e1413181e71f9616dc88780f51aee02ee05d89b7094a424a05dc385007202ec32c82d50d9502ee1ee8d5f029225a2053c0250b36376c04188811bce06dc2f08df50132007484585230f9a10cc86080a7015203441808f2f01763c92053c083110200946ed8df51bce06dc00e908b0f9a148c21988b3000216d401c9123070a029a060c685004102fe79286591e7500fe32186eb1bb600fa052c161123e029204dd0290f6d025e15686430dd6)))) (q (q (ReplayFast.packedGroup 6 0xb4018800d000603ec0108015001e2d4c0ba81ff074a006407285f9006e1a2a018c00d000603ec025402d8052003400180fb0042005400785ff0062041c588802d026900c6002800d0bfe00a400180fb0042005400780f501ca0a94345803105c2085407f804e806300342ff80870bf6000c07d8021002a00c406e83a71a9a0042018c031001a000c07d8021002a003c16188b101d900a608580288057003400180fb004200ac1d34029801a000c07d80210051004600280f5018e048c00882e8805f04b4002402b800a0324091811880530a5c00ac00500f2441c05a80b3002e005410a813501ce0ba2006c01f0019001600f800508e200a4010800f000e45847a6813710ee443c2ff8b53005500a60028021005200142388087001e0e1406e402d91160142015c11f1a1638f40a48f2080530e941d38029018e04ea011c07f025d00760e18909007a016c3aa822301a9006602888b90c01001600f8005001b12cc00140058042003400180050032024c34580fb003a00c4104878a803b221403b911f1ab2023c12e8e528033000c002811b01f601bc006c19d000b000c07d801d000a1a3c44288bf107a20040c590b51155002e06c8d0a800b001400180fb003a00642a0800d0016045c03682971d5232ec92484791b56343a005c01d013a000c07d8d0b1ff602a47fe8dab01ee002a006c00d052d006600280190042007404e800301f6440c0118d0f024e342a011c00301f601b200cc00301f6021c06e80f70016028c400400d800603ec3e84005801a0074002400d803a0272001c01f000600843ae800f22920e1400640038042003c043801f012e006401180330006027c01781090d42043418d869b070a3fec806911d01760e9c8034003803e000c043801f0032025c0118033013e00bc00786a1021a0a2401584ee80474754733910119fe0114011802c80673dd405d80331ede440c7b6402b8a06143c02a4019803e008401c9149010e00ac00c80e900f602ec01980468057003c03a802b000501d68ea80450046080a015c885024a265a006c02b001900be00f8075005e032c079801880eb00bc03a85ff010d01d6010802f006602ec04b80e900f6011e03a91c1200d00be01780f3019500be007801f0212011c05f8061000600bc14a8a9901ca07b2017c01f0196184c084804717860184401802f198a1bec37081f11fca020c1144047821201840238099019202d40848061001e007c01780cb01ea085c7ed8df9002e01d401584208133026410c809f81ea032a04cc10900c2011e0188209008e042400f91490196000c07a8ad30186023430080ab0a9603f409c4047808e007c2fc8097010d011e084806116a600dc007801f0f3d00de01883e307ba160449d40038072000c8a48087008e02ec01980cb01ea0424803802f223a00da023caa70073000c0108097010e1d74025802a80070084084800f003e032c07a80191fca02642fc80ab0d7a021c80b8413012e017c01c900d04ae011c011910904063cac8008eff0005006600f85ff010e025c074807b00ea403400c803912bd026600f8099012e021c3ae804b001902668a48600812f025c04c82c301ae405a04bc09f0066025c686409fa01a028468a40378176401c21a8433201e4efc2978036813302ec0538d14805700ac687809f200d00ae04c80a51a19009e0158027012e02ec68d402b9a3e40b40529034804f3484053902e8047005c883812b000e040c07a80cb002e009c08e802305b21b2a011c0170056008c3b180f50166009c42b412b8166009c09d804104e1015e850857100ad04a604080ee800b00144574127800a072a000c2130001048e002873e8243298c000411f800a275a08cc2b50001045e002858a821b00145734109a0f60002083c005223104160028f06820700149ce4101800a3a4207ec0051e6903ee257800081ef194c00040f58c7e0002079c63d000103c600289f081df00140bc40eb800a25d2073c005066d038e0028b1c81c3001455240df8cb20002065c65b000103160028a588187001455540c1800a2c9205fc005164d02e600085af132229dc03f838e816f00fc4c840b1807e2512056c0010b6a4c7a024c00500910276002833280ab01542a24091943607cc4e44089800e0182043cf29003e021c6898149193e391407880510f72031c92483a0810f3ca4043901f028a052c75286171c89021e1f3883d220e01e47228015016604d406140858002121432c80bf21f202a47914083814a3f8203ec2bf0df61b841148073803e01b2030c00f147228542e58980806f00042d78bbb006e28cc00085af17760a0c2d48bbe8083001417b403f800a05e401f8007142a1e2c6b3403f800a05e40dd800100fa0f142da85af008201840418073007e395a041c00502f2006c4288fec80fb001403081790a56070400f8087023612cc70a800701ee395a039c1f1012a01b486182be80c313e403080ad0001018e319800080c328240f8810f0b96421201fc00502f24ecc840871a80273d4c002c001000a19640008005002600fc43840138002018c08d8021000a007c03780131942391403082c3079638fc0508e4480df4f743478079220e38fc72280b7003200e41d18e4080cb3db41bb8ce300de02841e58f728027000400380630b5e37548a481ff0bfe0d540098b53115a) (ReplayFast.packedGroup 5 0x254005800d029e0294782400d8006000400f800f012a002c2e88579162207fc01e8015006e00a40a3400b85120242000c01f0006003c0ff80150ba617542bc86691622000418c810d00623e1a000c5791622174401e8015000201b40054001800234842c0801919f5002e2bc8b11001e07fc2e8803d002a0164035800b003200440828601001a00947c3400d801a416c0808017032e333c82780d30d850036006858100560c847ea400d9f360c847c9400b802a15e4013902f1efa17fc2c08feb1f5e0c847ec8fce800715e400f80410ba217542e9802f001600f400f80150c5e000c036802d1a62160467d8019001a3482016c04906320124036800f047200b4997917b160e0a3c2cb80330456079c0f88d4b133900b6024800f02964ecc38d87190e16417c1b78671009208e4087803303e2267409784bf00fd000e2e885d50ba600bc005803d003e003c11c85790072000c006802d0b0208c42cb814d0282346c0088cbc805b00b40a780a51e1d00b6678801123cd000e2e88579001e17542e9802f001600e40018581005900e68438fd92182306418880491bca251a016c05f007a007c11c801519f601ac05387290bfe3e6c184831f1f5e0044747802d0739000e2e885d50ba600bc005803d003e08e400a85790cd2000402c806b008e3eec0018123205e003618c8048801700f400f800f210e08e400680150af219a40468095008200e402c806d00d6011c7dd80030016186c0224047802a0064860902f00560c7c1844003807a08e400a866904623f540458233000617fc0158309032e0c7c073902e808b19a406480c702460854179902f0f720c6472c811301dd000e00780050c02000c2dc8f87032e056429d400b8b82109421781230016009a020c3a71a9a02f201ec01f2292448c3004039811a0254698403799ba160467340358102026c990403396564dec9d78225053206e402e4031811a0122017c2c1001100b60cd80668007014c90040018002000a015c121000500a616c800280330b4c001401581be000a008c2d50005003607a800880170e1400380610d36410404d8095141100260208002800b000c06f815a8007001c001800d01f6003c01080150022001401880db00a2046c98a9249080a15042fc8543088602bc072806500e2060434e803500d246e43358009001632940174005801a000c07d800f00220e140024011801a000c07d8021074e0e946a6802b019e0042002c003001a001407d8021002a003c042869b02923432002c005001a000c07d8021002a03d401488fd006200647ec82e101fe01442a085f90a86110c01a81112372170c30c80088033)) (q (ReplayFast.packedGroup 4 0x5c0008113146a2a4c0f582bf0dfa1d4c0664005800a000401089930d161072002c001000a00844db4005816e000c0008011004228d2001c01f01de13d401a4001801a001400080ef0006003c00380c109ea008c07280e30262007c0264003800203bc006800f01d6045408d800b003e04a41c280151ca900060018009000a0034003800f00260584000801b1776127c00e8b9e800308e4317800100320f140e180ad09ce02e2009c00f000e000c002800d01ca21444dd80010632034415d400382da00fc004800b00e6000a004c005001a004c044800f0016044c0048113002f37bc0114011801601b40014005801a00140448007001e2a5c00d80c10d3a044c14a807c800b003431780010022001400b800f063203c2002c0050022006618c80010c5e005e337883b0f890016007800d021a004400b80e1022603d40ff80010af2002c00c8015003e17e47128b11107a015c0024019802a3e3200bc0110002003410488a5001e031496b86ff0a19004e006806280230044006800f11cd003642480ef001a18bc000801303e20d32009c849001a000431786690162172c0089291004613ac0099062802303bc000862f0699003642480f9000e2852005c01f013500260788d671299000e0dd805a800300242bc8003003e0004588800f03fe) (q (ReplayFast.packedGroup 1 0xa7c53c803b08f9001e0038043000a000404d81130012008c15d92970df61bf432e877f0ea6119c303846b0ad90026089809b1bdd001e002809b0226) (ReplayFast.packedGroup 0 0xf800f0042000c000800716fa001450881f100da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31325 : (runProg 6 (evenMask 217) (s31325,get4 s31325 0) p31325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h102 h106 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31325 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R Z7737 u28 28),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R Z5132 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1936 38),(R Z6130 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7068 u80 80),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4351,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5279 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2213,Z6713,Z2213,Z2213⟩,⟨(R (R Z3260 u125 125) u128 128),Z7211,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4624,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5612 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6829 u28 28),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3572,(R Z7400 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z684,Z4995,Z684,Z684⟩,⟨(R u38 Z1729 38),(R Z5778 u106 106),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2632,Z6924,Z2632,Z2632⟩,⟨Z3782,Z7541,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4162 u84 84),(R Z7762 u28 28),(R u65 Z28 65)⟩,⟨Z976,(R (R Z5164 u84 84) u107 107),Z976,Z976⟩,⟨(R u7 Z1996 7),Z6350,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7088,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4478 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1207 u56 56),(R Z5434 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2256,(R Z6738 u28 28),Z2256,Z2256⟩,⟨Z3359,(R Z7250 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4670,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1578,Z5638,Z1578,Z1578⟩,⟨(R Z2448 u107 107),Z6852,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3620,(R (R Z7444 u28 28) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z716 7),(R Z5027 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u107 107),(R Z5809 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,Z6948,Z2665,Z2665⟩,⟨Z3858,(R Z7590 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4215 u106 106),Z7812,(R u65 Z62 65)⟩,⟨Z1082,Z5210,Z1082,Z1082⟩,⟨(R u120 Z2062 120),Z6430,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3055 121),(R Z7130 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4558 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z5467 u106 106),Z1341,Z1341⟩,⟨Z2310,Z6760,Z2310,Z2310⟩,⟨Z3451,Z7287,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z550 12),(R Z4908 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5678 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2485,Z6875,Z2485,Z2485⟩,⟨Z3679,(R Z7476 u80 80),Z3679,Z3679⟩⟩,⟨⟨Z774,(R Z5058 u84 84),Z774,Z774⟩,⟨(R Z1839 u52 52),Z5852,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6996 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3880,Z7623,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5248 u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2151,(R Z6550 u28 28),Z2151,Z2151⟩,⟨(R u126 Z3205 126),Z7162,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4590 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1381,Z5494,Z1381,Z1381⟩,⟨(R Z2346 u125 125),Z6795,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,Z7337,Z3512,Z3512⟩⟩,⟨⟨Z632,Z4953,Z632,Z632⟩,⟨(R u1 Z1675 1),(R (R Z5753 u106 106) u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6896,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3737,Z7513,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z853 65),(R Z5097 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1861 116),Z6002,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7043 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z4064,(R Z7690 u28 28),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4124 u84 84),(R Z7742 u28 28),(R u1 Z15 1)⟩,⟨Z926,(R (R (R Z5148 u84 84) u106 106) u107 107),Z926,Z926⟩,⟨(R u38 Z1945 38),Z6178,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R Z7072 u28 28) u80 80),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4422,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),Z5285,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,Z6718,Z2244,Z2244⟩,⟨Z3319,Z7220,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),Z4631,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5618 u107 107),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2406,Z6835,Z2406,Z2406⟩,⟨Z3589,(R Z7407 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z696,Z5001,Z696,Z696⟩,⟨(R Z1761 u102 102),(R Z5789 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2637 u52 52),Z6928,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3818,Z7553,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u84 84),Z7770,(R u65 Z32 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5170 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),Z6366,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z7096,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4489,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,Z5441,Z1222,Z1222⟩,⟨(R u12 Z2260 12),Z6742,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3382,(R Z7254 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z499 12),Z4687,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1588,Z5652,Z1588,Z1588⟩,⟨(R Z2453 u107 107),Z6859,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3649,(R (R Z7448 u28 28) u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),Z5031,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),Z5818,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6961 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3862,(R Z7594 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4220 u107 107),Z7829,(R u65 Z66 65)⟩,⟨Z1103,Z5216,Z1103,Z1103⟩,⟨(R u120 Z2076 120),Z6498,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3071,(R Z7136 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),(R Z4562 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5473 u107 107),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R Z2321 u61 61),Z6773,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3458,(R Z7298 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z557 12),(R Z4913 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1634,Z5685,Z1634,Z1634⟩,⟨(R (R Z2504 u80 80) u128 128),Z6884,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3696,(R Z7491 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z811,(R (R Z5064 u84 84) u107 107),Z811,Z811⟩,⟨Z1848,Z5954,Z1848,Z1848⟩,⟨(R (R u117 Z2771 117) u125 125),Z7009,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3885,Z7639,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨(R u7 Z1135 7),Z5252,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2161 u58 58),Z6602,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3211,Z7182,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z366 71),(R Z4595 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1388,Z5502,Z1388,Z1388⟩,⟨(R u62 Z2354 62),Z6800,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3524,(R Z7355 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z650 u93 93),Z4959,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5759 u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6901,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3754,Z7518,Z3754,Z3754⟩⟩,⟨⟨(R u26 Z866 26),(R (R Z5117 u84 84) u106 106),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1866,Z6018,Z1866,Z1866⟩,⟨(R u120 Z2859 120),Z7048,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R Z4083 u106 106),Z7699,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u84 84),(R Z7747 u28 28),(R u65 Z19 65)⟩,⟨Z943,(R (R Z5152 u84 84) u106 106),Z943,Z943⟩,⟨(R u7 Z1981 7),Z6218,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R Z7076 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u38 Z263 38),Z4445,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1184,Z5296,Z1184,Z1184⟩,⟨Z2248,Z6725,Z2248,Z2248⟩,⟨Z3327,Z7232,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z453 12),Z4649,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u126 Z1546 126),(R Z5624 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2425,(R Z6842 u28 28),Z2425,Z2425⟩,⟨Z3595,(R Z7417 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R Z702 u80 80),(R Z5015 u106 106),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1767,(R Z5795 u107 107),Z1767,Z1767⟩,⟨(R u116 Z2644 116),(R Z6935 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3825,Z7572,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4186 u84 84),Z7782,(R u1 Z36 1)⟩,⟨(R Z1046 u53 53),(R Z5176 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2019 71),Z6386,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z7102,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4495,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),Z5446,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6747,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3390,Z7267,Z3390,Z3390⟩⟩,⟨⟨Z531,Z4702,Z531,Z531⟩,⟨(R Z1600 u93 93),(R Z5666 u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2461,Z6865,Z2461,Z2461⟩,⟨Z3658,(R Z7455 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z5827,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6978,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3868,Z7605,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4228,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z5237 u106 106),Z1108,Z1108⟩,⟨(R u57 Z2089 57),Z6514,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7146,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4568 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,(R Z5479 u107 107),Z1370,Z1370⟩,⟨Z2326,(R (R Z6783 u28 28) u80 80),Z2326,Z2326⟩,⟨Z3498,(R Z7302 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4920 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5691,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2509 57),Z6888,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,Z7500,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z823 1),(R Z5068 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,(R Z5970 u80 80),Z1853,Z1853⟩,⟨Z2825,Z7022,Z2825,Z2825⟩,⟨Z3955,Z7661,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4336 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5268 u106 106) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z6638,Z2198,Z2198⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7192 u28 28) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z387,(R Z4599 u107 107),Z387,Z387⟩,⟨Z1392,Z5591,Z1392,Z1392⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6809,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3547,Z7364,Z3547,Z3547⟩⟩,⟨⟨Z654,(R Z4981 u106 106),Z654,Z654⟩,⟨(R u65 Z1701 65),(R Z5763 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2589 116),Z6911,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3760,(R Z7525 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u26 Z879 26),(R Z5121 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u117 Z1911 117),Z6070,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2865 117),Z7055,(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z4090,Z7708,Z4090,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4151 u84 84) u106 106),(R Z7751 u28 28),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R (R Z5158 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6326 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7082,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z285,Z4462,Z285,Z285⟩,⟨Z1199,Z5306,Z1199,Z1199⟩,⟨(R u12 Z2252 12),(R Z6733 u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3341,Z7243,Z3341,Z3341⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4655,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u29 Z1557 29),Z5630,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R Z6847 u28 28),Z2435,Z2435⟩,⟨Z3614,(R Z7436 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z707 7),(R Z5021 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R Z5801 u107 107),Z1787,Z1787⟩,⟨(R u116 Z2649 116),(R Z6940 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3837,Z7582,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4203,Z7799,(R u1 Z41 1)⟩,⟨Z1076,(R Z5182 u84 84),Z1076,Z1076⟩,⟨Z2030,Z6414,Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z7122,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4508,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5453,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6753,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3437,Z7278,Z3437,Z3437⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4730,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1604,(R Z5672 u107 107),Z1604,Z1604⟩,⟨(R Z2477 u64 64),Z6870,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3672,(R Z7469 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u12 Z764 12),Z5045,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1829,Z5841,Z1829,Z1829⟩,⟨(R u117 Z2757 117),(R Z6992 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3876,Z7613,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4234,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,Z5241,Z1119,Z1119⟩,⟨(R u121 Z2126 121),(R Z6534 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3117 116),Z7154,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4583 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨Z2339,(R Z6789 u80 80),Z2339,Z2339⟩,⟨Z3505,(R Z7322 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u29 Z609 29),(R Z4928 u107 107),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u1 Z1663 1),Z5697,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6892,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3718,Z7505,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z845 65),(R Z5090 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,Z5986,Z1857,Z1857⟩,⟨(R (R Z2849 u53 53) u56 56),Z7039,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z4054,Z7674,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4344,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5272 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z6678,Z2207,Z2207⟩,⟨Z3256,(R Z7199 u80 80),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z405 1),(R Z4615 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5597,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6813,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3566,Z7384,Z3566,Z3566⟩⟩,⟨⟨(R Z676 u30 30),Z4989,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u38 Z1717 38),(R Z5772 u106 106),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2613,Z6919,Z2613,Z2613⟩,⟨Z3775,(R Z7530 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z897,(R (R Z5128 u84 84) u106 106),Z897,Z897⟩,⟨(R u38 Z1927 38),Z6114,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7061,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z4096,Z7719,Z4096,Z4096⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4118,(R Z7738 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5133 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1937 38),Z6138,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2939 57),(R Z7069 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4362,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5280 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2214,Z6715,Z2214,Z2214⟩,⟨(R (R Z3261 u125 125) u128 128),Z7216,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4627,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u29 Z1461 29),(R Z5615 u106 106),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2401,Z6831,Z2401,Z2401⟩,⟨Z3574,(R (R Z7401 u28 28) u80 80),Z3574,Z3574⟩⟩,⟨⟨Z686,Z4996,Z686,Z686⟩,⟨Z1732,(R Z5781 u106 106),Z1732,Z1732⟩,⟨Z2633,Z6925,Z2633,Z2633⟩,⟨Z3783,Z7542,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4163 u84 84),(R Z7763 u28 28),(R u65 Z29 65)⟩,⟨Z982,(R Z5165 u84 84),Z982,Z982⟩,⟨(R u7 Z1997 7),Z6354,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7090,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4480 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1210,Z5435,Z1210,Z1210⟩,⟨(R u12 Z2257 12),Z6739,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3373,(R Z7251 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z493,Z4672,Z493,Z493⟩,⟨Z1584,Z5641,Z1584,Z1584⟩,⟨(R Z2449 u107 107),Z6856,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3627,(R (R Z7445 u28 28) u80 80),Z3627,Z3627⟩⟩,⟨⟨(R u7 Z719 7),(R Z5028 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,(R Z5810 u107 107),Z1814,Z1814⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6949 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3859,(R Z7591 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4216 u106 106),Z7814,(R u65 Z63 65)⟩,⟨Z1088,(R Z5212 u106 106),Z1088,Z1088⟩,⟨(R u120 Z2064 120),Z6434,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3057 121),(R Z7131 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4559 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R Z5468 u106 106),Z1358,Z1358⟩,⟨(R Z2316 u61 61),Z6761,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3452,(R Z7293 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z551 12),(R Z4909 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5679 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2491,Z6878,Z2491,Z2491⟩,⟨Z3689,(R Z7478 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u12 Z777 12),(R Z5060 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1844 u52 52),Z5856,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6997 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3881,Z7627,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4250,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5249 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2157 u58 58),(R Z6554 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3206 126),Z7163,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4591 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨(R Z2347 u125 125),(R Z6796 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,Z7342,Z3517,Z3517⟩⟩,⟨⟨(R Z646 u93 93),Z4954,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1680,(R (R Z5754 u106 106) u107 107),Z1680,Z1680⟩,⟨Z2560,Z6897,Z2560,Z2560⟩,⟨Z3738,Z7515,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z854 65),(R Z5100 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1862,Z6006,Z1862,Z1862⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7044,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,⟨Z4074,(R Z7691 u28 28),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4130 u84 84),(R Z7743 u28 28),(R u1 Z16 1)⟩,⟨Z938,(R (R Z5149 u84 84) u106 106),Z938,Z938⟩,⟨(R u38 Z1946 38),Z6182,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u121 Z2949 121),(R Z7073 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4430 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z5286,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z6719,Z2245,Z2245⟩,⟨Z3321,Z7221,Z3321,Z3321⟩⟩,⟨⟨Z440,Z4644,Z440,Z440⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z5619 u107 107),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2407,(R Z6839 u28 28),Z2407,Z2407⟩,⟨Z3591,(R Z7412 u80 80),Z3591,Z3591⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5012 u106 106) u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1762 u106 106),(R Z5790 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2640 116),(R Z6932 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3822,Z7557,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4182 u84 84),Z7776,(R u65 Z33 65)⟩,⟨Z1023,(R Z5171 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z6370,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),(R Z7097 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4490,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1223 120),Z5442,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u12 Z2261 12),Z6743,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3384,(R Z7256 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z500 12),Z4688,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1589,(R (R Z5663 u106 106) u107 107),Z1589,Z1589⟩,⟨Z2454,Z6862,Z2454,Z2454⟩,⟨Z3651,(R (R Z7449 u28 28) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),Z5034,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6965,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3863,(R Z7596 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4221,Z7845,(R u65 Z67 65)⟩,⟨Z1104,Z5217,Z1104,Z1104⟩,⟨(R Z2078 u102 102),Z6502,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7139,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4563 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5474 u107 107),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2322,(R Z6779 u80 80),Z2322,Z2322⟩,⟨Z3472,(R Z7299 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z559 12),(R Z4914 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1637,Z5686,Z1637,Z1637⟩,⟨(R (R Z2505 u80 80) u128 128),Z6885,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3707,Z7494,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z814 1),(R Z5065 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1849,Z5958,Z1849,Z1849⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7011,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3886,(R Z7646 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4330 u106 106),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1137 7),Z5253,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2162 u58 58),Z6610,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3231,(R Z7188 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z367 71),(R Z4596 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1389,Z5508,Z1389,Z1389⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6801,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3531,(R Z7356 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z651 u93 93),Z4960,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),(R (R Z5760 u106 106) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6904,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3756,(R Z7522 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5118 u84 84) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u120 Z2860 120),Z7049,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R Z4084 u106 106),Z7701,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4143 u84 84),(R Z7748 u28 28),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R (R Z5155 u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1984 7),Z6270,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z7077 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u38 Z266 38),Z4446,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1187,Z5298,Z1187,Z1187⟩,⟨(R u12 Z2249 12),Z6727,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3333,Z7235,Z3333,Z3333⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4650,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5625,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2429,(R Z6843 u28 28),Z2429,Z2429⟩,⟨Z3596,(R Z7419 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z703,(R Z5016 u106 106),Z703,Z703⟩,⟨Z1770,(R Z5796 u107 107),Z1770,Z1770⟩,⟨(R u116 Z2645 116),(R Z6937 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3830,Z7574,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4187 u84 84),Z7784,(R u1 Z38 1)⟩,⟨(R u117 Z1053 117),(R Z5177 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2021 71),Z6390,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z7103,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4505,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),Z5447,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6749 u80 80),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3425,Z7268,Z3425,Z3425⟩⟩,⟨⟨(R Z540 u76 76),Z4703,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1601 u93 93),(R Z5667 u106 106),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2463,Z6866,Z2463,Z2463⟩,⟨Z3663,(R Z7457 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z748 71),Z5040,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,Z5831,Z1823,Z1823⟩,⟨(R u116 Z2706 116),(R Z6982 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3873,Z7606,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4229,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1113,(R Z5238 u107 107),Z1113,Z1113⟩,⟨(R u57 Z2095 57),Z6518,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3105 116),Z7147,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4570 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R Z5480 u107 107),Z1372,Z1372⟩,⟨Z2332,(R Z6786 u80 80),Z2332,Z2332⟩,⟨Z3500,(R Z7303 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4922,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5692,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2521 57),Z6889,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3713,Z7501,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z827 1),(R Z5071 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1854 116),Z5974,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2842,Z7023,Z2842,Z2842⟩,⟨Z3971,Z7662,Z3971,Z3971⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4338,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1145 7),(R Z5269 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z6642,Z2200,Z2200⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7195 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z5592,Z1393,Z1393⟩,⟨(R u62 Z2364 62),Z6810,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3550,Z7372,Z3550,Z3550⟩⟩,⟨⟨Z657,(R Z4982 u107 107),Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z5766 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2590 116),Z6912,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3762,(R Z7526 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u26 Z882 26),(R Z5122 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u117 Z1914 117),Z6082,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2866 117),Z7056,(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z4091,Z7713,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4154 u84 84) u107 107),(R Z7753 u28 28),(R u65 Z25 65)⟩,⟨Z969,(R (R Z5159 u84 84) u107 107),Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z6330 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7084,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,Z4466,Z287,Z287⟩,⟨Z1203,Z5312,Z1203,Z1203⟩,⟨Z2253,Z6734,Z2253,Z2253⟩,⟨Z3351,Z7244,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4666,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1560,Z5631,Z1560,Z1560⟩,⟨Z2437,Z6849,Z2437,Z2437⟩,⟨Z3615,(R Z7438 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z710 7),(R Z5022 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,(R Z5802 u107 107),Z1788,Z1788⟩,⟨Z2651,(R Z6941 u80 80),Z2651,Z2651⟩,⟨Z3840,Z7584,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4206,Z7802,(R u1 Z42 1)⟩,⟨Z1077,(R Z5185 u84 84),Z1077,Z1077⟩,⟨(R u38 Z2041 38),Z6418,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z3045 121),Z7124,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4554 u106 106) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5464 u106 106) u107 107),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6754 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3443,Z7280,Z3443,Z3443⟩⟩,⟨⟨(R Z545 u107 107),Z4732,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1605 u93 93),(R Z5673 u107 107),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2479 u64 64),Z6871,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3674,(R Z7470 u80 80),Z3674,Z3674⟩⟩,⟨⟨(R u12 Z770 12),Z5046,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1831,Z5842,Z1831,Z1831⟩,⟨(R u117 Z2758 117),(R Z6993 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3877,Z7614,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4235,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u118 118),Z5242,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6538 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u128 128),Z7155,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4584 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1377,Z5488,Z1377,Z1377⟩,⟨(R Z2342 u125 125),(R Z6790 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,Z7326,Z3506,Z3506⟩⟩,⟨⟨(R u29 Z615 29),Z4930,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u1 Z1666 1),Z5700,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6893,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3721,Z7506,Z3721,Z3721⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5092 u84 84) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1858 116),(R Z5990 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2850 u56 56),Z7040,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z4055,Z7675,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4346,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R Z5275 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2209,Z6686,Z2209,Z2209⟩,⟨Z3257,Z7202,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z415 65),(R Z4618 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5608 u106 106) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2377 126),Z6814,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3568,Z7385,Z3568,Z3568⟩⟩,⟨⟨(R Z677 u30 30),Z4990,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u38 Z1723 38),(R Z5773 u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2625,Z6920,Z2625,Z2625⟩,⟨Z3776,Z7533,Z3776,Z3776⟩⟩,⟨⟨Z909,(R (R Z5129 u84 84) u107 107),Z909,Z909⟩,⟨(R u38 Z1928 38),Z6118,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7062,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z4100,(R Z7733 u28 28),Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4120,(R Z7740 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5136 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1940 38),Z6154,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z2940 57),(R Z7070 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4364,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5283 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R Z6716 u80 80),Z2242,Z2242⟩,⟨Z3317,(R Z7217 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),Z4628,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5616 u106 106),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2402,Z6832,Z2402,Z2402⟩,⟨Z3575,(R Z7404 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z687,Z4997,Z687,Z687⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5782 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2634 u52 52),Z6926,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3784,Z7547,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4166 u84 84),(R Z7765 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5166 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2007 71),Z6358,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7091,Z3018,Z3018⟩⟩,⟨⟨(R Z297 u102 102),Z4486,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u120 Z1212 120),Z5437,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u12 Z2258 12),Z6740,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3375,(R Z7252 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z496 12),Z4675,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1585,Z5642,Z1585,Z1585⟩,⟨(R Z2450 u107 107),Z6857,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3642,(R (R Z7446 u28 28) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),Z5029,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1815 u107 107),(R Z5816 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 Z2694 116),Z6951,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3860,(R Z7592 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4218 u107 107),Z7823,(R u65 Z64 65)⟩,⟨Z1095,(R Z5213 u107 107),Z1095,Z1095⟩,⟨(R u120 Z2073 120),Z6438,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3059 121),(R Z7132 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4560 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1361,(R Z5471 u106 106),Z1361,Z1361⟩,⟨(R Z2318 u61 61),(R Z6764 u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3454,(R Z7294 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4911 u84 84) u106 106),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5681,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u128 128),Z6880,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3691,(R Z7479 u80 80),Z3691,Z3691⟩⟩,⟨⟨Z778,(R Z5061 u84 84),Z778,Z778⟩,⟨Z1846,Z5862,Z1846,Z1846⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7001,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3882,(R Z7633 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4251,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,Z5250,Z1129,Z1129⟩,⟨(R Z2159 u58 58),(R Z6566 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3209 126),Z7167,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4592 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,Z5498,Z1386,Z1386⟩,⟨Z2348,Z6798,Z2348,Z2348⟩,⟨Z3519,Z7347,Z3519,Z3519⟩⟩,⟨⟨Z647,(R Z4956 u106 106),Z647,Z647⟩,⟨(R u65 Z1689 65),(R (R Z5755 u106 106) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2570,Z6898,Z2570,Z2570⟩,⟨Z3739,Z7516,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z856 65),(R Z5101 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1863 116),Z6010,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7046,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,⟨Z4076,(R Z7693 u28 28),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4138 u84 84),(R Z7744 u28 28),(R u1 Z17 1)⟩,⟨Z940,(R (R Z5150 u84 84) u106 106),Z940,Z940⟩,⟨(R u38 Z1949 38),(R Z6194 u28 28),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2951 121),(R Z7074 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4432 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2246 12),Z6720,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3325,Z7222,Z3325,Z3325⟩⟩,⟨⟨(R u26 Z450 26),Z4646,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u126 Z1541 126),(R Z5620 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2409,(R Z6840 u28 28),Z2409,Z2409⟩,⟨Z3593,(R (R Z7413 u28 28) u80 80),Z3593,Z3593⟩⟩,⟨⟨(R Z700 u80 80),(R Z5013 u106 106),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5791 u107 107),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 Z2642 116),(R Z6933 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3823,Z7563,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4183 u84 84),Z7777,(R u65 Z34 65)⟩,⟨(R u29 Z1025 29),(R Z5172 u84 84),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u71 Z2016 71),Z6374,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z7099,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4492,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),(R Z5444 u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u12 Z2262 12),Z6744,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3385,Z7259,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z503 12),Z4689,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1597,(R Z5664 u106 106),Z1597,Z1597⟩,⟨Z2458,Z6863,Z2458,Z2458⟩,⟨Z3653,(R (R Z7450 u28 28) u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z742 71),Z5035,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z5823,Z1819,Z1819⟩,⟨(R u116 Z2700 116),(R Z6972 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3864,Z7599,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5221,Z1105,Z1105⟩,⟨Z2083,Z6506,Z2083,Z2083⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7141,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4564 u106 106),Z334,Z334⟩,⟨Z1368,(R Z5475 u107 107),Z1368,Z1368⟩,⟨Z2323,(R Z6780 u80 80),Z2323,Z2323⟩,⟨Z3489,(R Z7300 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z561 12),(R Z4915 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1643,Z5687,Z1643,Z1643⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6886 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3708,Z7495,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z817 1),(R Z5066 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1850 116),Z5962,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u62 Z2790 62),Z7012,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z3903 u84 84),Z7654,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4332 u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1139 7),Z5256,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z6614,Z2194,Z2194⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7189 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4597 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,(R Z5588 u106 106),Z1390,Z1390⟩,⟨(R u62 Z2358 62),Z6802,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3545,(R Z7357 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z652,Z4961,Z652,Z652⟩,⟨(R u65 Z1698 65),(R Z5761 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),Z6906,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3758,(R Z7523 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z877,(R Z5119 u84 84),Z877,Z877⟩,⟨(R Z1897 u53 53),Z6046,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2862 117),Z7050,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨(R Z4086 u107 107),Z7705,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4144 u84 84),(R Z7749 u28 28),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R Z5156 u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),(R Z6294 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z7078 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u38 Z267 38),Z4450,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1193,Z5301,Z1193,Z1193⟩,⟨Z2250,Z6731,Z2250,Z2250⟩,⟨Z3337,Z7240,Z3337,Z3337⟩⟩,⟨⟨(R u26 Z459 26),Z4652,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1553,Z5626,Z1553,Z1553⟩,⟨Z2430,(R Z6844 u28 28),Z2430,Z2430⟩,⟨Z3610,(R Z7420 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R Z704 u80 80),(R Z5019 u106 106),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1773,(R Z5797 u107 107),Z1773,Z1773⟩,⟨(R u116 Z2646 116),(R Z6938 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3833,(R Z7578 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4194,Z7787,(R u1 Z39 1)⟩,⟨(R u117 Z1056 117),(R Z5178 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2022 71),Z6406,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z7112,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4506,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),Z5448,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6750,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3427,Z7273,Z3427,Z3427⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4706,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1602 u93 93),(R Z5670 u106 106),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2472,Z6868,Z2472,Z2472⟩,⟨Z3670,(R Z7462 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z749 71),Z5041,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,Z5837,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6986,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3874,Z7607,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z87,Z4230,Z87,Z87⟩,⟨Z1114,Z5239,Z1114,Z1114⟩,⟨(R u57 Z2097 57),Z6522,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u116 Z3106 116),Z7148,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4571 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,Z5481,Z1373,Z1373⟩,⟨Z2334,(R Z6787 u80 80),Z2334,Z2334⟩,⟨Z3501,Z7314,Z3501,Z3501⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4925,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5693,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2530 u53 53),Z6890,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3715,(R Z7502 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z840 65),(R Z5072 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1855,Z5978,Z1855,Z1855⟩,⟨Z2843,Z7037,Z2843,Z2843⟩,⟨(R Z4050 u84 84),Z7669,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4340,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),(R Z5270 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2202,Z6658,Z2202,Z2202⟩,⟨Z3254,(R Z7196 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z398 1),(R Z4603 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,Z5593,Z1427,Z1427⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6811,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3563,Z7377,Z3563,Z3563⟩⟩,⟨⟨Z663,Z4985,Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z5768 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2602 116),Z6913,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3763,(R Z7527 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u26 Z884 26),(R Z5125 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1919 u102 102),Z6102,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2868,Z7059,Z2868,Z2868⟩,⟨Z4092,Z7714,Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4155 u84 84) u107 107),(R Z7754 u28 28),(R u65 Z26 65)⟩,⟨Z971,(R (R Z5160 u84 84) u107 107),Z971,Z971⟩,⟨(R u7 Z1993 7),(R Z6334 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z7085 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,(R Z4474 u106 106),Z290,Z290⟩,⟨(R Z1205 u56 56),Z5431,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2254,Z6735,Z2254,Z2254⟩,⟨Z3353,(R Z7248 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4667,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u29 Z1566 29),Z5632,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2441,Z6850,Z2441,Z2441⟩,⟨Z3616,(R Z7439 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z713 7),(R Z5023 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1790,(R Z5805 u107 107),Z1790,Z1790⟩,⟨Z2656,(R Z6942 u80 80),Z2656,Z2656⟩,⟨Z3841,(R Z7588 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4208,Z7804,(R u1 Z43 1)⟩,⟨Z1079,(R Z5192 u84 84),Z1079,Z1079⟩,⟨(R u38 Z2045 38),Z6422,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u121 Z3046 121),(R Z7128 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4555 u106 106) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5465 u106 106),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2295,Z6757,Z2295,Z2295⟩,⟨Z3446,Z7282,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z547 12),(R Z4904 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1606,(R Z5674 u107 107),Z1606,Z1606⟩,⟨(R Z2480 u64 64),Z6873,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3675,(R Z7471 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u12 Z771 12),Z5050,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1833,Z5845,Z1833,Z1833⟩,⟨(R u117 Z2761 117),(R Z6994 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3878,Z7618,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4236,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u118 118),Z5245,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6542 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u62 Z3191 62),Z7158,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4586 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,Z5489,Z1378,Z1378⟩,⟨(R Z2344 u125 125),Z6793,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3508,(R Z7333 u28 28),Z3508,Z3508⟩⟩,⟨⟨Z621,Z4931,Z621,Z621⟩,⟨(R u1 Z1672 1),Z5701,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6894,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3733,Z7508,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z849 65),(R Z5095 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1859,Z5994,Z1859,Z1859⟩,⟨(R Z2851 u53 53),Z7041,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z4056,(R Z7688 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z194,Z4348,Z194,Z194⟩,⟨(R u71 Z1161 71),(R Z5276 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,Z6690,Z2210,Z2210⟩,⟨(R (R Z3258 u125 125) u128 128),Z7204,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4620 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5610 u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2384 126),Z6818,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3569,Z7387,Z3569,Z3569⟩⟩,⟨⟨(R Z678 u30 30),(R Z4992 u106 106),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u38 Z1724 38),(R Z5774 u106 106),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2626,(R Z6922 u28 28),Z2626,Z2626⟩,⟨Z3778,Z7535,Z3778,Z3778⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5130 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1930 38),Z6122,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 Z2914 120),Z7063,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z4103,(R Z7734 u28 28),Z4103,Z4103⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4122 u84 84),(R Z7741 u28 28),(R u1 Z13 1)⟩,⟨Z917,(R Z5137 u84 84),Z917,Z917⟩,⟨(R u38 Z1943 38),(R Z6174 u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u57 Z2945 57),(R Z7071 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4366,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5284 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,Z6717,Z2243,Z2243⟩,⟨Z3318,Z7219,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),Z4630,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5617 u107 107),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2404,Z6833,Z2404,Z2404⟩,⟨Z3579,(R Z7405 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z695,Z5000,Z695,Z695⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5788 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2635 u52 52),Z6927,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3789,Z7548,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4168 u84 84),(R Z7767 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5167 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R Z6362 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),Z7094,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4488,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u120 Z1217 120),Z5438,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2259,Z6741,Z2259,Z2259⟩,⟨Z3378,(R Z7253 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z497 12),Z4686,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1586,Z5646,Z1586,Z1586⟩,⟨(R Z2452 u107 107),Z6858,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3645,(R (R Z7447 u28 28) u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z722 7),Z5030,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1816 u107 107),Z5817,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 Z2695 116),Z6955,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3861,(R Z7593 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4219 u107 107),Z7827,(R u65 Z65 65)⟩,⟨(R Z1102 u30 30),Z5214,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2075 120),(R Z6494 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3069 u107 107),(R Z7133 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4561 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5472 u106 106),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R Z2320 u61 61),(R Z6769 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3456,(R Z7295 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4912 u84 84) u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1633,Z5682,Z1633,Z1633⟩,⟨(R (R Z2503 u80 80) u128 128),Z6882,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3694,(R Z7483 u80 80),Z3694,Z3694⟩⟩,⟨⟨Z782,(R (R Z5063 u84 84) u106 106),Z782,Z782⟩,⟨(R u116 Z1847 116),Z5868,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7003,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3883,Z7637,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),Z5251,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2160 u58 58),Z6586,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7173 u80 80),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4594 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1387,Z5501,Z1387,Z1387⟩,⟨(R u62 Z2351 62),Z6799,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3521,(R Z7354 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z649 u93 93),(R Z4957 u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1692 65),(R (R Z5756 u106 106) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6900,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3741,Z7517,Z3741,Z3741⟩⟩,⟨⟨Z864,(R Z5115 u84 84),Z864,Z864⟩,⟨(R u116 Z1864 116),Z6014,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 Z2856 120),Z7047,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R Z4082 u106 106),(R Z7696 u28 28),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4139 u84 84),(R Z7745 u28 28),(R u1 Z18 1)⟩,⟨Z942,(R (R Z5151 u84 84) u106 106),Z942,Z942⟩,⟨Z1977,Z6210,Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z7075 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z247,(R Z4434 u107 107),Z247,Z247⟩,⟨Z1182,Z5292,Z1182,Z1182⟩,⟨Z2247,(R Z6721 u28 28),Z2247,Z2247⟩,⟨Z3326,Z7223,Z3326,Z3326⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4648,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u126 Z1542 126),(R Z5623 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2413,(R Z6841 u28 28),Z2413,Z2413⟩,⟨Z3594,(R Z7416 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R Z701 u80 80),(R Z5014 u106 106),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5794 u107 107),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u116 Z2643 116),(R Z6934 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3824,(R Z7568 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z35,(R Z4184 u84 84),Z7778,Z35⟩,⟨(R u29 Z1028 29),(R Z5173 u84 84),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u71 Z2018 71),Z6382,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z7101,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4494,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1228 120),(R Z5445 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2285,Z6745,Z2285,Z2285⟩,⟨Z3388,Z7266,Z3388,Z3388⟩⟩,⟨⟨Z519,Z4690,Z519,Z519⟩,⟨Z1598,(R Z5665 u106 106),Z1598,Z1598⟩,⟨Z2459,Z6864,Z2459,Z2459⟩,⟨Z3656,(R (R Z7452 u28 28) u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z745 71),Z5036,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,Z5826,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6976,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3866,Z7601,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4227,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z5235,Z1107,Z1107⟩,⟨(R u57 Z2086 57),Z6510,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7145,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4567 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R Z5476 u107 107),Z1369,Z1369⟩,⟨Z2325,(R Z6782 u80 80),Z2325,Z2325⟩,⟨Z3495,(R Z7301 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u12 Z564 12),(R Z4919 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1654 u128 128),Z5688,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2507,Z6887,Z2507,Z2507⟩,⟨Z3710,Z7497,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z821 1),(R Z5067 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u116 Z1852 116),Z5966,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7018,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨(R Z3939 u107 107),Z7656,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨Z164,(R Z4334 u107 107),Z164,Z164⟩,⟨(R u7 Z1141 7),Z5257,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z6634,Z2196,Z2196⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7191 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4598 u107 107),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1391,(R Z5589 u107 107),Z1391,Z1391⟩,⟨(R u62 Z2360 62),(R Z6808 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3546,(R Z7359 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z653,Z4965,Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z5762 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6909,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3759,(R Z7524 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u26 Z878 26),(R Z5120 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u117 Z1909 117),(R Z6062 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2863 117),Z7054,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨(R Z4088 u107 107),Z7706,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4150 u84 84) u106 106),(R Z7750 u28 28),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z5157 u84 84) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1987 7),(R (R Z6310 u28 28) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z7079 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z268,Z4451,Z268,Z268⟩,⟨Z1196,Z5302,Z1196,Z1196⟩,⟨(R u12 Z2251 12),Z6732,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3339,Z7242,Z3339,Z3339⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4654,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u29 Z1554 29),Z5627,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2431,(R Z6845 u28 28),Z2431,Z2431⟩,⟨Z3613,(R Z7428 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z705,(R Z5020 u106 106),Z705,Z705⟩,⟨Z1779,(R Z5800 u107 107),Z1779,Z1779⟩,⟨(R u116 Z2647 116),(R Z6939 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3835,Z7581,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4196,Z7798,(R u1 Z40 1)⟩,⟨(R Z1070 u93 93),(R Z5181 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2023 71),(R Z6410 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z7118 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4507,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5452,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6751,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3433,Z7274,Z3433,Z3433⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4707,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1603 u93 93),(R Z5671 u106 106),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2475 u64 64),Z6869,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3671,(R Z7464 u80 80),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z751 71),Z5042,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z5838,Z1827,Z1827⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6988,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3875,Z7608,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z88,Z4232,Z88,Z88⟩,⟨Z1116,Z5240,Z1116,Z1116⟩,⟨(R u57 Z2099 57),Z6530,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3107,Z7153,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z339 7),(R Z4582 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1374,Z5482,Z1374,Z1374⟩,⟨Z2336,(R Z6788 u80 80),Z2336,Z2336⟩,⟨Z3503,Z7320,Z3503,Z3503⟩⟩,⟨⟨Z599,(R Z4927 u106 106),Z599,Z599⟩,⟨(R (R Z1658 u80 80) u128 128),Z5696,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6891 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3716,Z7503,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z843 65),(R Z5089 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1856 116),Z5982,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7038 u80 80),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨(R Z4052 u84 84),Z7673,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4342,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5271 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,Z6674,Z2204,Z2204⟩,⟨Z3255,(R Z7198 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z402 1),(R Z4614 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5596,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2367 62),Z6812,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3564,Z7383,Z3564,Z3564⟩⟩,⟨⟨(R Z675 u30 30),Z4986,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1712,(R Z5769 u106 106),Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z6918,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3774,(R Z7528 u28 28),Z3774,Z3774⟩⟩,⟨⟨Z887,(R Z5126 u84 84),Z887,Z887⟩,⟨(R u38 Z1925 38),(R Z6110 u80 80),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2869,Z7060,Z2869,Z2869⟩,⟨Z4095,Z7718,Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4158 u84 84),(R Z7759 u28 28),(R u65 Z27 65)⟩,⟨Z973,(R (R Z5163 u84 84) u107 107),Z973,Z973⟩,⟨(R u7 Z1995 7),(R Z6338 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7087,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z294,(R Z4476 u106 106),Z294,Z294⟩,⟨(R Z1206 u56 56),(R Z5433 u106 106),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u12 Z2255 12),Z6737,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3357,(R Z7249 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4668,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u29 Z1569 29),Z5636,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2443,Z6851,Z2443,Z2443⟩,⟨Z3619,(R Z7440 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z714 7),(R Z5024 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,(R Z5806 u107 107),Z1791,Z1791⟩,⟨Z2658,Z6946,Z2658,Z2658⟩,⟨Z3854,(R Z7589 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4214 u106 106),Z7808,(R u1 Z45 1)⟩,⟨Z1080,Z5209,Z1080,Z1080⟩,⟨(R Z2055 u56 56),Z6426,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3048 121),(R Z7129 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4556 u106 106) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5466 u106 106),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2308,Z6758,Z2308,Z2308⟩,⟨Z3449,Z7283,Z3449,Z3449⟩⟩,⟨⟨(R u12 Z548 12),(R Z4906 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1614,(R Z5675 u107 107),Z1614,Z1614⟩,⟨Z2482,Z6874,Z2482,Z2482⟩,⟨Z3677,(R Z7474 u80 80),Z3677,Z3677⟩⟩,⟨⟨Z773,Z5056,Z773,Z773⟩,⟨Z1836,Z5846,Z1836,Z1836⟩,⟨(R u117 Z2764 117),(R Z6995 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3879,Z7619,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u118 118),Z5246,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2145,(R Z6546 u28 28),Z2145,Z2145⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7160,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4588 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1379,Z5492,Z1379,Z1379⟩,⟨(R Z2345 u125 125),Z6794,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3509,Z7336,Z3509,Z3509⟩⟩,⟨⟨Z629,Z4935,Z629,Z629⟩,⟨(R u1 Z1674 1),Z5707,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6895,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3735,(R Z7512 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z851 65),(R Z5096 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1860 116),Z5998,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7042,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z4062,(R Z7689 u28 28),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4350,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5277 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2212,Z6698,Z2212,Z2212⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7205 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4623,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5611 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2390 126),Z6823,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3570,(R Z7398 u80 80),Z3570,Z3570⟩⟩,⟨⟨Z683,(R Z4993 u107 107),Z683,Z683⟩,⟨Z1726,(R Z5777 u106 106),Z1726,Z1726⟩,⟨Z2629,Z6923,Z2629,Z2629⟩,⟨Z3780,Z7539,Z3780,Z3780⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5131 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1931 38),Z6126,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7064,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z4115,(R Z7736 u28 28),Z4115,Z4115⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31325 ok31325)
