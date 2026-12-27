import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s29348 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 954863185621057590) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 1116987273641803820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396644407632502259728) (lf 6272631650169745866760) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941693) (lf 7231979457584931782704) (lf 1941693) (lf 1941693))) (node (node (lf 1400971) (lf 1117018059967332363) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 8412724209487914467392) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 7231790286609372577804) (lf 66526963769369) (lf 66526963769369)) (lf 3309863)) (node (node (lf 5704425491) (lf 125351037157400) (lf 5704425491) (lf 5704425491)) (node (lf 4362592311) (lf 1144037459110920278) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 6494019607249497178132) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 6375596055) (lf 1116978477548617756) (lf 6375596055) (lf 6375596055)) (node (lf 56630687883331) (lf 1103496269055787046) (lf 56630687883331) (lf 56630687883331)) (node (lf 140203773452495) (lf 8781415875692177211418) (lf 140203773452495) (lf 140203773452495)) (lf 100064886702104))) (node (node (node (lf 1335435) (lf 1035933474257109003) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 100062672257078) (lf 1417261) (lf 1417261)) (node (lf 12544200349672429731908) (lf 6494019600652427411464) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3195139) (lf 909834889216999492) (lf 3195139) (lf 3195139))) (node (node (lf 1187979) (lf 1035913683047514136) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 1008922871206674504) (lf 12282388643) (lf 12282388643)) (node (lf 14966939803) (lf 6125057699778824273932) (lf 14966939803) (lf 14966939803)) (lf 3473717)) (node (node (lf 84022336846697872777953286) (lf 136347495776280) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1144019871287591070) (lf 9150621011627589025888) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 125909316706469) (lf 7453367392674450538516) (lf 125909316706469) (lf 125909316706469)) (lf 3359083)) (node (node (lf 15100780689) (lf 819749695013699628) (lf 15100780689) (lf 15100780689)) (node (lf 48933703852101) (lf 1103496271069052996) (lf 48933703852101) (lf 48933703852101)) (node (lf 203417570787410) (lf 891813892295540772) (lf 203417570787410) (lf 203417570787410)) (lf 9329000472))) (node (node (node (lf 13221568645) (lf 136348770959432) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577771) (lf 8412724203990356328502) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834291348) (lf 1071957875511640072) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301))) (node (node (lf 1140957193) (lf 954863182198259736) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 1144037459110920264) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 882806691430170636) (lf 15101305045) (lf 15101305045)) (lf 3440961)) (node (node (lf 2080612379) (lf 8412535038512355262492) (lf 2080612379) (lf 2080612379)) (node (lf 869299194305118384) (lf 1103464381204840456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577781959) (lf 6494001593950499291158) (lf 16577781959) (lf 16577781959)) (lf 3252619)) (node (node (lf 12013838499) (lf 9150449846254446313516) (lf 12013838499) (lf 12013838499)) (node (lf 6241787917) (lf 7453115184498247565320) (lf 6241787917) (lf 6241787917)) (node (lf 8523817079) (lf 828759099599880230) (lf 8523817079) (lf 8523817079)) (lf 85770967367708))) (node (node (node (lf 1122313) (lf 126452897726550) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 105560230395968) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 8191246156226359771144) (lf 66526426882133) (lf 66526426882133)) (lf 3293463)) (node (node (lf 1204243) (lf 116553870278680) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 1144030862041071700) (lf 12886417590) (lf 12886417590)) (node (lf 12986944728738600517712) (lf 8191029990041315360788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440973)) (node (node (lf 86322065875085) (lf 1026906483658915868) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734143692867) (lf 134702523645972) (lf 46734143692867) (lf 46734143692867)) (node (lf 893035) (lf 1071957876451164182) (lf 893035) (lf 893035)) (lf 3539325)) (node (node (lf 94569074278532) (lf 1008900880974135340) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 5682272789415183171592) (lf 7449731143) (lf 7449731143)) (node (lf 1144050661371723958) (lf 7969885243834116915238) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 954857688331354156)))) (node (node (node (node (lf 548883) (lf 1008906381149601846) (lf 548883) (lf 548883)) (node (lf 3288637449) (lf 7822284278442500816950) (lf 3288637449) (lf 3288637449)) (node (lf 1728595) (lf 7305649318299359805448) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 8191210149419573297200) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3020136461) (lf 1117019159478976523) (lf 3020136461) (lf 3020136461)) (node (lf 3288719405) (lf 9371954901322555981888) (lf 3288719405) (lf 3288719405)) (node (lf 103972048137830297584074776) (lf 7969660049559096819724) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3457321)) (node (node (lf 5704491029) (lf 139646433148952) (lf 5704491029) (lf 5704491029)) (node (lf 4228309039) (lf 1144039658134208598) (lf 4228309039) (lf 4228309039)) (node (lf 15369789635) (lf 7010555462912068419604) (lf 15369789635) (lf 15369789635)) (lf 3490145)) (node (node (lf 1564831) (lf 1008892085552283676) (lf 1564831) (lf 1564831)) (node (lf 98531217821735768159698950) (lf 1103489672254357546) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960209) (lf 7305658340891777351716) (lf 16040960209) (lf 16040960209)) (lf 116557292929048))) (node (node (node (lf 1597603) (lf 116557292929096) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 8265096208204882935862) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200349672429617172) (lf 7969759126551875895304) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3350935) (lf 1071964475802632260) (lf 3350935) (lf 3350935))) (node (node (lf 1695889) (lf 819749693805658136) (lf 1695889) (lf 1695889)) (node (lf 2523156) (lf 1117009263874179144) (lf 2523156) (lf 2523156)) (node (lf 122060556288154) (lf 7010501415318493364236) (lf 122060556288154) (lf 122060556288154)) (lf 3408183)) (node (node (lf 86871553228934) (lf 774704902646890524) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926223028272) (lf 9372063005305799114848) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 7969885233938512265236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539307)) (node (node (lf 123155906789520) (lf 8412535047308448284716) (lf 123155906789520) (lf 123155906789520)) (node (lf 12101460473106039095364) (lf 1103500669249847366) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2007219) (lf 999900283352629284) (lf 2007219) (lf 2007219)) (lf 139647305891864))) (node (node (node (lf 11074183301) (lf 1008922874092453972) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 1026920777712959542) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 7969849198544423469064) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 7969885257028256448574) (lf 3211535) (lf 3211535))) (node (node (lf 5435957257) (lf 1035927976698888216) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 1144039658134208584) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701911) (lf 972878683977744396) (lf 69825498701911) (lf 69825498701911)) (lf 3162439)) (node (node (lf 10671595675) (lf 864776895194464284) (lf 10671595675) (lf 10671595675)) (node (lf 6644342851) (lf 134702523547656) (lf 6644342851) (lf 6644342851)) (node (lf 1892581) (lf 7674593214670058078230) (lf 1892581) (lf 1892581)) (lf 3449251)) (node (node (lf 15235080355) (lf 1026915279751938092) (lf 15235080355) (lf 15235080355)) (node (lf 12249052440094292082700) (lf 6051198663690790535176) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8523800679) (lf 882806693175001126) (lf 8523800679) (lf 8523800679)) (lf 1008892087766876188))) (node (node (node (lf 79174032212100) (lf 136347495612427) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243499) (lf 8265096213702441074752) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 8191291192222633558024) (lf 53332287348761) (lf 53332287348761)) (lf 3490073)) (node (node (lf 1812127763) (lf 126450682888216) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 9150593983432754987092) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401323098192) (lf 828752501322055700) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3244369)) (node (node (lf 10537312397) (lf 1144000075715379228) (lf 10537312397) (lf 10537312397)) (node (lf 55531042054213) (lf 1103489670912180246) (lf 55531042054213) (lf 55531042054213)) (node (lf 892973) (lf 7674755344256643710998) (lf 892973) (lf 892973)) (lf 3441023)) (node (node (lf 1026915284114751620) (lf 1144008871808516140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966989007) (lf 6493929528659879837704) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161176) (lf 7305703380186586021930) (lf 206716307161176) (lf 206716307161176)) (lf 1008900880973791243)))) (node (node (node (node (lf 1138821) (lf 1035927976698888203) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 864791191127326774) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 8781388844198808289288) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884026638398) (lf 7969885249331675054128) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 702640716170477700) (lf 139647305891946) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 106114751783085) (lf 9371972915721065496640) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007636) (lf 6124994649384040972300) (lf 136354476007636) (lf 136354476007636)) (lf 3375405)) (node (node (lf 85771907383428) (lf 1144037459110920216) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200686117047) (lf 136347495776342) (lf 140200686117047) (lf 140200686117047)) (node (lf 59930162274341) (lf 882806691967041556) (lf 59930162274341) (lf 59930162274341)) (lf 3424613)) (node (node (lf 14966579355) (lf 9150611967044938924060) (lf 14966579355) (lf 14966579355)) (node (lf 126457663250566) (lf 134703329247300) (lf 126457663250566) (lf 126457663250566)) (node (lf 1941713) (lf 7969759141945038684196) (lf 1941713) (lf 1941713)) (lf 9328836632))) (node (node (node (lf 2483101701) (lf 123154362794056) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 9150539923744552026166) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237829) (lf 7674638242969750470664) (lf 121510599237829) (lf 121510599237829)) (node (lf 3383707) (lf 1071965575314260038) (lf 3383707) (lf 3383707))) (node (node (lf 1302663) (lf 94563771711512) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 126450683002952) (lf 34638307581975) (lf 34638307581975)) (node (lf 794717) (lf 828755799320117260) (lf 794717) (lf 794717)) (lf 3391803)) (node (node (lf 13745439023113) (lf 8412490002516081475612) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575613) (lf 1144039658134257764) (lf 12953575613) (lf 12953575613)) (node (lf 61029808136231) (lf 8191291198819703324692) (lf 61029808136231) (lf 61029808136231)) (lf 3309935)) (node (node (lf 123158188490896) (lf 9371765739143089799212) (lf 123158188490896) (lf 123158188490896)) (node (lf 12175328513094792527882) (lf 5460866824533992112136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1859795) (lf 7969876235535350530084) (lf 1859795) (lf 1859795)) (lf 819740903416971292))) (node (node (node (lf 73735) (lf 1035944469373550603) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 9371981917422762115126) (lf 130303739076749) (lf 130303739076749)) (node (lf 65427317907479) (lf 7453367386077380771848) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326223) (lf 7969930296323065118788) (lf 3326223) (lf 3326223))) (node (node (lf 11879456909) (lf 954868679756480536) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 136347495776328) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321375) (lf 6051207677487115059220) (lf 15101321375) (lf 15101321375)) (lf 3293511)) (node (node (lf 15944730714125) (lf 8412580074508629049372) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1103496267042521096) (lf 14161584323) (lf 14161584323)) (node (lf 16644882660) (lf 7969759134248457289750) (lf 16644882660) (lf 16644882660)) (lf 3187075)) (node (node (lf 303139) (lf 1144008871808401452) (lf 303139) (lf 303139)) (node (lf 5436465227) (lf 828743704423596040) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 972878685722574886) (lf 7986798647) (lf 7986798647)) (lf 1116978477548142603))) (node (node (node (lf 9664798852) (lf 1035951066443415563) (lf 9664798852) (lf 9664798852)) (node (lf 7449600047) (lf 9150539929242110165056) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332425) (lf 5534689831825006821388) (lf 53332287332425) (lf 53332287332425)) (lf 3244315)) (node (node (lf 14161191059) (lf 116554004594712) (lf 14161191059) (lf 14161191059)) (node (lf 21072691226) (lf 9150611997831264501844) (lf 21072691226) (lf 21072691226)) (node (lf 15101321433) (lf 7969732111551181389844) (lf 15101321433) (lf 15101321433)) (lf 3424597)) (node (node (lf 14832345229) (lf 8486457122796149047324) (lf 14832345229) (lf 14832345229)) (node (lf 125358554259650) (lf 134702523777060) (lf 125358554259650) (lf 125358554259650)) (node (lf 1957999) (lf 7453223280784909303834) (lf 1957999) (lf 1957999)) (lf 9060401163)) (node (node (lf 6912598055) (lf 9150593961442522431532) (lf 6912598055) (lf 6912598055)) (node (lf 16040714443) (lf 7305586267904576503816) (lf 16040714443) (lf 16040714443)) (node (lf 16711884985) (lf 1071957877793341482) (lf 16711884985) (lf 16711884985)) (lf 1035922479140667403)))) (node (node (node (node (lf 1204359) (lf 1144014369970962486) (lf 1204359) (lf 1204359)) (node (lf 783720904639398026) (lf 100061330079798) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132995624981) (lf 7305658325498614562824) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204243271902) (lf 891817192172601406) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 253969) (lf 85766739034136) (lf 253969) (lf 253969)) (node (lf 12953460909) (lf 1116998268758081600) (lf 12953460909) (lf 12953460909)) (node (lf 14967087307) (lf 7231799293808627335180) (lf 14967087307) (lf 14967087307)) (lf 3309873)) (node (node (lf 954848892909928580) (lf 1144039658134208536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200551833759) (lf 1026943867457142880) (lf 140200551833759) (lf 140200551833759)) (node (lf 13134568224772871192612) (lf 999900282278887444) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3359079)) (node (node (lf 12953313437) (lf 1116978477548781596) (lf 12953313437) (lf 12953313437)) (node (lf 40136939708425) (lf 134704671424600) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857723101360) (lf 7674638258362913259556) (lf 130857723101360) (lf 130857723101360)) (lf 125353386082328))) (node (node (node (lf 4630683653) (lf 126450682888203) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 1035927976699150390) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834406084) (lf 891813890416492552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260681) (lf 999913478834339920) (lf 3260681) (lf 3260681))) (node (node (lf 1695903) (lf 1116987273641295896) (lf 1695903) (lf 1695903)) (node (lf 1396180759362191382) (lf 1026943867054456904) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 761885) (lf 7010555458514021908492) (lf 761885) (lf 761885)) (lf 3522875)) (node (node (lf 1261021641035644936) (lf 819740898920677404) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115557171377) (lf 9372063008604333998182) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007367) (lf 6493992586751244533782) (lf 15504007367) (lf 15504007367)) (lf 3391859)) (node (node (lf 2886000675) (lf 8265006130714777223212) (lf 2886000675) (lf 2886000675)) (node (lf 5436432397) (lf 828739306377019400) (lf 5436432397) (lf 5436432397)) (node (lf 2040053) (lf 7969930278730879074340) (lf 2040053) (lf 2040053)) (lf 85771235688476))) (node (node (node (lf 1122439) (lf 1144030862913814612) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486540) (lf 105558888218688) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511405016791359471638) (lf 8781532959386884407304) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162391) (lf 7969930297422576746566) (lf 3162391) (lf 3162391))) (node (node (lf 14026940553) (lf 1035933474257109016) (lf 14026940553) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 1026937269984608340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587295) (lf 828744804740546580) (lf 17114587295) (lf 17114587295)) (lf 3457353)) (node (node (lf 1279072873654419468) (lf 9371810766343270563868) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15235342531) (lf 1103472078054785036) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164705535279146) (lf 891813891356016662) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3416479)) (node (node (lf 6778363941) (lf 8486457131592242069548) (lf 6778363941) (lf 6778363941)) (node (lf 5302214727) (lf 7674512142180183867400) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 7305793449980110340134) (lf 16712130743) (lf 16712130743)) (lf 819749699509993516))) (node (node (node (lf 352267) (lf 1117015860944044043) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 1035933474257289280) (lf 16040468655) (lf 16040468655)) (node (lf 48933972287513) (lf 6272559594774731063308) (lf 48933972287513) (lf 48933972287513)) (lf 3522845)) (node (node (lf 12013756563) (lf 116555346771992) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 1144030862041235540) (lf 12953559197) (lf 12953559197)) (node (lf 15101305041) (lf 7231871355800711905300) (lf 15101305041) (lf 15101305041)) (lf 3408215)) (node (node (lf 2080595991) (lf 1008892084881113116) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 134702523793446) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584176538181550126) (lf 6494019610548032061466) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 85771235328024)) (node (node (lf 819750800901554310) (lf 9150611975841031946284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712209) (lf 6272586614173472079880) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 891813893100847152) (lf 2007277) (lf 2007277)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 286731) (lf 954863185889493046) (lf 286731) (lf 286731)) (node (lf 3288653861) (lf 1144008871808679980) (lf 3288653861) (lf 3288653861)) (node (lf 15101206735) (lf 6493992579054663139336) (lf 15101206735) (lf 15101206735)) (node (lf 1810621) (lf 7305766433879904206896) (lf 1810621) (lf 1810621))) (node (node (lf 1663115) (lf 1117018061242564708) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 8486511185782886891584) (lf 16040452263) (lf 16040452263)) (node (lf 66526426767385) (lf 7305577262904345001996) (lf 66526426767385) (lf 66526426767385)) (lf 3375401)) (node (node (lf 1946361877) (lf 126450683002904) (lf 1946361877) (lf 1946361877)) (node (lf 4362592287) (lf 1035953265466703958) (lf 4362592287) (lf 4362592287)) (node (lf 7181475939) (lf 828755799856988180) (lf 7181475939) (lf 7181475939)) (lf 3342687)) (node (node (lf 6375858207) (lf 1144000075715493916) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 1103500667102363686) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773452463) (lf 891813891624452122) (lf 140203773452463) (lf 140203773452463)) (lf 105557411430411))) (node (node (node (lf 1597579) (lf 1116998268757737483) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 1116992771199664182) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544200349672429731860) (lf 828755799051681800) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3227907) (lf 936856486981271620) (lf 3227907) (lf 3227907))) (node (node (lf 1187975) (lf 85769020735512) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 1026937269984591944) (lf 12282388627) (lf 12282388627)) (node (lf 14161633435) (lf 6272631652368769122316) (lf 14161633435) (lf 14161633435)) (lf 3506485)) (node (node (lf 84023517438318590189256710) (lf 139646433312792) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9371810785588483047582) (lf 9371981940512506298464) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676933) (lf 7674728321559367811092) (lf 15906676933) (lf 15906676933)) (lf 3391851)) (node (node (lf 15101075613) (lf 7822239236948668891180) (lf 15101075613) (lf 15101075613)) (node (lf 44535120437257) (lf 1103500669115629636) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023669) (lf 909828290805055524) (lf 2023669) (lf 2023669)) (lf 136347495104519))) (node (node (node (lf 10000375941) (lf 139647037456456) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 8486511180285328752694) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 7231979435594699227144) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293453) (lf 7674728344649111994430) (lf 3293453) (lf 3293453))) (node (node (lf 3288473613) (lf 100061329932312) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 1035953265466703944) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 891813890684928012) (lf 15101304989) (lf 15101304989)) (lf 3506497)) (node (node (lf 1946378259) (lf 8486322014807327686684) (lf 1946378259) (lf 1946378259)) (node (lf 1597507) (lf 1103472077786349576) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 828753600967917590) (lf 16577781927) (lf 16577781927)) (lf 3375481)) (node (node (lf 15235063971) (lf 954857684640268332) (lf 15235063971) (lf 15235063971)) (node (lf 6241689613) (lf 7674476113383164837896) (lf 6241689613) (lf 6241689613)) (node (lf 8121147495) (lf 7305703377987562766374) (lf 8121147495) (lf 8121147495)) (lf 85767678558219))) (node (node (node (lf 1677795333) (lf 126450683002891) (lf 1677795333) (lf 1677795333)) (node (lf 3288719399) (lf 1116998268757803072) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 8781541966586139164680) (lf 48934106603545) (lf 48934106603545)) (lf 3326231)) (node (node (lf 1543675923) (lf 5771952152) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 8412724220483030745172) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457348696) (lf 6125057704176870785044) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457357)) (node (node (lf 103914386186389) (lf 1035913683047874588) (lf 103914386186389) (lf 103914386186389)) (node (lf 5704818755) (lf 1103473178237517846) (lf 5704818755) (lf 5704818755)) (node (lf 7315742765) (lf 7969849206241004863510) (lf 7315742765) (lf 7315742765)) (lf 3359103)) (node (node (lf 125355869642914) (lf 1026915279752052780) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449862223) (lf 6051207670890045292552) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7969930279830390702118) (lf 2039929) (lf 2039929)) (lf 94567060389932)))) (node (node (node (node (lf 548899) (lf 1008906381418037302) (lf 548899) (lf 548899)) (node (lf 162730942447652) (lf 864791189785149494) (lf 162730942447652) (lf 162730942447652)) (node (lf 5839167571) (lf 7453223270889304653832) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 7305793455477668479024) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 80999653353768227677749252) (lf 1144040757645852683) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477613) (lf 8486529200181396406336) (lf 4362477613) (lf 4362477613)) (node (lf 136904298930389) (lf 8191020978444014092300) (lf 136904298930389) (lf 136904298930389)) (lf 3195179)) (node (node (lf 5704425477) (lf 1026943867054456856) (lf 5704425477) (lf 5704425477)) (node (lf 4228309023) (lf 126450951569494) (lf 4228309023) (lf 4228309023)) (node (lf 15369789603) (lf 7305703368091958116372) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 1826975) (lf 9150593952646429409308) (lf 1826975) (lf 1826975)) (node (lf 113263053914246) (lf 1103489672657010736) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040960177) (lf 7969741127546529169444) (lf 16040960177) (lf 16040960177)) (lf 116553869885451))) (node (node (node (lf 7158066364012550996100) (lf 116557561364552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 8412670160794827784246) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307530437) (lf 828759097586614280) (lf 119311307530437) (lf 119311307530437)) (node (lf 3449251) (lf 936857586492899398) (lf 3449251) (lf 3449251))) (node (node (lf 1302667) (lf 864785690750451736) (lf 1302667) (lf 1302667)) (node (lf 20669825044) (lf 1144030862041055304) (lf 20669825044) (lf 20669825044)) (node (lf 120960373571738) (lf 7453223273088327909388) (lf 120960373571738) (lf 120960373571738)) (lf 3424567)) (node (node (lf 100065692762246) (lf 7822194192156302082076) (lf 100065692762246) (lf 100065692762246)) (node (lf 21475369022) (lf 9150621013826612281444) (lf 21475369022) (lf 21475369022)) (node (lf 1892455) (lf 8191246162823429537812) (lf 1892455) (lf 1892455)) (lf 3162479)) (node (node (lf 123158188507292) (lf 8486322023603420708908) (lf 123158188507292) (lf 123158188507292)) (node (lf 12101460469257547055112) (lf 1103503967784779846) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2023651) (lf 1071957877390688292) (lf 2023651) (lf 2023651)) (lf 774704900767711243))) (node (node (node (lf 13221666949) (lf 1026937272333533268) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511117) (lf 9150611981338590085174) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641470487) (lf 8191210127429340741640) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 7674737355146901635140) (lf 3244303) (lf 3244303))) (node (node (lf 5436219409) (lf 100062672109592) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 126450951569480) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001951) (lf 1071957875780075532) (lf 53332690001951) (lf 53332690001951)) (lf 3211591)) (node (node (lf 10537361555) (lf 7822284264148849655836) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 1103489669972656136) (lf 5033746499) (lf 5033746499)) (node (lf 16711999717) (lf 7969741119849947774998) (lf 16711999717) (lf 16711999717)) (lf 3473785)) (node (node (lf 12013887651) (lf 1035922479140896812) (lf 12013887651) (lf 12013887651)) (node (lf 12249124504285802479628) (lf 6124985639985762959368) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8523800663) (lf 891813892429758502) (lf 8523800663) (lf 8523800663)) (lf 1026906483658555403))) (node (node (node (lf 79174032212100) (lf 139647305891926) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 8412670166292385923136) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882121) (lf 8781587002582412951560) (lf 66526426882121) (lf 66526426882121)) (lf 3522841)) (node (node (lf 10134659219) (lf 7114129432) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 9371954912317672259668) (lf 16644571321) (lf 16644571321)) (node (lf 123710025212113) (lf 7231862348601457147924) (lf 123710025212113) (lf 123710025212113)) (lf 3342673)) (node (node (lf 12684861589) (lf 954848888681562140) (lf 12684861589) (lf 12684861589)) (node (lf 6778691653) (lf 1103490770423824406) (lf 6778691653) (lf 6778691653)) (node (lf 1941733) (lf 7969930271034297679894) (lf 1941733) (lf 1941733)) (lf 3506559)) (node (node (lf 125355869642884) (lf 8412724198492798189612) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040730831) (lf 828744803935240200) (lf 16040730831) (lf 16040730831)) (node (lf 25233924184) (lf 7969786166841337839658) (lf 25233924184) (lf 25233924184)) (lf 1026915279751708679)))) (node (node (node (node (lf 1204357) (lf 100064887128118) (lf 1204357) (lf 1204357)) (node (lf 7181017131) (lf 9150449851752004452406) (lf 7181017131) (lf 7181017131)) (node (lf 1728707) (lf 6494001586253917896712) (lf 1728707) (lf 1728707)) (node (lf 140204310388959) (lf 7969930285327948841008) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 774698310208405636) (lf 1144050653854679160) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 1035933474525855808) (lf 11879702701) (lf 11879702701)) (node (lf 16644776148) (lf 6272568601973985820684) (lf 16644776148) (lf 16644776148)) (lf 3440941)) (node (node (lf 954848892909928580) (lf 1035953265466703896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117039) (lf 139646433312854) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603340847750594628) (lf 891813891221798932) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3457381)) (node (node (lf 12819095703) (lf 9371972895929856196636) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177349128326) (lf 134703463465030) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941681) (lf 828759099465662500) (lf 1941681) (lf 1941681)) (lf 123154362794008))) (node (node (node (lf 4630585349) (lf 125353386082376) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 9371900852629469298742) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510599237781) (lf 7969786148149640167432) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178761) (lf 936859785516154954) (lf 3178761) (lf 3178761))) (node (node (lf 1433735) (lf 1026915279751708696) (lf 1433735) (lf 1433735)) (node (lf 65424633159703) (lf 7114244168) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 7453250294686092181516) (lf 6510321693) (lf 6510321693)) (lf 3440955)) (node (node (lf 48929945346069) (lf 774704904928591900) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389105) (lf 9372063007504822370404) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219142) (lf 8191327227616722354196) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342703)) (node (node (lf 1335331) (lf 864785691287486508) (lf 1335331) (lf 1335331)) (node (lf 113263322349706) (lf 6051162634893771505672) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 7674737337554715590692) (lf 1859763) (lf 1859763)) (lf 864776894657298443))) (node (node (node (lf 188423) (lf 116557561544788) (lf 188423) (lf 188423)) (node (lf 6936768500368374268044) (lf 1116992771199942710) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 65426780905495) (lf 7674728314962298044424) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178773) (lf 8191291225207982391364) (lf 3178773) (lf 3178773))) (node (node (lf 14026940557) (lf 105558888153112) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 139646433312840) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862863) (lf 6124994653782087483412) (lf 140202833862863) (lf 140202833862863)) (lf 3342663)) (node (node (lf 1279072873654468628) (lf 8486367050803601473564) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15235326147) (lf 1103500665089097736) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 828759098526138390) (lf 61030076604459) (lf 61030076604459)) (lf 3219847)) (node (node (lf 3020202019) (lf 954857684774584364) (lf 3020202019) (lf 3020202019)) (node (lf 5436465223) (lf 7010429355525432049672) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 999900283486847014) (lf 7986667575) (lf 7986667575)) (lf 1116978478823964700))) (node (node (node (lf 1138699) (lf 123154362876000) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 9371900858127027437632) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 5682263784414951669772) (lf 66526963769429) (lf 66526963769429)) (lf 3375389)) (node (node (lf 10403111059) (lf 1008922871206674456) (lf 10403111059) (lf 10403111059)) (node (lf 172627486654490) (lf 9371972926716181774420) (lf 172627486654490) (lf 172627486654490)) (node (lf 15101321425) (lf 6494001592850987663380) (lf 15101321425) (lf 15101321425)) (lf 3490133)) (node (node (lf 103914386137229) (lf 954848890023739420) (lf 103914386137229) (lf 103914386137229)) (node (lf 116561454579844) (lf 1103489671851704356) (lf 116561454579844) (lf 116561454579844)) (node (lf 69826438324327) (lf 7969732114849716273178) (lf 69826438324327) (lf 69826438324327)) (lf 126452897726475)) (node (node (lf 6912663591) (lf 9371954890327439704108) (lf 6912663591) (lf 6912663591)) (node (lf 14966972615) (lf 7674521149379438624776) (lf 14966972615) (lf 14966972615)) (node (lf 1121531563521802424) (lf 7969876238833885413418) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1035922481624170540)))) (node (node (node (node (lf 1335431) (lf 105562176553024) (lf 1335431) (lf 1335431)) (node (lf 95669055742090) (lf 1008906378532159542) (lf 95669055742090) (lf 95669055742090)) (node (lf 46734814781461) (lf 7674593206973476683784) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204243271870) (lf 972881985465417790) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 385055) (lf 954848888546885656) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 1144019866924957760) (lf 11879686289) (lf 11879686289)) (node (lf 14967087259) (lf 7453160222693544607756) (lf 14967087259) (lf 14967087259)) (lf 3375413)) (node (node (lf 116558702747780) (lf 126450951569432) (lf 116558702747780) (lf 116558702747780)) (node (lf 864796144030826654) (lf 9150612004428334268512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603340847750348836) (lf 1071957876316946452) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3408231)) (node (node (lf 15100797085) (lf 1144000075715657756) (lf 15100797085) (lf 15100797085)) (node (lf 48933703852103) (lf 134705074077790) (lf 48933703852103) (lf 48933703852103)) (node (lf 974947) (lf 7969786163542802956324) (lf 974947) (lf 974947)) (lf 125351036649483))) (node (node (node (lf 9463472261) (lf 9329000520) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 100062672371766) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 936849886690279432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326217) (lf 999917876880851032) (lf 3326217) (lf 3326217))) (node (node (lf 1695919) (lf 1144008871808172056) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 1035951066443415624) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843421) (lf 7305703363693911605260) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 1261056275853262868) (lf 7822239228152575868956) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953559225) (lf 1144050653250650218) (lf 12953559225) (lf 12953559225)) (node (lf 15504007335) (lf 828752501456273430) (lf 15504007335) (lf 15504007335)) (lf 3424627)) (node (node (lf 6644097059) (lf 8412580083304722071596) (lf 6644097059) (lf 6644097059)) (node (lf 5033730061) (lf 7010393326728413020168) (lf 5033730061) (lf 5033730061)) (node (lf 2007269) (lf 8781587017975575740452) (lf 2007269) (lf 2007269)) (lf 954848891969896476))) (node (node (node (lf 1237127) (lf 123154362794070) (lf 1237127) (lf 1237127)) (node (lf 8707709974640019669132) (lf 1008911876090298432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777753) (lf 7453376393276635529224) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 8191291226307494019142) (lf 3211543) (lf 3211543))) (node (node (lf 1450129) (lf 105560230330392) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651826838) (lf 1035944469373567060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144037465621381278) (lf 7010438369321756573716) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3490121)) (node (node (lf 10537361557) (lf 954848888547246108) (lf 10537361557) (lf 10537361557)) (node (lf 14161633475) (lf 134702523580428) (lf 14161633475) (lf 14161633475)) (node (lf 13355929156955920744490) (lf 936849887629803542) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3441021)) (node (node (lf 827429) (lf 954857686116761644) (lf 827429) (lf 827429)) (node (lf 6375989323) (lf 7969660047360073564168) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 7674728331454972461094) (lf 17114783975) (lf 17114783975)) (lf 864785690750451723))) (node (node (node (lf 614411) (lf 1144037459715145824) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 105560230510656) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 6493920523659648335884) (lf 66526426865689) (lf 66526426865689)) (lf 3211559)) (node (node (lf 14161240211) (lf 1117009263874179096) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 9372062998708729348180) (lf 12684992669) (lf 12684992669)) (node (lf 15101272273) (lf 7305658332095684329492) (lf 15101272273) (lf 15101272273)) (lf 3490135)) (node (node (lf 4228112411) (lf 1026906483659030556) (lf 4228112411) (lf 4228112411)) (node (lf 125358554259588) (lf 1103489671985922086) (lf 125358554259588) (lf 125358554259588)) (node (lf 17114718439) (lf 828755800259641370) (lf 17114718439) (lf 17114718439)) (lf 94560952975371)) (node (node (lf 1035923583015338118) (lf 9371972904725949218860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750412361) (lf 828747002958528520) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007261) (lf 936849889374634032) (lf 2007261) (lf 2007261)) (lf 1144008871808172043))))) (node (node (node (node (node (lf 548875) (lf 100064618528822) (lf 548875) (lf 548875)) (node (lf 2617548809) (lf 9372062976718496792620) (lf 2617548809) (lf 2617548809)) (node (lf 15101206673) (lf 828752500516749320) (lf 15101206673) (lf 15101206673)) (node (lf 134156258083004) (lf 7674701315354766327856) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1155085) (lf 126450951569419) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1008911876761583680) (lf 16040583343) (lf 16040583343)) (node (lf 103971162662587912732344344) (lf 7453151215494289850380) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3408169)) (node (node (lf 46731190542357) (lf 7114244120) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523358271) (lf 125351439925334) (lf 8523358271) (lf 8523358271)) (node (lf 7181492323) (lf 7969759133148945661972) (lf 7181492323) (lf 7181492323)) (lf 3408225)) (node (node (lf 1302683) (lf 8412724189696705167388) (lf 1302683) (lf 1302683)) (node (lf 98531217785703672605851654) (lf 1103512761730449446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144045712428351662) (lf 936849887898239002) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 9060286488))) (node (node (node (lf 1335443) (lf 1116998270033264704) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 1144014369366540342) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544182333624451366932) (lf 7231889363602151653384) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260675) (lf 972885284000301124) (lf 3260675) (lf 3260675))) (node (node (lf 1302673) (lf 1116978477548142616) (lf 1302673) (lf 1302673)) (node (lf 100067571941522) (lf 1035944469373550664) (lf 100067571941522) (lf 100067571941522)) (node (lf 122060556353738) (lf 6493992581253686394892) (lf 122060556353738) (lf 122060556353738)) (lf 3522869)) (node (node (lf 84023517546408279781031942) (lf 1144050653250650136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1144019320927797406) (lf 1117015860944126048) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15906676901) (lf 7969876226739257507860) (lf 15906676901) (lf 15906676901)) (lf 3441003)) (node (node (lf 15101075601) (lf 819749695953223724) (lf 15101075601) (lf 15101075601)) (node (lf 48933166948361) (lf 1103512763743715396) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007267) (lf 936849888569327652) (lf 2007267) (lf 2007267)) (lf 136348502523928))) (node (node (node (lf 11074117765) (lf 116557292945492) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 9150593966940080570422) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775720983) (lf 7305766411889671651336) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 7969876249829001691198) (lf 3326221) (lf 3326221))) (node (node (lf 5435957261) (lf 1008906378532012056) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 125351439925320) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 909828289194442764) (lf 14832803997) (lf 14832803997)) (lf 3522881)) (node (node (lf 10404098780955983101962) (lf 819740901202378780) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4765294659) (lf 1103473177297993736) (lf 4765294659) (lf 4765294659)) (node (lf 15503777959) (lf 7231871356900223533078) (lf 15503777959) (lf 15503777959)) (lf 3408249)) (node (node (lf 11476983971) (lf 94563771940908) (lf 11476983971) (lf 11476983971)) (node (lf 7315431437) (lf 7969624018563054534664) (lf 7315431437) (lf 7315431437)) (node (lf 8121147479) (lf 7969786164642314584102) (lf 8121147479) (lf 8121147479)) (lf 85771235803164))) (node (node (node (lf 4899151881) (lf 9329000534) (lf 4899151881) (lf 4899151881)) (node (lf 7449485359) (lf 1144019866924679232) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 7674755336560062316552) (lf 53332287348809) (lf 53332287348809)) (lf 3408153)) (node (node (lf 1812111379) (lf 123151745351704) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 8486511196778003169364) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457348688) (lf 6272631656766815633428) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490125)) (node (node (lf 103914386186381) (lf 85769021095964) (lf 103914386186381) (lf 103914386186381)) (node (lf 5704851525) (lf 1103478675795738646) (lf 5704851525) (lf 5704851525)) (node (lf 893029) (lf 7453367393773962166294) (lf 893029) (lf 893029)) (lf 3383707)) (node (node (lf 1026915284114751620) (lf 1035922479141011500) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 6124994647185017716744) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161176) (lf 8191327237512327004198) (lf 206716307161176) (lf 206716307161176)) (lf 94563771711499)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026920779659116598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 162730271342600) (lf 8412580088802280210486) (lf 162730271342600) (lf 162730271342600)) (node (lf 1745107) (lf 7674584199774221926408) (lf 1745107) (lf 1745107)) (node (lf 1720444884563640382) (lf 7969876242132420296752) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 95118293082253) (lf 136347495776267) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702993) (lf 1026926275271098432) (lf 3288702993) (lf 3288702993)) (node (lf 136354476007636) (lf 8781316788803793485836) (lf 136354476007636) (lf 136354476007636)) (lf 3309867)) (node (node (lf 83418980732527781374738436) (lf 1035951066443415576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8523341879) (lf 1117019159478976598) (lf 8523341879) (lf 8523341879)) (node (lf 1035953273856082082) (lf 7969786154746709934100) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375461)) (node (node (lf 10671579287) (lf 9371954881531346681884) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 1103500667773452336) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958097) (lf 828755800930730020) (lf 1958097) (lf 1958097)) (lf 116557561364504))) (node (node (node (lf 872488965) (lf 9060401224) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 8486457137089800208438) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 7231916385199915925512) (lf 119311307530389) (lf 119311307530389)) (node (lf 3514795) (lf 972886383511928902) (lf 3514795) (lf 3514795))) (node (node (lf 1433739) (lf 94562832187416) (lf 1433739) (lf 1433739)) (node (lf 20669825044) (lf 123151745466440) (lf 20669825044) (lf 20669825044)) (node (lf 1810525) (lf 7969732107153134878732) (lf 1810525) (lf 1810525)) (lf 3522871)) (node (node (lf 100066162565254) (lf 774704903586414620) (lf 100066162565254) (lf 100066162565254)) (node (lf 21475369008) (lf 9371981942711529554020) (lf 21475369008) (lf 21475369008)) (node (lf 56631493189671) (lf 7674755343157132083220) (lf 56631493189671) (lf 56631493189671)) (lf 3244399)) (node (node (lf 1008911880251736208) (lf 819749697295401004) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12101460473106039095304) (lf 1103512763877933126) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2023635) (lf 7969849213937586257956) (lf 2023635) (lf 2023635)) (lf 774704907143184412))) (node (node (node (lf 13221798021) (lf 1026937269984591883) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 9371972910223507357750) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834326425623) (lf 8781505937789120135176) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 7969885260326791331908) (lf 3260687) (lf 3260687))) (node (node (lf 9731940489) (lf 1144014369366392856) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 1117019159478976584) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913288357382309134366) (lf 7969885229540465754124) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3227975)) (node (node (lf 711654513434574986) (lf 864776896133988380) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 1103490769484300296) (lf 13356277955) (lf 13356277955)) (node (lf 2040039) (lf 6494019608349008805910) (lf 2040039) (lf 2040039)) (lf 3506553)) (node (node (lf 15235113123) (lf 94565114118188) (lf 15235113123) (lf 15235113123)) (node (lf 12249124504285399777292) (lf 6272559592575707807752) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8523800631) (lf 909828290939273254) (lf 8523800631) (lf 8523800631)) (lf 1035913683047514123))) (node (node (node (lf 79174032212100) (lf 1026943869403299936) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 8486457142587358347328) (lf 4228243495) (lf 4228243495)) (node (lf 48934106505241) (lf 8191327221019652587528) (lf 48934106505241) (lf 48934106505241)) (lf 3162395)) (node (node (lf 10403094675) (lf 136347495497752) (lf 10403094675) (lf 10403094675)) (node (lf 4228210715) (lf 8486529211176512684116) (lf 4228210715) (lf 4228210715)) (node (lf 15101321437) (lf 7305649324896429572116) (lf 15101321437) (lf 15101321437)) (lf 3375445)) (node (node (lf 14832345237) (lf 8265096193911231774748) (lf 14832345237) (lf 14832345237)) (node (lf 125908377182403) (lf 1103496267982045206) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941677) (lf 8191327228716233981974) (lf 1941677) (lf 1941677)) (lf 3539327)) (node (node (lf 1368103) (lf 8486511174787770613804) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 7010438362724686807048) (lf 13893198023) (lf 13893198023)) (node (lf 16712130777) (lf 855785095679164458) (lf 16712130777) (lf 16712130777)) (lf 1026915279751708683)))) (node (node (node (node (lf 1335429) (lf 1116992772206690358) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 9371810780636921724982) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728659) (lf 828753600028393480) (lf 1728659) (lf 1728659)) (node (lf 140204310257855) (lf 8191327243009885143088) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 774704907479523466) (lf 774704900767711256) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953460911) (lf 9150620994035402981440) (lf 12953460911) (lf 12953460911)) (node (lf 16644833497) (lf 6493929530858903093260) (lf 16644833497) (lf 16644833497)) (lf 3457325)) (node (node (lf 116558702747794) (lf 125351439925272) (lf 116558702747794) (lf 116558702747794)) (node (lf 140200686117023) (lf 1144050653250650198) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603340847750594596) (lf 936849887495585812) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3506533)) (node (node (lf 14966579351) (lf 9150620974244193681436) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 134703731900490) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906513073) (lf 7010555471708161441828) (lf 15906513073) (lf 15906513073)) (lf 123151744958475))) (node (node (node (lf 1409392645) (lf 125353654517832) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 1008906378532274230) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307415701) (lf 855785093397463048) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 972888582535184458) (lf 3211529) (lf 3211529))) (node (node (lf 1695879) (lf 1035922479140667416) (lf 1695879) (lf 1695879)) (node (lf 1396180759832092710) (lf 136347495612488) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 761941) (lf 7969759128750899150860) (lf 761941) (lf 761941)) (lf 3473723)) (node (node (lf 48929945346057) (lf 9150359765465805717532) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575609) (lf 1117019159479009382) (lf 12953575609) (lf 12953575609)) (node (lf 13208400242012121219110) (lf 6125057705276382412822) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3482023)) (node (node (lf 2617548835) (lf 7822284272944942678060) (lf 2617548835) (lf 2617548835)) (node (lf 5436432453) (lf 6272523563778688778248) (lf 5436432453) (lf 5436432453)) (node (lf 1728691) (lf 7969885242734605287460) (lf 1728691) (lf 1728691)) (lf 85770967253020))) (node (node (node (lf 319495) (lf 1117009263874179083) (lf 319495) (lf 319495)) (node (lf 8707709976289488486564) (lf 9372062982216054931510) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511432038939215151174) (lf 7969876220142187741192) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 8191327254005001420868) (lf 3195157) (lf 3195157))) (node (node (lf 1187977) (lf 1008911876090232856) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925158) (lf 1144050653250650184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862815) (lf 6272568606372032331796) (lf 140202833862815) (lf 140202833862815)) (lf 3408201)) (node (node (lf 1279072873654468620) (lf 864776897476165660) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13624729795) (lf 1103503963624030216) (lf 13624729795) (lf 13624729795)) (node (lf 13355938164705535475786) (lf 7969786155846221561878) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3375485)) (node (node (lf 6778298403) (lf 8265096202707324796972) (lf 6778298403) (lf 6778298403)) (node (lf 6376005711) (lf 7231790284410349322248) (lf 6376005711) (lf 6376005711)) (node (lf 17114800375) (lf 1071957877524906022) (lf 17114800375) (lf 17114800375)) (lf 1144000075715018763))) (node (node (node (lf 106507) (lf 123154631311456) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 1008911876090413120) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332377) (lf 6051198665889813790732) (lf 53332287332377) (lf 53332287332377)) (lf 3440925)) (node (node (lf 12013723795) (lf 1026937269984591896) (lf 12013723795) (lf 12013723795)) (node (lf 21072527386) (lf 9150621005030519259220) (lf 21072527386) (lf 21072527386)) (node (lf 123709890961617) (lf 828753600833699860) (lf 123709890961617) (lf 123709890961617)) (lf 3539285)) (node (node (lf 8117414155484147122316) (lf 9150539909450900865052) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125357547602052) (lf 1103496268921569316) (lf 125357547602052) (lf 125357547602052)) (node (lf 61030076833871) (lf 6272640667264605274138) (lf 61030076833871) (lf 61030076833871)) (lf 85770966892568)) (node (node (lf 88859811120685952352403462) (lf 8486529189186280128556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 7969669054559328321544) (lf 16040714439) (lf 16040714439)) (node (lf 893021) (lf 855785096081817648) (lf 893021) (lf 893021)) (lf 94567328989228)))) (node (node (node (node (lf 1597575) (lf 954868679756480523) (lf 1597575) (lf 1597575)) (node (lf 94569476931722) (lf 1026920777310076982) (lf 94569476931722) (lf 94569476931722)) (node (lf 51133264076821) (lf 7969741112153366380552) (lf 51133264076821) (lf 51133264076821)) (node (lf 140204243140798) (lf 1071961177267748926) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 647199) (lf 85767678558232) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 9372062987713613070400) (lf 12953460881) (lf 12953460881)) (node (lf 14967005387) (lf 7674521151578461880332) (lf 14967005387) (lf 14967005387)) (lf 3391797)) (node (node (lf 47830836387863) (lf 1117019159478976536) (lf 47830836387863) (lf 47830836387863)) (node (lf 1144019871287656622) (lf 9371972933313251541088) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15369789637) (lf 7969849205141493235732) (lf 15369789637) (lf 15369789637)) (lf 3424615)) (node (node (lf 15101075615) (lf 9372062967922403770396) (lf 15101075615) (lf 15101075615)) (node (lf 44535120453641) (lf 134706147819630) (lf 44535120453641) (lf 44535120453641)) (node (lf 974931) (lf 855785095276511268) (lf 974931) (lf 974931)) (lf 126452897726488))) (node (node (node (lf 10000343173) (lf 136348502523976) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511147) (lf 1116992771199778870) (lf 103915728511147) (lf 103915728511147)) (node (lf 9002984002601856041108) (lf 972878683709308936) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178765) (lf 1071975470918910040) (lf 3178765) (lf 3178765))) (node (node (lf 7600842271574581133446) (lf 864791188308672536) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 123152416637000) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810645) (lf 7969786150348663422988) (lf 1810645) (lf 1810645)) (lf 3375425)) (node (node (lf 1261056275853246472) (lf 819740899860201500) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953559217) (lf 1103458883646619656) (lf 12953559217) (lf 12953559217)) (node (lf 16040911047) (lf 7674584207470803320854) (lf 16040911047) (lf 16040911047)) (lf 3506547)) (node (node (lf 11208532131) (lf 8486367059599694495788) (lf 11208532131) (lf 11208532131)) (node (lf 7315529797) (lf 7231754255613330292744) (lf 7315529797) (lf 7315529797)) (node (lf 2007253) (lf 8781623046772594769956) (lf 2007253) (lf 2007253)) (lf 954848888546885643))) (node (node (node (lf 1368199) (lf 123154631229526) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488437388) (lf 1026926274868215872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348821) (lf 7674737322161552801800) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 8191327255104513048646) (lf 3227927) (lf 3227927))) (node (node (lf 1712273) (lf 1116998268757737496) (lf 1712273) (lf 1712273)) (node (lf 9076653868811560468630) (lf 116555346788436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 7305586274501646270484) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 10537361549) (lf 85767678918684) (lf 10537361549) (lf 10537361549)) (node (lf 15235375299) (lf 1103489670241091596) (lf 15235375299) (lf 15235375299)) (node (lf 1941613) (lf 972878684648833046) (lf 1941613) (lf 1941613)) (lf 3473789)) (node (node (lf 6778363941) (lf 9150539918246993887276) (lf 6778363941) (lf 6778363941)) (node (lf 7449731147) (lf 8191020976244990836744) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 7969876236634862157862) (lf 17114783927) (lf 17114783927)) (lf 94567060275244))) (node (node (node (lf 1155211) (lf 1144037459110920203) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1116998268757917760) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769417) (lf 828743704692031500) (lf 66526963769417) (lf 66526963769417)) (lf 3227943)) (node (node (lf 7748434236364146507923) (lf 1144030862041055256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565801250972) (lf 123152416637014) (lf 105565801250972) (lf 105565801250972)) (node (lf 1013431976714764496) (lf 7674593213570546450452) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178841)) (node (node (lf 6375596059) (lf 1035913683047989276) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1103490771497566246) (lf 1630279) (lf 1630279)) (node (lf 17114718415) (lf 7305676349792728727578) (lf 17114718415) (lf 17114718415)) (lf 94567328481304)) (node (node (lf 1035927981061849222) (lf 9150620983040286703660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6510223433) (lf 7305604282303086018568) (lf 6510223433) (lf 6510223433)) (node (lf 2007229) (lf 972878686393663536) (lf 2007229) (lf 2007229)) (lf 1144008872681259052))))) (node (node (node (node (node (lf 286739) (lf 100064886964278) (lf 286739) (lf 286739)) (node (lf 3288653833) (lf 864791188845625398) (lf 3288653833) (lf 3288653833)) (node (lf 123159329751184) (lf 7231862342004387381256) (lf 123159329751184) (lf 123159329751184)) (node (lf 2089087) (lf 7969849220534656024624) (lf 2089087) (lf 2089087))) (node (node (lf 24740957921293) (lf 1117019160485757030) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450033) (lf 9150593972437638709312) (lf 1450033) (lf 1450033)) (node (lf 103972048106303450790821912) (lf 7674512144379207122956) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3424553)) (node (node (lf 5704458261) (lf 136347495612440) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956087) (lf 1117018059967332438) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 828759098391920660) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 1302679) (lf 8486511165991677591580) (lf 1302679) (lf 1302679)) (node (lf 98531217821735768226848774) (lf 134702523826218) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 828753601907441700) (lf 1958125) (lf 1958125)) (lf 9328721944))) (node (node (node (lf 1597587) (lf 1144019866924613643) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 954863182332723254) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544200348022960848916) (lf 7305676339897124077576) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3318163) (lf 999906881764573252) (lf 3318163) (lf 3318163))) (node (node (lf 1433745) (lf 1144000075715018776) (lf 1433745) (lf 1433745)) (node (lf 2523172) (lf 116555346772040) (lf 2523172) (lf 2523172)) (node (lf 122060556353690) (lf 828752500785184780) (lf 122060556353690) (lf 122060556353690)) (lf 3359031)) (node (node (lf 819742003734659206) (lf 6715389547731715719196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581121) (lf 1144037459111002208) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 7674737328758622568468) (lf 15369543845) (lf 15369543845)) (lf 3457387)) (node (node (lf 105563720745104) (lf 8264961094718503436332) (lf 105563720745104) (lf 105563720745104)) (node (lf 48933703852041) (lf 1103496271203270726) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007251) (lf 972878685588357156) (lf 2007251) (lf 2007251)) (lf 139647037456408))) (node (node (node (lf 13221601413) (lf 116557561380948) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 8486529194683838267446) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106488855) (lf 7674701293364533772296) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 7674737351848366751806) (lf 3162383) (lf 3162383))) (node (node (lf 3288473609) (lf 1026920777309929496) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 1117018059967332424) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 936849886958714892) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 87421711769747) (lf 9150404801462079504412) (lf 87421711769747) (lf 87421711769747)) (node (lf 5570601027) (lf 1103478674856214536) (lf 5570601027) (lf 5570601027)) (node (lf 9076870067985174806694) (lf 7305658333195195957270) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 12013854883) (lf 1008900880974020652) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285802479684) (lf 5534689829625983565832) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8121147447) (lf 855785095410728998) (lf 8121147447) (lf 8121147447)) (lf 1008892084880637963))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523990) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 954868679890862144) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 7969930263337716285448) (lf 66526963769431) (lf 66526963769431)) (lf 3424537)) (node (node (lf 5570207763) (lf 125351037042712) (lf 5570207763) (lf 5570207763)) (node (lf 16644513974) (lf 1008922871877861460) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401457315920) (lf 6493992585651732906004) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178833)) (node (node (lf 121506572230797) (lf 1116978477548503068) (lf 121506572230797) (lf 121506572230797)) (node (lf 6778593349) (lf 134702523662358) (lf 6778593349) (lf 6778593349)) (node (lf 7315693613) (lf 7674728322658879438870) (lf 7315693613) (lf 7315693613)) (lf 3408255)) (node (node (lf 125355399856260) (lf 1116987273641639980) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027448519) (lf 6272568599774962565128) (lf 14027448519) (lf 14027448519)) (node (lf 25233924214) (lf 828759099868315690) (lf 25233924214) (lf 25233924214)) (lf 94567328825388)))) (node (node (node (node (lf 1106053) (lf 1035927978913873974) (lf 1106053) (lf 1106053)) (node (lf 162730942431240) (lf 8486367065097252634678) (lf 162730942431240) (lf 162730942431240)) (node (lf 14295916739) (lf 7969732104954111623176) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 7674737344151785357360) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6346382602072256233604) (lf 136348770959466) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 9150611986836148224064) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15034163412) (lf 6051207673089068548108) (lf 15034163412) (lf 15034163412)) (lf 3326251)) (node (node (lf 117108525670533) (lf 1117015860944044056) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691372719) (lf 1144040757645852758) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 855785094202769428) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 12819095707) (lf 1026906484061798428) (lf 12819095707) (lf 12819095707)) (node (lf 126457193447558) (lf 134702926594110) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958065) (lf 7674611236765148987428) (lf 1958065) (lf 1958065)) (lf 9060401176))) (node (node (node (lf 1409359877) (lf 9328836680) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 954863183674900534) (lf 59926672416805) (lf 59926672416805)) (node (lf 117112149942421) (lf 7305703361494888349704) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 999907981276201030) (lf 3547567) (lf 3547567))) (node (node (lf 1695883) (lf 954857684640038936) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 125351037157448) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 828753600296828940) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 819742003734659206) (lf 8264916049926136627228) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691421881) (lf 1117018059967381604) (lf 106115691421881) (lf 106115691421881)) (node (lf 65428391780423) (lf 7969930269934786052116) (lf 65428391780423) (lf 65428391780423)) (lf 3285391)) (node (node (lf 123158188507280) (lf 9150404810258172526636) (lf 123158188507280) (lf 123158188507280)) (node (lf 1663051) (lf 1103500669920936016) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 7305793448880598712356) (lf 2023603) (lf 2023603)) (lf 819740903148535836))) (node (node (node (lf 1105927) (lf 1035944471588290644) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 9150620988537844842550) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641372183) (lf 7305793433487435923464) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 8191246189211708604484) (lf 3293455) (lf 3293455))) (node (node (lf 1187981) (lf 105557948629016) (lf 1187981) (lf 1187981)) (node (lf 135802505322647) (lf 1144040757645852744) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114603743) (lf 5682272796012252938260) (lf 17114603743) (lf 17114603743)) (lf 3260743)) (node (node (lf 1286173) (lf 8265006121918684200988) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1103492968507588616) (lf 13624713411) (lf 13624713411)) (node (lf 2040037) (lf 828755799991205910) (lf 2040037) (lf 2040037)) (lf 3539321)) (node (node (lf 1351717) (lf 1116987273641525292) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 6493920521460625080328) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 936849888703545382) (lf 7986798679) (lf 7986798679)) (lf 85771235967004))) (node (node (node (lf 9664798854) (lf 1035951068658057312) (lf 9664798854) (lf 9664798854)) (node (lf 7449468967) (lf 954868681233039424) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882073) (lf 8781623031379431981064) (lf 66526426882073) (lf 66526426882073)) (lf 3195163)) (node (node (lf 12013707411) (lf 139646433034264) (lf 12013707411) (lf 12013707411)) (node (lf 21072691242) (lf 1026937270387376212) (lf 21072691242) (lf 21072691242)) (node (lf 123710025179345) (lf 7674584206371291693076) (lf 123710025179345) (lf 123710025179345)) (lf 3391829)) (node (node (lf 12684861581) (lf 8412670146501176623132) (lf 12684861581) (lf 12684861581)) (node (lf 125908377182341) (lf 134702523695130) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 6272631660065350516762) (lf 15906676909) (lf 15906676909)) (lf 9059893259)) (node (node (lf 6912532515) (lf 1008900881645305900) (lf 6912532515) (lf 6912532515)) (node (lf 14966972619) (lf 7231799291609604079624) (lf 14966972619) (lf 14966972619)) (node (lf 16712130745) (lf 909828291207708714) (lf 16712130745) (lf 16712130745)) (lf 1035922481355735084)))) (node (node (node (node (lf 1597573) (lf 1116992772475125814) (lf 1597573) (lf 1597573)) (node (lf 96218878664867) (lf 954863182198407222) (lf 96218878664867) (lf 96218878664867)) (node (lf 1744981) (lf 7231871349203642138632) (lf 1744981) (lf 1744981)) (node (lf 140203773386943) (lf 882809992917844030) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 774704907278172292) (lf 819740897712504856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751766673) (lf 9371981922920320254016) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 828744804203675660) (lf 136354476007636) (lf 136354476007636)) (lf 3522861)) (node (node (lf 116558232961156) (lf 1117018059967332376) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551833775) (lf 8486529217773582450784) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603336999258325028) (lf 972878684514615316) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301)) (node (node (lf 14966841503) (lf 9371981903129110954012) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 134704134553680) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712305) (lf 7305703376888051138596) (lf 1712305) (lf 1712305)) (lf 123154631229464))) (node (node (node (lf 2483200005) (lf 126452897726536) (lf 2483200005) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 1026920777310191670) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510330671253) (lf 882806691161735176) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 972891881070067792) (lf 3227913) (lf 3227913))) (node (node (lf 1433759) (lf 94565113888792) (lf 1433759) (lf 1433759)) (node (lf 1396180759832092694) (lf 139646433149000) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 6241820701) (lf 828759097855049740) (lf 6241820701) (lf 6241820701)) (lf 3506491)) (node (node (lf 48929945329673) (lf 7084369465202851627036) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575601) (lf 1144040757645885542) (lf 12953575601) (lf 12953575601)) (node (lf 13208400238163494748198) (lf 6272631657866327261206) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359091)) (node (node (lf 2885984291) (lf 864785692227010604) (lf 2885984291) (lf 2885984291)) (node (lf 7315529803) (lf 6493884492663606050824) (lf 7315529803) (lf 7315529803)) (node (lf 1108019663920054450) (lf 7969903257133114802212) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 85766739034123))) (node (node (node (lf 581639) (lf 1144030862041055243) (lf 581639) (lf 581639)) (node (lf 8707655931444491223180) (lf 954868679756546112) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151126) (lf 8191237149027105013768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277077) (lf 8781623064364780814404) (lf 3277077) (lf 3277077))) (node (node (lf 11879456905) (lf 1026926274868150296) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 1008922871206690900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587343) (lf 6493929535256949604372) (lf 17114587343) (lf 17114587343)) (lf 3424585)) (node (node (lf 10478164980977407000588) (lf 9150449837458353291292) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14161600707) (lf 1103463281961631756) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164705535475754) (lf 882806692101259286) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391869)) (node (node (lf 368677) (lf 8412670155297269645356) (lf 368677) (lf 368677)) (node (lf 7449747535) (lf 7305577260705321746440) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 7969849215037097885734) (lf 16712130791) (lf 16712130791)) (lf 1144000076588236828))) (node (node (node (lf 221195) (lf 1117015861950873696) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 1026926274868330560) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865737) (lf 6124985642184786214924) (lf 66526426865737) (lf 66526426865737)) (lf 3490077)) (node (node (lf 14161207443) (lf 1035944469373550616) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 1117009263874359380) (lf 12953559213) (lf 12953559213)) (node (lf 15101305049) (lf 7010510426915794632724) (lf 15101305049) (lf 15101305049)) (lf 3359063)) (node (node (lf 1302559) (lf 9371900838335818137628) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 1103500666968145956) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503516619794991923246) (lf 828753601236353050) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85763786211339)) (node (node (lf 127005338427555) (lf 1026915280154820652) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040845519) (lf 8191029983444245594120) (lf 16040845519) (lf 16040845519)) (node (lf 25502253148) (lf 882806693846089776) (lf 25502253148) (lf 25502253148)) (lf 1116987273641295883)))) (node (node (node (node (lf 1204363) (lf 1008911876090232843) (lf 1204363) (lf 1204363)) (node (lf 95668988559498) (lf 1035927976699035702) (lf 95668988559498) (lf 95668988559498)) (node (lf 48933972254741) (lf 8191102041038283653128) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203706269886) (lf 891820490707484740) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 81605370723245044590002182) (lf 1026906483658555416) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 116554004594760) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967005339) (lf 6272586616372495335436) (lf 14967005339) (lf 14967005339)) (lf 3424565)) (node (node (lf 47832447000599) (lf 1144040757645852696) (lf 47832447000599) (lf 47832447000599)) (node (lf 1144019871287656606) (lf 1035951066711900256) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15369789605) (lf 7305793440084505690132) (lf 15369789605) (lf 15369789605)) (lf 3457383)) (node (node (lf 12953297041) (lf 7084369473998944649260) (lf 12953297041) (lf 12953297041)) (node (lf 48933166964745) (lf 1103490773510832196) (lf 48933166964745) (lf 48933166964745)) (node (lf 811091) (lf 882806693040783396) (lf 811091) (lf 811091)) (lf 126450682494987))) (node (node (node (lf 11074084997) (lf 136347495497739) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 1144014369366655030) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 999900281473581064) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 1071978769453793374) (lf 3195149) (lf 3195149))) (node (node (lf 1187857) (lf 100060390408216) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 1117015860944044104) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810589) (lf 855785093665898508) (lf 1810589) (lf 1810589)) (lf 3408193)) (node (node (lf 1269787) (lf 8264961085922410414108) (lf 1269787) (lf 1269787)) (node (lf 12953526449) (lf 1103463281693196296) (lf 12953526449) (lf 12953526449)) (node (lf 16040911015) (lf 7969732112650693017622) (lf 16040911015) (lf 16040911015)) (lf 3539315)) (node (node (lf 11476967587) (lf 864785693569187884) (lf 11476967587) (lf 11476967587)) (node (lf 5436383245) (lf 7305541231908302716936) (lf 5436383245) (lf 5436383245)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543)) (lf 954848892238331932))) (node (node (node (lf 1630343) (lf 125351037157387) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1035933474257174592) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 7969885227341442498568) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277079) (lf 8191327260602071187536) (lf 3277079) (lf 3277079))) (node (node (lf 14027202705) (lf 1144019866924613656) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184567) (lf 1117009263874195540) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 7969669061156398088212) (lf 53332690018385) (lf 53332690018385)) (lf 3342667)) (node (node (lf 12684861595) (lf 1008892084880998428) (lf 12684861595) (lf 12684861595)) (node (lf 1613893) (lf 1103496267310956556) (lf 1613893) (lf 1613893)) (node (lf 7315742821) (lf 999900282413105174) (lf 7315742821) (lf 7315742821)) (lf 3506557)) (node (node (lf 125905692565667) (lf 9371900847131911159852) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 8781316786604770230280) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 7674737338654227218470) (lf 16577781943) (lf 16577781943)) (lf 954857688062918700))) (node (node (node (lf 1269899) (lf 1035953265466703883) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 1144019866924793920) (lf 16040452267) (lf 16040452267)) (node (lf 53332287234073) (lf 7010429357724455305228) (lf 53332287234073) (lf 53332287234073)) (lf 3260711)) (node (node (lf 1220629) (lf 123151745466392) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1117015860944044118) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7969741118750436147220) (lf 1859683) (lf 1859683)) (lf 3277145)) (node (node (lf 4228112407) (lf 85769021210652) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 1103492970520854566) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114718383) (lf 7453250302382673575962) (lf 17114718383) (lf 17114718383)) (lf 100064618266648)) (node (node (lf 1035927981531652230) (lf 9371981911925203976236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750363153) (lf 7969687068957837836296) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941725) (lf 1071957878195994672) (lf 1941725) (lf 1941725)) (lf 100064618414134))))))
set_option maxRecDepth 524288 in
private def p29348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ec29444418b7a110221ec5bd087910e62de8438887f16f421f45f38b7217ca0a6c07f02990e3e02f838e8723017c1c84e8d86aa3a327dbc0d91e313ed602081b09ccf0174733412780b6049a7d9c6a10d2b1cd434a4fb185ee09527d7c1870259024603e80cf01213eb60c584f103510e4e02f83929f5717c424a4fa989e2062c26d4fa79d36136a7d2c60306811b7e35d86de8cdb1d443364fa380fe06447cd4e7d83b639f27d0c1bd05063e5602e8f949f3f061c05e4e7f810239fa326c3e90b31027e326809e8cff00ec02c867e9f3b00fc0364f9b81be3e661f480bc80d3035c00d801500d101c602080709f2f02f400f81288caf1cbc32b4f958a7e07ea7c9c0791e613e4636486328c53014403d86291efd3e3e0a781a69efb01747be43b186960ec236ec7530db93e3606d80bc9f170a6c05e4f898a4e3e1e02683749e2b027c78a81229f0b017413a80bc9f0705ec03b80e905623cc2327c09f0c9e1c0439885789eff0f44028834b1efd3e060288f7f873a0e127bec54507213dee27d84068ca3194404f4f798a9a0baa1d8c5530761191e323809e8e731d6439c85a09eef01240884f7584420a7a785c00d013e3c2c310468d8e021a32786c0811e193dce0758f708257016c0954f7180b606540944f6f837e09627b6c0eb1ed7016c0c381288da71aec3694ea182d23a827b4cf451dc33b841534f219e42027a324c649013d3d9e19f82ea9ea702047a94f6581a20a7a789c1bd1e253d8e02880c10116019c31b86409ec309dc1904f5f85160cb27aec30506511ac63ac86b09eb70aa435286c70e9e3d127acc5f105d50e2e02f83e7069a0e2a7abc7470d813d5602c80d500dd3d4e0e2827b043d3d463a28f449e9f3d3c081810712e53d3e47c810911453d362f38f4b8bee1d143ac87569e931a84344c7350d113d1e02d80eb02553d162e085e68d7b171c76746af8d7a1aba7a1cf3f0d7d3b7676e84e28e8f1d243a34f418c9e027a377c7590ddd3cfe3ac86b105e13cf62e584c90c1d3cee18682f09dfb033c77e47638eca1d8c77346558caa1d4c31a4f3987d602f278fc0cd1e3d3cde01f81b09e6b016406c806e9e6706e429881f48cfb1d0433e46378e8218da096c05b02593cc6029809f1e2a0492797c2a703920bc2796c7650d5d3cae06e84fb035d3ca605c83249e4f0a9c792cee10bcd024e03e8092807b00f40d8463f8ea618fa740c5a10bee3a0439b4f238c623b9a781c5a11e061c32345c7530d153c8632387510c793c7e03e803b011d18a6369809f0c521942325c64b013d3c761a2809f070a192c366c7410d993c6e1a5844f07113c6601f8e889e2f020c1f280bc8d331a6404f465d8e82197278ac65d0e82192a34cc64d0a820482313c6270d313bf603e81691df919663a886589e270a0402e82bf03f13c4603e80909e1f05e4090466f8ea619ba786c1bf043d1b263a886c89e171d4c3244f09866e0c82783c0a5053d19fe0668068824f03ac093465f8cbe1cbc33f4f058ea61952781c7650e6d07ae04081ea8d03189c3404f018ece1c8e3ac87229dff1a0404f86270c9d07ae13e821a83c7078c00a81ea9dfb010c0474efb814a3be605383249def10d408b4ef59cea1792779c05f069a0e3a778c01700520782777c04100d518c63b186310eab1d542fb431f88d627a218ec31f016e0c72776c0b906411ab62bd861a8c5f18bc3564ecf85e21abc31887430bcd072676786ae838f071c0e485b68c5b108c37985e90c5a1d32765c4b11d953bae25984e29dd3170c2f24ee78b82183a772c4b113d53aee75d86ae9dc70aa4770c7450d3b1d6434e4edf8e8a17a276ec7070c5718ac3a385e49db71d1c31586c1065111562e7837f08a93b662ec85b905be17ca76bc7090c5a1b0c1954ed5837e01140f24ed38b9a183a35ec6310d7a0caa353c7650d4d1a7e34f832b0c561b02768c7631d9f1d9434d4ecd85523a3e2fb8e8f0d3d3b2e1fe84e09d93047c15b4ec783e60ad239dc73b0b413b1633a86f18e921bc2761c5d50c35308e61a8c2305da2fea760c6a3027a19a631686689d7f01942368bf49d7b019461c4ebb8eca1d0a75cc62b0d560ada376c6ed0def1d9437b4eb19d6216da75bc6751d6b1d2434f4295853a0a5405e4eb38b0e1812758c025004e1432757c5d308d2047c22b4ead85f21812755c27b04313aa627087470e921c1a753c45f1d4b102c2104ea38026009c1b94ea181d6044274fc111004a079a74ec2f70c093a6e05480b903513a6602f838a9d2f1b3c2a0c72f0cbd14e629c85410b6d3a5605780b500553a4e28d8e918bee1c44747c7490eb507060e081c30b6d3a3602f83ed071534ae2f8849699c334cc67084471a5506c606a8e88835706c405281aa9d1716e42ea85f280db016406b806c9d1301640364e8789f218121c6c05f069a0e32035c05901b201aa742c5f706521d5c3ac86be9d07171c24085e89d031d943aa4e7f84fe086a73ec5e70a2a39ee3a2870f8eb21c3a73cc5f70d2a1cd43ae4e778b82151c2b885e70c1a39d63a18e738eca1d8a738c5c508de17a2737c47d0bd539b62e385e89cd7103c208802a9cd30c041774e67838a09ec1004a7588ca0ff47304a5b94ea119c2358a5a94eb296423e8a749ccb399450c847d14693996233846b1435398e53e8a8708ca298a730c37f0751) (ReplayFast.packedGroup 6 0xc82410c747084616742f448118a161424015479f896641723b9c40d09491b861498f8a8d7b1ae41e5c07700f20bd20aad06910e2133c0aa85ad0c3215f425d877300e6104c1e583b309510f2e20a85ad0c3218740c783c9029905568348871099e1dcc03981550f9a0f2c1e4861e879705543e6906910e2133c3b9807307921af430c43c98afe15f42ac41558796214403d8075096e05541fc883906ca0f2437086f11d4e218a33cc57f0179055683488710976133c1e58851096e01dc03a84fd08b6055433c86750c3a1d1c2ee85d5102239b4444467985fe0f2c42884b700ee01d403c81550ce63cb417943cba0d221c426784bb0b7a0f2c30e82ff0f3e1f3433c860520c613f4198845b0916208443188890b8a17a4836cf570655418e8348871099e0f2c30c857d0afe187425d877300e6101405e818f094d1e7e8348871099e0f2c30c857d0afe1dcc03985598342066c05e43cb8baa22242ee881110c616f48348871099e12ec3cf87cd0cf2181483188850ab2187c83683cb10721b8423587471cd941b62cc81890662036c0d350638baa22242ee881110c61c943a3883908d639b21e5c07b00ea0fe425c83ca8cf301dc03a90590e5212e433c81548f3f16f403a80790f3e41b4302855d0ad615b482c887f20c61fc2836c2f920da0c04410479f8d661d1c738879e8d7b175444485dd102201dc17f86bca0b3157482c50778212055a83ac46120bd41ce03b8154a0d341a4442c561110941c67968672a0d341a403b807500f241c425684b3095e1f3442885bd0c0a0bec3f882f50d6a1a540eb8236a0e301dc03c906f8eaa3cb417a506d80ee01e4179506b85321662834c55d09624164833c7210ea9419603d807920ad418e394869720c3076411b505f9e9617a282ec07700ea055282dc3e9080a02f22acc07b00f215c42ac505980f601e42b5887f110a415e281855a8ab31564442505580fa033c05e505380260782828c0471e21413e02481e69d2f014c22787411d2e0492826c5bb03cd412e0198399070a3e4403350499c1a38441d28e0a9c1b0e641cf8e0ca08f035c038504582fe0ac4090504381da06140ad814ca083053407d84a4a07f011c049503d830e0cdc0d7503b832604a281cc3e909b5143628685b6a063036c8185037829e06aa81ac4c50c0940ce2ee861886b30d641ab85b6a063010c7e5502f86a20dca816c33d0c0940ae1f38392a05306c40c380130251409e2be8618a04309dc06d9020a04b062418d502381ae01ba7d9cfb30469408619b829ea03f3a3c155501d89e606ba80dc0250221406619c8604a02f0e9c033863b0dd6100280ac5930c09404e0c9827706660b0418d4f9f80b63e7a808c0b7034d16562ca8604a01f09ac325500d8176101a805c197063540260218f10a00703440229002a00f13ec695500585f615b412d4f9b84ee065c7cd50038492024a800c34507053ffe25a85f6858f0b3c16385b69ffb0fcc1c94ffb87e60e427fcc34d1fef0fcc74c4ff5854e3fce0e482ee9fe3197c0fa4fef82de05c47f54fed87ce101a7f5c5910c09093e128824f0c093fa61a68e989fcf07a47f2c02906e93f8e2dc86049fc3113c0924fdf883e04327e8cfd10635195e32b800c9fbb185c18e4fdb803607827ecc61706493f5e0228f109fab07040f44fd38c4a1a6a7e8c2850c313f3e1a283849f9b0cd41704fcb82d23c4212bc03b1e21094e12b860104a53f2602280cf049e3f1e0b7808e9f8b3a4428c4fc380763f0606780929f7f0a1418d4fbd8a4e0dda37dc6fb0e6d3eee0228fb981a63c427c1c34d06e93e0606980929ec70d341bb4f3381ba06a278dc5f71d3f1b141954e6382de0d4e0b8860486a30d4c1a885b694b7011452d4091808a024252dc25101251d9615a87618d4e1a6a3afc75b0e1213823aec0dd080d1d6639e87579d6a0a9a3a9c69b054d0b6e021816901210b4e16985af05b518a61ec8628876301ec1d8475184da3e0a3a4c0571e651d061ed8f1a8e7701d47b1473580923a7a399ca5b1cc51cc61e98f808e5f01240f0406780a2019a10ac0790429051603b8144870b015c1c2408b80ea022a1c1c05707050e2602b8388870f015c1c341f580aa07d2092c0530249048e02981228243014c090472b8e921cea38ec7490e391b5e3a486d68d571d2435546878e921a1a333c7490ccd1c463a487108e171d643ab46238e82188a323c7510c8d1b1e3a8872a8d8b1b1c36246b98d8e1ae2352c6c70d491a5e36386968cf31b1c33c466b8d8e19aa384c70b0e111bee38586fa8de71c2c37946e58e161b9236dc70b0db519de38586768e4f1cd4393471f8e6a1c7a371c7350dc51b6639a86d88e271cd438946258eca1892390c7650e411c663b287188d771aec39947038d761c0a375c6bb0dd51c0638087308dff1cbc37f46218ea618822fbc7610bed1d6e3af85f68eaf1d5c2fb473f8eba17da39ec75b0bed168639f85a08e6f1cf42d046258e6e1682006c6250019188e311800c8c4318840064f0f81d2014c7874f7d87ce3df2755c0811d55025e03e809683f301740fc43b381060eca100c05d040107f602e81fc83f701740fd41ff80ba07fa10fc081043d086604082188437020410d421d8102087221dc5bd087504be02d812e80df0164037408f80fa023a04ac07d012904a602d81288a53)) (q (ReplayFast.packedGroup 6 0x12ac4358859098e102422b87a8902702b405580811bda43fc19247d3896e041437640738f7e068c03981390ff21f4c04488130426223a409c07d010232c2405c2ff0d5b176c3564807845a32c2401c08300fe12fc25447d98fb232741da8c988fb30ee41dd8d668f7f342488647b186ca43723c6c08300fe1f64871878d1016333c40184af0eb61bcc40387bf1112131c25484bf02121ec23dfd0e3095e11743cbd09f09c51e360398817027202bc055808300fe12ec87f84a9095616b486685f280e71e5c684807321c61ec46678803096e201c043c5c520e901ce667879700e604e4684878d0f7e021c40988490972435c18690ff10b1204e109856300fa007c0088081096e41bc65881510226340a043c073010e21d23ebc5670f9317dc35283da810f214c3cb80731a121e343df808300fe12dc2b490ff0952224487580868f7f1f243df84b50f9e435c18690ff0fad1e363cb80731a1212ec09c87c9011201f40408cb10426204a3c0c36b0e6f1cdc379842089cb01f400f801100fe045c0ba430b8de61cda039c79700e6333c18543db83ba0a9a185c30b010601fc1ed84ad095e1e3474184a909561d0c42384c708121bdc75743db89ba139423983da89cb43e42b1885287b739b43a285690e150c2e26e87b105f21e02039d11100e64402043c4c71e4501ce87a81390f2e171c259808300fa01cc040807f0ad21d6c38587090e8a3a0c2f4846710ca12cc10990d71af6353c6588def06160c2404390c707a20f6c27251118f2e04e4259847322221bcc20b814f00fa007c00881090232108c2ce85e918fa08cc3a251138ae20bfc30d51118e9a1d6c73690e28f2f43d43ec8ccf0f2d443e25d90fea21b02ac05081a8a2171a7415447978efa007c008808100fe1f8408b810705521a6c35387970fcd442615486a50e9e17a2883c07d0022020401081e704b5441628a91038e261a82878c2f700fa020414c90f099ab040c154482181fe05d23c0d0e310161e0466a88212203333c40150df87ba193a6cac7011e81204e25688130b8e12f425d90df0ad2417a65cc229044632e2654cca9044a365209cc13905cd43fe041807f099e12a2410c4af08e61d6c39e86f3104143e63c6880310923d2c74141398272342617c8cf780fa007c008807f199e045c25f817499ab01f403f80ff020e05d42628802999f020c03f87b9897a43e209cc0a1015606a409c801f0022044443f41398f7204e43c087b110060aa435186f3096e1bb440347b98f72040c084878c8f731de408387be82731ee425a81388f73007c008811121ea020403f878d05521a6c35388470f2f174c08f8ccf056d04e6056802103f21e5c15486a30cd21de400f8011022202847448335027201943dc413982722f4c1588bca999f33541768cce90bb174c7644797803e004408880ad004207e40508e8921ea02ac041807f21fe12a425584c708121e5c267832510ba1ea41868cf717a6081c19f8d0890bb115c43582a9061a1a8c66d8bd30de604d421147978f2e0aa435186f31112108c23a87908f2f1e5c22b885ca1ff02ac05084bb03511bb620584630845115e25b85d3023e118c08284570dda108a87ec42321f70aa435286f4a1f3103425550f7802200840f050f58156007c09750f3a09a096a878c56d04b143be2b1821305ea155c39386b4a1db1cfc3898512a1d7204c1868890a1d3004401081e6a0cf419c2ab50e78c5e179a75cceb90ed1439615b862f8c5e1d3a871c563102543863b082b6a1bf214c2398874a1bb421421050db84f607140fd50d984ea4342119c69d0e1608cc15650d78ac6084c3aa8f2d05dd43560e581cd0b6d434e03c82611e8143460de81faa19f3e0417d8f10a19b13c426d50cb81b60cfc14f50c98a620e1a863c0e91e294316068823f0125430e2e4860ca183036c85fc189017942f606d90bb831602f285ccd150746344285bc3f5072142d60c48277066e0c6a859c32b21631afc857c69d054d1d8e3b187429cf739ec2f350ad8a061462855c3b9076a3202854cf4b1cd9429e644813518e1429617085f2a14703740678c86a143012408b509f8e121d6a7efc0391fbd4276040827d017919561d2841f00ce1954086509b8ada024a78ac0531e29426602690978a4e079a84ac04d0055424e2ef85b6a12309840db82230429423e0c680f3025d0d561f68354a11b063c13e831aa10709340688092a0e73ad4360506982da181273ac30d1cda39d430750598a021452444c40b08ba108a442c4c10c091fc626084388f9b03b40a641158236004c08a4155910a1fc433b807502aa41cc3e64885910a1d6c3f8c15520d10dee206843882ab055425f837a82ab0554444807700ea01e417d87f105ea1ad434a8569046e0774841487f891642021bdc155111216e4302855d0ada15ac82c87f110fe1ca434b837a86ab0d541c9508b8ad61812844c5b9210f0bec2b6860486f701d403c906086e30dc400b837aa10b1bcc3ad50838a9e21fa840c4bd081a10ea832c55f20c941fe377870f0a26167c210507d881a10fa179c30505e505560aa905d0e89222e0e782a682ab05547a2888aa0f70c1c15b50798e7e1c9c2ad506989721f32831c3cb0d663ad4154462d88c218b282ec6b107953e2e33b875a90e31bbc264870509c1218e1af843890a317042f4483984fa) (ReplayFast.packedGroup 6 0x149c1028ceea2b717ac2588ea8a2b338ac880c3991c453ef600e800f1f7905ce87f9100811f05cc04751498a4e43d28a0c01d001e0dd4845c5bb211544fe2e0860aa23f11f423288669dcf0c1477350c7885612321fdc395073a0e6c02c83fb22a231521ffc0b5003a0eca1fdc79d07f612341ff484f82f2431a1ffc01d001e0fec1bb85270a920e741cd879d00b24524607913f00b2017460e912f07fe185c8a0884f110e17ac3a68709223d0ffe02e8059183a186c2c7820318650fee8aa839d07360fec1ff80b30162016c02c801b0b7a45448a48bf5227e181c84084bd0c0a21d45ff807702f2456430b821f18920bb4614515980ba016460e804f18de4504137864ea25f017402c8c1d00b62fd42ee86130bb618548a0912f1891455e0ed82a69dc73b8c2f55155803a003c8a9c52306e945463ce8494a29b1dc478a514ba27a30e23cec79d22691a7e34f82a8a26f1bbc382911f895e138a3cec79d0be243ac02f800f003615342a791110f32079c0ed8da0a22b016461b50f380be43cc1ce83a31a3d43ce02f805917ae0e545ea50eba296016c3ce85f10bda017488a82d90b6a0b4c17f90eb08b643cc05a80b109b6447c418882d10863cf43b3876b0d621c241788eeb027e1ed426284a6a23f447c02c839d187d44563ce85f121e6452c89b9115073a0e8c02f805b1ab2387c09884351a2544563ce914b0be216e402f805b001e006c3ff882d023e153c6ac84bd229a0be4302854d0b0e164c0f39114a29b02c405181a8a26f1e742f8805d00b2305489b87ff229a20b289bc79d0be2017c02c9137229a1534407914f86fe30e28a6c11f0f3a17c402d805917d5452e247879ca27b0e741d18e1ea25f0ac4407512d873a38ba87ec1e7101b15bc302479d8f3a1e142a79135101a1e4c02e800f003644b40f3913d040a081c19f8d9a901b1e743c980b101460164636912f035e3b6402e8059183a016c5fa800f003643f40f38c0f040630cc1998c490562076c406479d80b21e4c879805d001e006c8a4912f227e44d43ce8c1d0a9e079c607820318660ccc2c78ec28f3b3b6402f805d073a3784032854d0f39452602f805918da0e7472e4d35888e34d2825c3452095370e02f805d00b230646c4cd890412370a8a3c05f00ba01641cd83a718313f4e7e982a6a1fb152c87e5145840608146195143a2060a9a8a0c05f00b231bc2988c5ea27f02d405884daa1e743cc89a5133840e04dc673510d97d204cc5e750f3a266443402e8059001e006c8798793183a153c0f3913d9b160cfc1048dc4a277017402d805922762f9409b8cd2a277017402c813502662f2a879d0f30f271e4c89d885b08fe20b289dc46908da20c23c9c7930f0a11943c75139909e07cc40050f3a21a0164007801b2272319c2cb8c33040643cc6075139a26644348718207067e384a70ac5971c291e763ce877e97ef017c02d805918da2fdc2238c6098970b7c4028335189544de40281f30a9a218289ac0b1014606ba899d10d00b244bc61f910d225e016c02f8e3b1c5e357c1cf8447105944c643081f3100944be05a80b1225d44b605a80b100b644b48988135225e357a898c0b5016238ec897c5f30baa136a896c0b5016201642f985d509b630fa895c1f50cbe0492894c019001e045a893c1311ab5449605880a3224706bc17c81a89897016c02c8bf70562312a890c1071089447e02f8e2ea23b0c1c769911b86524466362876ca21b17c4886479d83e61e723ddc23b053d1dd63dd8774a22f12fc302510d816a028c2a784072219445602c8837220214c487f8c40a21b02c4051910d035d44463ce878506fe1e3a886c059187601746e7800f0036081c1028dfb1b4a0a640f2510180ba016460a8dc10412361a87fc207040a364a87ec7ff03e620da87cc2071bf143d6007801b03cd1bee2e786fb08a943ce2a781e6a1d7017402d831105a5438e05a90cd8146101a84ec107111141d62fe90f2831b06340944f97868a0e5c1c14f23822e0444780c4c508713abe1fa83929d0715148684e1d817202a40d74def8bba186a6f6c1c703f1365602981811e8134261ae85b69a07099c0fa4cd181ee04ba64ec0570a6201ec2a981b9193a1a3e10a868f0d7615da64ec28d193336542bb489f86de01242944891a0da17aa43ac1630f9921ae082832b08461bc4360486587e20d741d948598e421a6a429c853113e041c4b748538206042447a47758eea04243c447bb8206041c3dd484999da33c42238cd0908f016c7cb481780ba07ec01080bc9027161c76147fd8af61fd62ed86188f9f15943e746f58dea1fce35282aa8fcf140c289459d8b3a43f23f0c5dd062218723e7c3670a251f16253904321011efe0c4909c8aab1554780860a8837167c20d85188f5b159c0ec828b04711ea602380968f1b30546e483991b951df66df8dcd0aa637523bcd0f100e504e61da8dc880e704e43c687bf034601cc3bc87e70efa17cc3d487f48efb1eb4041807f09161f843be840b08ae131c27b84a88f5302bc05680ab0bae17543f98585064a1ff43d0c573061a38723bcc139034643d43d087c50f9e084c0408779023e353a3d0c1390f52204c109808300fe219466784bb095212ac42984c70812115c3d04813815a02ac0408ded10260c942ea84f70be51ea61868ccf0976020c03f90ff0952))) (q (q (ReplayFast.packedGroup 6 0x2f1c2f88493086601943c7844f22b6359a5e3c39d0cd6216c05a80a300be3dec8ac486196fa348a335c01d001e0dd4619866b0a920194888466b90b621842f8800f003a01641b984351866139c02d8bc7089e116c3c78867027a19ac3a785ea986730cc02f80591a622f5a676c15d1e2130ce729885a90c3218442d8b7d89f6438a439cbd11a260e7468a486190b621847298d1490c3218402c885b073a394c5e8486190b6017c7298d1290b7216c00e8019001e218426184c106e62df408c887297bf17142f44b7d8032003c08c805f00b22df45eb83a51a3d2df61cf839717a92186871886090e7017c02c8bdb1a520e64692486190b621cc4308b558162028c0b681a890c3006400784c30982044a42dc4e700ba016400d8b5510c221cc5be885b17be30cc6338c1d072a31548b48203181d2f7e26384fd0f25216e02f8059098e016c62e8c5f17e2137c22284fd10b52df602f8b7d19de2f7c1d38c69840e383a5efc05f19de006c72c8e11074639348b4820319d92df600d8399073e0e7472891691cae36e2430cb7d16aa21841cc839f17be31a41038d0c98d30e7c1cc911f1cbd2f7e88f805d1cbe33fa5bec05f00ba2f7c67d8b7d1cbd2f7e5aa886100be2f7c6858ef720912f7e103886190c232748948fea90c3139c02f805b00b22f5c5e38bdb089e0e5c5ea805900ba2f2c02f8bd7003a003c2c6837517be15244304c59867618125aacb550b2e21ce02f887318b234a41d38d2698b30e7c1ce8d2e90e7017c02c887317ad2d5664e8b5490c314c44304c1f80be31a45eecbdd073e0e7471b4bdd9c5a0e9c7154b5580be40546168c590b2e2d525d5cba9074a2e7a5aac887073a0e641cf8e50910f2e9c275c3a3173d139e5ee84e7110e2d545d5839d07320e7c72d8c1f1caa13ac7284e5b97ba221c5aa8bab193a396a8afc019001e0bec08851538ace0774156851ba206146a72dc399073e447c7f58e5aa23f30b45d14e5b873e0e641ce801d001e2ebc72891530c092eae5ee888716aa017c00d8bab19de396c1d283a71c9645a41028db29cb7017c72c83a3223e39325d5c4e717ba221c5aa84f31755393e14382071b852eae02f8e5d17560e941d38e4f1cb6307c72fcc9d1fd5385670a8e5e96ab221c5ee805f00b22d548af8c5f18ba0e8488f8c4ea2bf01648af8c67072a447c62a515f80b20e6c1cb911f18a5451e3b18f44a23f307c77bd141193b0064007816b022131a602f8059187230f41cd8c3a96ab2f74273888709e62d52047c0a3001e023a62cc05f00b22d4c5a683971695312e05980590036088410c8c4b1766088c5da4c579e4a0aa2625c225045a3002616c01d001e16f42dd837696ab017c02c8c6d187e31841cb8c5716aa307e00e800f086e0dca5aac05900be3184636839b18d22fdc02e8c1f16aa02c4051878f0906219c62581a702d63faa443c4e717ba01644438c2d09de13d461f805916aa3d642c8911e985b221c5ee80591dee30b463483951ca6315a616c4f109cd30961e98059228e3094133858707fe164c62c8c51193a30b28a3c0b3003615b410c51298032003c894512f8166028c00c800f053e447c894c5bd022d319663283bb17853bde443805900be139c2788c60910f139c02f888707460e6427d84f11cb5221e5ee888709cd394e21a91289c1b00740078372910f00640078ef700be221c1ce84f11c9d221e27d84f11ca5139e8a8914717ba139c1ce839f22d63832273d14709ce1e7443b80b50162016c02c916718da2fd4443915f10de216c26d8453225e179402f805d0e8a1c3c436857b0a8d457e1bf885a910f02d4051805918aa0e544434e0d87320e7402e8e511bba165c1038e0ca28f454402f8059228e459c62f5147a28e02d4051805f22ce39341d1915ea28f139c3ce8877228e2f728b5c05d003645aa8b3c4e70f3a459c43b5147a28e459e235885aa28f02d40518407003a003c1b9843519de017c02c801b18be45a4699c20519d933be02f805d1bc2451c6ef4ced9b6a0e9c6d94bdd80be017402c801d001e2f7467d8bd719de349c67690f29a63017467d801d001e33b61ba8527040a33b2677cbdd00b2017c5eb805d19f6165c1038d0a97bb2f7469890e307320e746774d3197ba0e7c1ce8d3109e613c46974d319a6613ec6984bdd80b22f748b3879d0f2612545ed516780b2459a0ddc1bb0c4945c62f2916f8c4a1d0a8b6c4470f1d459e27884f310e72f6c1cd8bd890db0d7c27f851d10da21cc2af8512a2c71b3c36685410c96000409144e789ba139a88fc019001e181417c81109cdf1a84344820c910f101c63346678a06157c28a44e7910e0ff43ce911f09ce1c1c3a38667027a39bc3d251618db61d3219cc5930c0a0ce4175515b8032003c7f5811105f20baa443d15107fa45841cf915b110d43d60e782ac8cf71b7433d4e5780ba08146f14887a2c20e7c1cc90f507fa1e7402e801b22ce221c8b18e5722d745948b4c527209d395e728858d1cad459e02e801b0a92413c8b2d165040a08246f185971b8945966c58db9040e165c6cd5163873e02d4051805d0a62101c6f151618f3a447c1fe805f00ba39646f08597040e38428afc4071cb1457634e82aca1eb0ff405a80a300be43d42038d26a1eb0ff41cc90e319df348c8ae915f21ea33ba8afc05d040a33f28aec05d19fa) (ReplayFast.packedGroup 6 0xe4159808f026213cc3c7844f00720e741cf805d1bca081c70a458b8f3a1e921fdc0b50146101c01c82b3073a0e7c1cc8e5100ba378c04780ff21023ef41028db88567023c1598039026645b2159c05900720fec6338395056631521fdc3fb007202d4051840700b213cc5e38c6c87f7016401c808f01fe02c405182b318aa0e5463383fb035e13e4279844118da113c89043fb81fe438c27c84410ee10ace04780ff0b1509be0af84a882e7023c02c817304de0acc098813318790ace137803900b601645f5839f1ab909be047817300b200e402d826f17d60e745be912684df023c0b980390162028c02c8131056609bc2278c3f09e206bc87584948567016401c9115072a2df461d426f82e6023c09880b1014609bc89a81a709e2013c02c8b49003a003c1b983750856148c302815f094d09be00e800f05660dcc1ba84310a4609ba159c173011e068c08187c084df05cc047912500b204c45a4860482e701640b9808f00b62fac071826f183e30ec01c83d3072a30dc1598181089e0fec615872f0cb63c145a480b101460074007837306ea105c21885230a4e40b460280371f1e04321fdc05900b62fac02e8c1504c6032c8a642b382e6016401c826f18760e5461b8c1f08b6017460a805f00b630fc27883fb0f3a21dc159880905a60bfc8a3887b0c2e185462082d90a6216cc2a3886e85671e7443b8059187e016c5f5805d182a017c15882b3186a451c2f2887b0e8a185c30a870f188214c4437886d0a8d1cbe0b98059007209bc61d8395186e307c22d808f00b62fac071805d182a017c8228c3509ce30fc27883fb0f3a21dc8a3887b0c2e1854620853110de151c2d9886d05b21c4c404874b05661792137c173007202d40518059080e13ec2798c3d187e110c3c7417380720e7402f805d02e645646e78205229236920b9c039073201740b9826f1b9105ce2cb914902e5139e0c0844f024509be2cb82071bed00e605a80a300be00e4273826f0e5e44f47bd8e2a8e5f017c273803900ba372c007801b040a425c6d0426f8072023c02d805f09ce35640988bdd1c5a438c279826f1c5d162e00e800f0239139e2c580390e5e4524273476f830204822c5c03900be1dbc2c585f1092a00e402f808f0ede162c27b85f101fe41f4249476f8b221dba3b8c1a30ee91dbe87184f900be1dc462c876e8ee316f48038baa8edf1cbc02f805d0ede41243b882071bc11dc602f805d074a081c6ec476f89f644d2397c33f0b2e3d6402f801d001e33bc2c583750a4e34ca2c5c58b074e0e94725458b9c9a0e8c72c44f5860a451a273ce4f00be370c225c2051b2d0d260078fda84df11143c7403980be01640478c390072017c02c826f18be016c5f880e3016a028c2258349080e31721a4d13500b2017c02d8bf1066a31140bf805d18320cfc617826305620d2406584e71e621d4403a8bfd02ba2efa273c05900be0f441ff8c5a88a3181c191444b80be01641378c5f00b62fc42f880e30692068c175434980ba017c02c8c1900b62fc405880a31f5a069c0d48c61067e0cd427d8181185e311462e826301960ac41ea87711e6109be02c805f00b62fc4099878e8073023c02c805f01fe007400784e718ba00e462f83a1189e04768408372818702c405181a6809f007400784c106e500e602c805f09ce3174061805b17e230e45a68039023e047427b84f118c217c41a486050ada0f5402e805f00b23064228804f04c609bc617858b18c5013e397805d00be016460c80b3009e006c325867d089613d2397c0b300be016400d807909eb086461344518146017c02c800f018a024c5df444b8372099c0fa852b0ad6154201cc45b00b2017c2738c5d0186016c5f884f709e231840c0845108960f5427a805f00b230e45a687a5007219ae302834986760baa01cc76f00be016401c9155189d00e602c805f18ba023c02d8bf101c6017460c804f007217942c98743185e06ec13180cb0c96188c1a4862489eb122c3c4805f00b20074007837306ca313a273c0c300b2017c02d8bf109e613ec630844518bd10ce2d8843e8187016402f80c318710e262f291610755030e02c805f0f263eac62f408f816a028c04784070e5e19ac02f8059018630e461b83951875030e42d8fab011f1cbc335885b09ce017c02c808f0186313c5eb84fb18ba0b6c1df8bbe818713d4219805b00b2030c5ea8bef030213ec5aa8c2518a5030e27d8345072a0f7c27a843300b2013c3f188610302113c5aa82db1786164c61880c30da60e24298858718d5030e03a82630186194227ac019001e13d426084c302261f8a430c05b00b22fbc1ca8bf28fc701648798bd88867016400c800f0b7a045c59f408f8e5e19ac42d84e700be017402d8059168a306460a8be51796305c2278395183613d4430860122be10cc047912f0fc6312c609486180b201745a28fea8e5f216c02f805d10c2342c1d1872f1b96377c634c4fb1f551cbe42d872f09f602d4866872f98d2342c1d188610cd6216c02f8d27110e1cba5aacc9d0c091cbe64e860509ee2d52219c5f10032003c00d811705d61cbc2198e9c98d3342c1d1886100be164c2c88c689a172184335885b00be387c68f8b9f1f56327427b860500be01746ec8593040e382a619c74b0bd52f1e227878e90c30e741cc866b10b6139c02d88612252)) (q (ReplayFast.packedGroup 6 0x15b48354edb9db6179a73dc1db16e11f9e2af8e7b0fcd467e2588d6aa33b1c4c609519b8ace1c2a8ccc1f90a8d465e1b590dc8d831c4436051958a06076c28a51938b86417a8c8c5730b92182a83fc36b20fd463e083859ca31b1594385518b88e629028c4c5631375461e87d8428a30b04248c1d11118b514ce1bf846b0bd21d2c38f8532a30317443124e0b8a0a15cc705517f8d8a3d7a8bed0fb111145ee2308477155945e606d9011053d45de0838898a2eb07748b9cee11cd91bb687d86eca2df175430c516d8a02441688282a6a2d745ac35082a6a2d7140c3898514a2d317447a65161a2524582684c35b1a11459e0ee901ea2c345041d951298052005c8945141817602a48a043cd81120f328adc1dd011208da8acc1090ac23b328a6c5650ad227da8a4c5ad094d450614f8e2ea26f39e411b512f8eb61b941e6512986ba0d3c397512786e614a2890c1090b3925b625a84b9096225b288fc4b912e9252e25c894aa22b157c6b551118fe61c5a879c28704a943ae1b581728b3b16748844e5f9cbe254a871c2030651433e0848ecca19b158468550c98b86179a860c3b31c5f0f9471750b983b64162856c10918ad427e1f283b2a13b177430e509b82120aa2618c5611861425e2649137111142168428428a10f04242ce90798ac2417a83ac56520bd41c62648796a0db15843854e9f9d3e1db2418c01d1061415e281855f1d233a4428a5045a0e20f2a81ece550bd140ce80a8ab90906242a80ac47d0902239a315c6b30b8218aa803c2f71fc5218e22d88629a370c0468d4fdb803a210a41ec01d1079206e00e881a99df17146774fc7831e0c827dec027002e045a7d5c0ff05513e3e08382a89ef7157c82b4f0585d62dc201cc5050b8600e277bc3051e8a3aee75d82ee9deb1bcc38a4ebf8bb6151a6c4cd890ed13ade230847715653aae768860c9d2f3b842f54e75a1722f4272fc1f30571396e08f8ebe9caf042408388a69a5711d46954e55a2ba1d12729c5d5204d370e2058dc29c9f005c0f34e2f87e21662316c40b0c59385614b825c9c1f02dc0d74e0d85ea072415347638ec617a2705c37f0a6537de1b48ea69bbf3a642a34dc3821218b62e2862c9a3741b47364d0f9a1e346c3048d189b131d1c7a24d71830a069a6b7c185017935ae3858f509acf11c42398ac68f6b00743da4d3d8dea10a2699c01d105134c62ea861c9a5f11c4239845d156934ae238845d11c534a60c281ac9a4f170482f4d0b9e9617aa681c5c520bd33be233905e9973173473a4cab8bf241d2654ccb9195132960c08e968c5303243144bc78abe2f1a651c0db20793286257909c993b034c84d4c6b87c24322630c2772181115e205845687630f641d8474984d61d223a0c0570e811cee016873a975701345d54c5b8abe42b20c6c0f30319312e1838ed2911312bc444487b81a6433a3f1c53b0fc509161228c4b18c2024a3f6cc5b10f601d403d856d0ad61fb40f18caa8fdb15ac2b687ec98c70ecc206834f087d21ee2b68c5b00ea01e42b5887b0152312c1d98029002e31aa43dc87b18b601d403c856d0ad6078c6314c6b83d2318e3f68ca290f715b443d8c61802a005c10c80bb076521ee744856d10f600a41d980bb043521ee2b6887b0ad6316c03a821903d209cc3f68bb31942081c6524c5b98b6033c2b6856b0126011404a87ed00ee01ec0ae8d7098b7318405483b30052005c2b68c4b012e15ac0f48c5a98c315b404a8093002a005c02283b30176086462dc07700f215ac3f6815d1add1fb60ed81d70fd9312e05380a9043200a41d94c318a0a41e2616ceb70551309e0de81f88ddb041c3764c25891617ca60fc3111bdd304e0ec856720b12ff613a81fe97e7009400981e697e3033c7e34bef837a07f25eec0d301292f660dc8d0297af012408c4bc786d642b25e1c4c108752efe2e785c50b962ce212bcaa302122582066c0cd04ad2eae11d8527037e07925bec06512492d5625d8b45881a129a5a0c1910f9920262e08808967f14f4757487b838a3aaa225cd89040e112a43bc32120660c6a437c1d703b624c2436c56d053d218606d81a7035e0a7c42dc4c3210d1f8e2d585a50b62071c13a81fa8f2701dc07481791e1519ae231846908de2ba219cce9d034d0ace03781b10152005c74c41738aca144a047c0b10146056c0d44039a2de179a00ec01d011e00e40b9839f00b60e746b5805d1a96165c1038d5482e7016c02c805d17ea2f941cd839717e62fbc2cb8be92292013e1018be2803b016c02c808f02e600e400e800f009e19ac19c8b4116fa0acc3c98d2a867302d4051801d001e0e6419c84070fc60aca335c04f22490ce602d8c2d16d1013e27d808f0cd6016c02c80390566013c8a48be2809f016c04780590cd605cc01c82b3185a013c2f8833917d201741018be48cd700e404782b3073a016c8a48d3d00b601741028d488567016c4308399073a359a047c66b0566023c0b980ff1f5617c424984c120f9202677a860a8fc70dcc3c9c3750862148c302466b856605cc7068793091610c4616801d001e0dd4291866a8f2710c489291408ee3427c274472f83c214a2228c5bd0b7212321fdc57906661142159c3fb00720acc1ce839f07321cbc728804f00ba447c0b980b30ee2384c2c986052196091c8b2477180ba081c6f1472f87f6) (ReplayFast.packedGroup 6 0xecc0a58e94a0f70a9c3b0907aa1cb0c148594d638b8243944284d1d9ac6347294dc2131fe54a662ef8f810b6d284e1828a12a52f158457c52478ad208e28f7c1d7248d475e25891d6a1ff075c7064c2b9856301487f8d86a3d747bc8f55295881a49da949c1d704154a161828a709b130b64693c0f70b6d2a0e05380a5064108ae7a28d8909ea1d1454192850d3a0a9c1158d26a51b084c59d523982ca18128c9c9e7099227c22aac55510113e06150928c9407011c7c0460b93be280c20589e88aab13d42aa431f863e28121dbc9f3076e155427a8a010ae627f22aad239137d0ede4048a0113fa182c4f891d50a0a17241db855493e727cc50289ff23b612c48c95291814e02a42c24a03940a280c01c89fea4cb0d4c932528f93a619aa932c0cf207d30ae9328c2aa51b0a8c015527587d2101a3b5c28303f5184630888e109022a82308c47b08e62392305c60b0c2217241828a94876f1dac3848e73096213841db875495132a2493a8a9ca5171314944c2fb21150586262840d0956058484051fd896247f2509c30d142547f61fe84e886a70bec2b585bb06a541e61758a9b9ba2369c1028c3c8cd747f43354a83950a15cc5414a89953a2a2454d84b120f14a1e0c98320a323101c2cc4631a50a2a645438a95232212c42b08630a50b3d143a286b105e9499610482031829486692f92649c6b332471a83b91c6d2bae942921915d54a1656a8afb08e22ca290cc47708e62b026b1d2191ac54a0e18282eea43304c46244d2b9a564862615cdc121fe30aa940c2a506a128261868a088d571aac3b4527f8bb249ea93ec4c31fc503be07780f10b6d49ee15182d4a4f306241905277897e12927f9c2a7060a3fca936c3fd24d949d62e18a96a4e707cc590527185d647da937c5c3161d49b61b284711ca144fe26186049b13362489f526b811a096214bc2fb011a0a5c12c5267a4d6499c23c845f121149ae57088fd08da2aaa934d26b24d211e422f88d2a4d7299c52b846d11a149969328a70a4bf497c230925f08f6234a934c8cf08c62962933cab708c623ba92dc4130765496692d925908f2118c55a526594fa118c46e431f863e2742589cad308d62c4a931c477090623c2930d261138a120c458526188d611bc45648638b8e218a4e9c9d308ee11844e249d393a611ac4e14eb79d6e2a9c2358adca4bf295c2358a66a4bb249423c8ad4a4b72b7c47d846d15514966476845f120d495e4ee89e708c622e228dc51b054d495600e87dca4a71724586525185d60b4a6dec1dd13f936de6c88db70aa636f2927c4fd09a61562926cd8d1b56154c6d1514383ba450a6abc5f11aad0f261e48618a49712d45715249898a10ea8dfd1bf2151460e0ee9182a37f116c8df843aa2d707748a3c55f22d53f9e0268fe68ec717043b14c33986614527e9c4c9228d218e0ee85671fa610240ee85c7054e1a8435287130e9e146443185e8a287450c62d524780ca3012922c5670abe2802921c4b5010d30ce3898c32a2e3171c8b852418ba61cda91fc40b232f157c8cb4f5786563d5c738523d8afe067c05e51fb86d611748fd472b8ba61caa91dc6db0e293b460988d549d3f3a7c79e4c4b98963b4415352398ae626f291bc5030aad48d60ed916aa46708dc34b8716a46341cc154522f8d3a1992916c1f30a6948ae76183f71a611d7e1fe875ea4533ad48e65227820e3b328a6c561229948960839186a433486454f846911c1486e90d8aad08c62392911c0b9080d488607b812aa43f1afc7af521da2fe17da90dc45f08f223fa90cc46508fe23c2438c47110e23a9a6ccc1d7051636628ebc3fd23ad47c68f884aaa42f172455846ed820e1bb290ac4090955484e1f783b2a4230d947534e9783ae3a5a907c47b231d4836263861ca417171c7a652098ad215844ed52079f8205d2849c01500520dca283c5bb0a0e424a902c4b1154127be2b0856913dd48062b08ae6a3fb48048fe517b88e645ea901c5c70b8628b2900c47508f22afa575caeb090223f28ffc28b065147f648788ed08e223ea8fdc40b21b947e600e87849a5f47e469791ef0cd723ec3358adea3f347ec8bd91f8a3f72b5c574846b154147e655f845f15fd47de09482d28e5f00a400b85090e5d47d61f783f122dd47ce24a8438a3e30fbc26d51ef8902119c23e88e2a3db028405581aea3d747ac2378483155947ae472846b11fd47a603f807d02e9479e2e385c5141547960ba80cf035d478e17f861ca3c31a948efc4b10bed47761a783b2a3b715842b48a02a3b3119c23e8ab6a3af11fc3b84d278962349a8eac5610ad228028e8c40923a1474e2b58fe2a237446c30651d19f5610fa8e7c1c103c120860428820a39b075c15351cb8d7e0cb27c5cf8b02b1425e22e9096a393132477551c7845a0ab272ace550bd54716233847d156546f60ee91bca38703442cc51c180ca04f28dfc0ff1d9946f639e91ad9d6a1c4415591ad0a3146ee08191b9985a055a8dbc4bd081a10e484091b5869e46ce0258374a2c315ac8b051b183ae27ca299c5050a6546be4e3846b13c146262af9188a35b0d7c07f843ea35712e4258898a930b12c44c251a981fe42024a7c4b10972253a4c2c4b91309263625884b91319469e2588b1ca34b12f420691a3809a012421f51298ad644a28cac55f232946860eb8234a0d7)))) (q (q (q (ReplayFast.packedGroup 6 0x119c2ee85e90e861bdc22c837f0ffd11262ee85db098e017c02e805b081611246a391390b5a3ab2404c53110114a5600e88428f4f1e9c264878ea51b20c400e883d0f3a17544214ead897a0ffc2524843905a13244214893898a3ab2433c8930992219a40cc80509922062937c4af08e63b72932c4b7085148de02f805d2463372c2278dd2a3a31a74312870b095a4742908cc150a6230e273ec5010b86159473e4433886614a28e5c55f246d0dee25e837aa1bf01ec86f469980a61a62834c2f920d1458e0299162a267081489951c7874600cc033484f80ee213a119d1c7046308c411991caa38f1c2c39e86bf1d6a471c196411380963a8c08952058baa18641428d30a3ff124c5cc45838bb6160c30d51e1896a48428efc04b06e53ce606e8f38a3b3069481c51b18206442233cc57d0cf146862bf861ea1c7134c81350b184f242f281cc315062602f27e0d23125413ece68b8c3d02623572148c25d04b60a4410f4e15811a3852438c4af10e13d0e71d844f1c593c962d985ab05ad3aae2378483105d383e3378634997b11ec23b88e2995317047e04bbf896a48125aac3e5080d2c4e262908a807300e4587c2fb25612a760538e0e94ab1d742cc49ff94aa2a724dacdc7040a30d245dc50b19790f065df926e863f096c12e8293043d00e62a4803884570c1475582a6807316ec2b592b3097e08ac22d831f007244fc8b083c0807300e492c822a878310348408163095500e611583c1117616ec2b5831f08b644fc589816b1786102401c8acf08d62c3a45dc3c124ce08aa1e0c31f0456116c2b585bb078244fc0b59080846b084c11a471d83ae3da2318c4f30b31182e7a285558e9e13d636292a0878308ac9598f450e9e1b141a9d2a124bd0c7e1158353063e13d48ec8b232362170c7924353a5660d4c81c91410e390d4e8f5822b8a9208ac8ed84bf2566458487183c11d2e27fc4e889e90bd6182c1bf874b06a61b6445d835f075701941d543c1953a2814946828b03ae3ecc8e6422b8c6212fc959916121c608ac1af8353881a12ac0b1843e84574acc115916121c618c425f83530aaa1c7420684ab1f82058c1db83c1060a075c5aa48598426473442c85568aab4acc8b086311952155426392948c634acc31889b51e8642c24dac8510e9e1b1465492a1136918c695986310e3a3d0e7a19141860a3f1a4dac9b506ca26ca871c5bb0ad644fc1154631897e4acc8b08ca90b8217a43a286ef0d62155431884c70952398609f89f287830e3c5318a9503ae15a415386a10d4a1b642fb83c114f92d56153869b1ce63cbc307813f098e2d521e0ce6106fe0f041758cc2a16327741b289ce9f8f075c8584f4394e2075c2b484b50eb132a642889b98e8a1a748e64631936a26cc25a8ea7136d08ae11591db0c6226e45024631a3b618c24dccb2903ae103a318c5eb1a161d14258869d236113d67e38b28881f12c43ac43b786da103c21f422b8a9208ac1db84bf24c908ae1db92b3097e0d4c115871d207213d4953863089eb0c1420684f5095604fc7a18dea89eb149c8ee80bb01724ae41908ca921c508ae1db835f256612fc8a0840d252a12ac263813f09ea21443a586d9045626e28c9c22305dd4506959856b22824772871c3051fe6438c35f86b105dd438e19482ef045e1ae48ef4d9987fa366281cc9c1150e3f1e0eb82a70ad2478271ac5690e7938a610882ee937326cc4de89b914ea26da3b4c30521611c764e089fd14020c142e485050ae618343b387690eda1a7438e86c5054e438c29a4631a5362c921dbc631256647546c685f70d2e0edc54e8a05251a0a2c8d04deb860a47fa1dbd2b30c6215241db8d8d23aa379e0eb87589b1b12d42588ae8997b15ac9574cb5a57216621dbd193076d201e6f388071b191dc62588770995b385c71386091c512a0e5418deb197a08a46cd4a898ad61662541ca83044608b465a4a83995a08946c849f3860a0bc2318c549256617ac3188a8922fe27ca318d2c5097e38d43188a8309e918c671a92c5097e18c42b888091507131c1374631a58a4afc25f856b0b32488c3189039095118c695f856b0b324acc2a4813f0c624b1c541900d1f8d4b1e263848d258d38d62dd92b3258a12fc7f58353092e0bac71a52c785d64a7a962d2bf1c5f15ac71792bca2ff45fc3a751b1a3620a9a961c0a1015a0a7a95fd2b325724af478384bf0ad616ec302815f257d4b06139821aa57f136c25452bda2520eca95cc0bb25714aee10982eea44702949114cbf9bea32fc1168d9c9e0f02dc78352b981520a7a95bc1bf043933266648e37077e38928c8c0a70176464295ac2131c19414e0129052a5670be4958c56b0b76445a957c0150052449a956c0e302454aae14c825ca55309f410f52a783ae27c210ac55304294a96203906aa5470be4845503b85b240ec16a51f3898a47ca932c40d23e5494e61e8dfd040e37427e0cbbf24a51cbe14081fa86a70d4c7e0872ea473166414285848c6318c41db472fa4ca1cbc2b585bb0a5216c425f923902ba129a91cc4bf242648e2318c6310456084c54c5239a47212aa7e0c0451f81051e0a3818701f94a369468a0494ab0c0452a52a1860a0caa858d0b123fd1cbe1a992650ad61cba74ac4bf1d294a7e70d8e3b0c1238f274ac41502963a5494ed21309553a5625f9277094e) (ReplayFast.packedGroup 6 0x4bd6205846108454a9e08492a6a1c3040c766500580fa02048024f0b845208946734bb789663c6a349c5d3023e43820a1c563046a1d5c34941418282050c7854bb59e920a9a5d9cbb525ea2ecc1118bb6a5eb08941148c02a5e712ec2554c21804600441ba4bb5976a30041168c209cdf39bc15552f18052009c15252ef8ada3f8a976c4c525454bae2b092e989721c2a91ac55f24694b9e2fa929aa5cb12cc38552e38b7a4b864608109112d2db6188877896d716e42de849296d30e745d44b6596ca2dac5b480c9209521162b2884496cb2db42cb8b64a5bf076c57852d18b8e3c9a962c1db03ae27aa65ec1d70b7616f465e4e7b8d921bf265ec1db13ad06867aa81a08cd716ec2de81db15c5068665e81a108f6120409b85b90b7a2d2417592c503462b5a0d0c1370b7216f4968866b0b7616e42de81a303420bac20f8b4915e23cdc73d52d1820e4b420d0c5b903460bac5c88b49034201c265ec5b9120e16f465e88f09f233e443c752dd8ae6248296ccf4b21913c0e7818512a58b16f496292d908f6040c4b550ed8a0243b296dc0c9238d4b662dc85bd15be04244c052d7931604245744d679572359c5514f638b7616f47b152d595ca120447b52d383ba245a968c5b90b7a23ec0818974a59f11cc23d890ca59b041c4ba52cb88f62402964c10712394b1e1b88b4aa58b16f444e810911e14afe10982f4a563076c7b4522d8ba248b2957cf49252514d62e881f3239a14d438c869aa1e70c047348329042243ca046c08d04b94a9e25b8ecca06b16f417d90349b670b5416c81931b1204a2606cc0d073e36ca7f2c0151fc94a6e0ed8844a1630fdc858462f861a171c763862f1e894a562de84bd0c094a362ff860304b120562628814a503012c21c5277861a0bba92bc0ed01e2129a54bc4c5087d283e54b830d141d483613f821ea3cb0f9c1c851b7a07218728b8c0dd09f9454600b8e88a273076c0eb89a89077154c41d51358062019a892c2071a9544160ff81fb058a071a091c02d011503a60748122a0f703bc08841c18382413a7f8c0e902893f860e28f949fb70dd401381109f6346dc2554485888e12127ccc02d00cd3e5e82f8f098b8e171450c4eb987ca4772756c089117139760098e5c993f157482f452180f201dc64f41e98a4207a272ec02706e9383e0148027250137966e582b11c3135b60e2827b03f1357e0c391e499c303540d747e38fc643642944ca1869e484a02ac05300aa0ae25fbc56d1f612d1625d84cf094d219e14181fe9097041c88548459e4e166c8824843821212dc2ce4831890240f20f4c04d03d120a62d884a709560d74909481993a6495a40ace6b0871203e25c8d6a901312e468548058b9a41ea400c5cd1d723b4a3f7c565165d1f7e0c2814c8f5f062478447a7838e07f21c6c54507191e960a28e0f00cd1e761ef8f968f33036402c81971f311e3e1ec834b0705195601786548dab0cc4302451183023f82224c4bd16890ffe37786d4816b12fc7f1408f900a023c224878f016a1e7474584c707fd02d641880b50f4a1e6408f878f0a211e962338eac8f331e3c05a82af00b60b9c6ae478f816a023c24a91f9023e11243ce84c70c3a0bfc41885d3003a0adc35486b10dde3284414844d897a1034226477f8ada3a72296c2ff241902d605880a3035e14b4263879d011e20c43c787990efe20542348e710e8a1d34377870919423bac40087af0b7a12f405a47998f3a20c4288844900ba016c18882dd0b5220f441884690162028c73891190e8a03fc083869d210244940d482a7097e076c0eb8605109615bc3ef45118a221e923c7c52d098e45423c4c4b10b17076c2b287588a5b007404791350fc21ffa1ffc0b101460ffa288c4670b8a2f7c884874501fe1a743779081054e1e240e784af0816021c75287390aba14441af84ff0a521e621ffc1af066a187205ac2f90fde1812047c08f016a09b62f18494816b2014418801d016a210c3ce40b584da0ffc08f80b50162136c418805b10ce14b46af43ff811e112424a80b50162136c418879d103244d405880a300ba016c16f82d9035216d41ff452d855e0b9a226c4a7027e0bc2136c8310f4a1e9c3ce408f811e02d405884db1062017c02e805b1fb6162c2e0852d10a21d0c739878f09923cf45fb8e5d1bca35b4670880f04da113440480e302fe04c409081bb1fe11e3e2c58fdb0a5a17040479081108a1e3c898c107221114b6296858b90623f6c8988805099211a42c551319fb6023c05a80b109b62014418805f00b613243ce8bf71ada338409887a4a2331714884408f8032003c08b840d016a02c426d84bd011e129a873d11925413ab623487a49a8f0c041784449889244d2407c05d00b637941588d6c8fdf15743e0c4b10e15112694688310a5a112425885bf1db914b63f78830889320c494684490f8214b2402c01d10591fbe23384810f1d1f062ee85bf100a1f04407877f0fde1eba407c11f23f11f063c787ef0f81201626385ad07ff0ffc93b47ef890246c237bc56519dd1126224852da52a20c2224d28d0b7e176c2ee8449100a44c487382b8889317742ed8831251a16fc2338449101e2f7c3a287430d3a1a9c15c805b00b20a9c8e6820504061fbc14c8be8889320c494684670b7e11242f487430d4e1bdc22c8d47057214b48b84d478b7e)) (q (ReplayFast.packedGroup 6 0x9c40c58c8b0c120f8c0c28c7300ee05dc32886bb0af214ac86d8d2d85da31e2693c597190d32ae15781f8992b3a245d84c8f81b631ea5f3c1f9004a04aa5e6c27521b207fc5cb8c748197036c7cf40078a56001c643827b18f209d463d8283191a014c12f90d30e0215e405d80b70c0e182464584f309b5001e13d8c7900f209d463d8283191a014c12f80cb07ae194435d85770af2154c3048c85191612841768c72800705fc02982b10002192c798867d000e07d2000c001000644aa5d7c0f51a4d2eb61998fdc974b016406b80bc973b0e741cf8c8709de3222134c07904d2192a5cdd0a307a60f441eb8c83190a323429e8354972f081463e82c318ed0d461a89094972b163c6464263831a31ca130c25f04c2098c1328c7918ee3f846464b9181aa08245d84b87866631f2097c12f18e11cc674c80a91d111cb60c488608dcf0cfc63e46c7873a0e545d88fb5190100165c38c77037a032c36386e70e5a1b3438083e100ae0e7420080050a56436c8688c790502434c63f817f18e207f4265c2c318f900161ce83e10e623dfc1c38005190a132c3468c8a8d1f09ac347406984e60a7c11d8b9118ee31d410f820500d22ec25c9c2bf18f92e4686d854d05d631f25c7c20318ea2e1e1038f3717611a360bb92130942009c639817b02f231fc63882cb025d00161a28c81000a0d0c13280cb07a6015c3288f410dd61aec3468401170e15dc295853118ee3e2463a909121b631e25c3c4b106960d142b0912e970b05dc0964b7fa0e64732326c0bd0cf219348134b6f96de31541ce8e5096df0e541cc8c668c2318448bd848308fa23ca5b4c56911652d9e23d848115c52d861828a8e941f283c1808a5096b729341808a9094270c141868a0c91bf0c1450748cd917a0c0446f48bd917a23324ffca1313fd2d662808536912b2dd45b983bf16b119ae5e6813317cd13ae275822904463252275cc8f044a34e214dce5711f909261248103020e24aa124c8af021222520d0d0ab1a4504860908d2d0776321a090c3bf01370ed4642407d853201f47aa8b4880fb16e414c82eb024208fc03e8249013616e42de8293053213ac3358b871ed62d9c14d81a109222e6214dcb5b0b2e137409880310bf62e5c064829b173213f480b90bd07a6017c5c94b5b89ba04c401883cf08062e5c064901705362e62320cb69175d0a6e02884f117360f543208633053519065cd818101c601e432c8647255a139c134826704d648dc5c98b8f173a0fd463044eb82d22d8214dc5bb0b7a471c1b88b9082430a645ad84eb02420a6c14c82210e76053c2dc85bd05d604545b7866a8243048406484eb0ada17f412480310b7216f414d829904420bac5ad8b7f01161904366820516f2163c12d8545173a14ac5c983d7170a0e1c23791fe96ff16e417585bd029e069c08a866b0262061c5b341218b720a64175812096f70f8c3234b6f82a235c45b744eb849216ec2dc85bd0b2e15442758205170215143b1cba70e930e6497f44eb8b7216f414c83a705d647fa124c24905322d6c3a4824909d608ec65582990ec60efc2dc8b948e930924275823b195616ec2de874904920a645bd8b5b8b720bac5ad4b7b849213ac11d8cab0b720a645bd8b7f07762e561758b9096ff16e41758b9496f716e484f82eb172d2d960a684a696c3010c08c47638b7616f43a4c04d06f1195615787488c8b012c08c44eb853213aa124c299049213ae2dc8f04813716e414c82eb01364b7c009829b09d603047e58b5a89d7006400f84eb0dc2026c96f85bb17e62dc4018829b053208840138013079e16ec2de8115206206bc0a78b5b09ba100c0458b970c8a1bac20083a3260113ae96f85bb17e62dc404d80eb0032007c01285a30b520a4c05c8c6105ae07e41028b788243165c5cb409b8032007c01285a30b5216e42d3829b05260a64175866b09d6048407e8b67013602f40a3818f05ae2e3c0fc92e305622de204dc12109d64b7c14c85b905d616ec5f98b710caa165c5cb80c901c2009c00980250b7a0a4c1bb809a824303cc0c38019003e0a642dc82eb16de19545cc85fb0b4617f414d8293024206ba275d2df053216e4175866b0caa2e6400c801f0bf6168c2fe829b052604c45b380f31f3e061c5b78e1d0243069c27883c902ea08fc5c3832105da2e3a04dc3cf0b7616e4143858f0aa22d8404d8633226a08148e3839d16f615145cf409b8b7216ec2a883cf0cb21b1c1028b6501360fb42a28b7f076a2dea04dc52b0b4a168c8cc82af0242026c0c0817f0af21d8c5c2839d09d52e162dd85b903b62b1a5b2c52b174a2e14825854517592d862958b650a8a08145b1466b8b720bac5b04655a5be0a6c14c859708b6038401380130bf619ac27e818b0ca9405e06490168cab16ec2dc85bd05d6069c5cb8b61029e032409b865526030de45c8466b8b52169c0d781470355068633581a0a5bf004c14d8299260119ae2dd85b925be19ac23081db16354b7e2dd85b90b7a117423392dea607118455753019d122d2212dd0db21b2096a97fc37117412d262dc82eb169132ae014801719554bf67b1849317452d761b88b5c9ec7011c7b152fb8b7616f41b851639e2a458c004c00907054be6450810712e122f618288bca5ef03e40a64a7394660c045394a7f947e0c0453f515b8aca456a90bc5cb242d) (ReplayFast.packedGroup 6 0x31c407d8c77001631f4157806318fe00046458053179a071432886bb03e62e3c63d8bad0666141c646400b80c631fc3988c83099631c42238c890002322c00590131919018e3988c83099631c407d8c7700a62f3407082b107f60c943248699036a0e0407d8c77099631c402980e1002607bc310806303622ec20dac4cb18e22f34070869900a6192c33e86cd01f631dc39884531905002e1fd80fb18ee000464580fd18e61cc464184cb18e2014c5e680190a62144432586cd0cfa2e3c0fa8c7b001606d47d1838518ea321c1ce81ba8a23000464580fd18e601ec266c4a119090fee1fd8c7b014e03ec63b801319290fee07d8c770e62320c2658c7100a62f3413c8273191a31e429880791dfe2f6207dc0fb04f631e403c8bcd04ea31ec78284cb18e2014c1408c7f02fe194436f8283191a0004645838381fa31cc3988c8309420ec464240fb81fa31cc07d80270026006400f802516ae07e40fd853b2531001e00c801f038a02fc5f380bd07d2321a000c025000231dc00382811956000463b80070502132c63881810e62320c2278bcd01c20e0c798807921210e0e01283fa800f000463b802518fe001c1c18f0518f609d41fdcca50a5607ea1c1cc7f0e62320c07084cb18e2001c288865d000231dc0c0844f00a62f34798826918f209ec1924007800231dc7ca8c7b1e0a0abc2658c71030200940fe800703f100062658c7100020ac42668c7e80032e3c63d873119060e0c646853107f6132c6388181089e2f340708ca500023cc2266cb8f18f61cc46418383191a14c41fd84c7038a0abc63e8333064645bc17443fb8e62320c2658c7101c209cc13b8c7918fe0ac432f851087072e3c63d84cb18e206043988c83089e2f3407081c504f240c41928f31055e3d02192c02500f23f8207ec32501fa323400c801f038a09e48188f8d01fa32342658c7102f201dc3988c8300a62f341e783f107ee0fac3288c851916321c369834b089e1b1c1c1432598f63c142658c7102f22f3403b80531ae219443818b9318ee34b41588c7f055e0fec07e8c8d038a3f6464583250e62320c2658c71089e05e430384cc9ae3132c6388b9318ee34b41588c7f055e0fec07e8c8d0e62320c0e283df1fb2322a696c3fb0e62320c00c801f038a34b463d8d7118fe3c1407e8c8d099631c40bc80770e62320c5e680e11e62113c2238c8b1912404e1fb86171f5135c61fd8d709a5b0f3c1e9904a87f703f46968c8c81fb2e4c63b8fdd20261cc46418b9318ee14c42658c71038a03f41fd8f05194a31ec7a0c2b118fe44d463e43fb972631dc7ee84cb18e22e4c63b909518fa0ac463f873119060f840bc8bcd00ee014c7a0870101fa14c40e283faa12b1cc464183e1099631c40bc8bcd00ee014c32886d31e821a045c98c770a62038434c845383ea2e3c00581b518f60e1463a806503773e745d840fd8e62320c1f08b9318ee14c4265813f18e205e403b8053179a038415782a301fa10246528f410ca21a6479886810da6114c5c781f5001606d40dd83850d0601941074ca58e62320c2658c7101c2006400f81c5017e2f9c05e8c8707d20f946458ca519092e4e012909505022e4c0fc509598fe0bb4848cf5318f11cc62658c712122425463b8c7d056231fc3988bb1055e0714895912f18f644d6199831aa25f1cc41038bb0a25709dc869c20718f542562a290948e63009c00987309f37132c6388019003e07147cd80df18fe3e141588c76a12b009c1c75091804e0e3c84883f31916132c63883cf03020f9c6438be701c22f341f68c8500f63cc42228c8900a63d0434080a9002614ac7448bb118fa15142f88c77092a124c5ec820509ee104463c820718ea10fc5d58c7aa123009c74c465f8cbe2f627cac275004a32aa64ac207192934b61428c7f04fe34b2265c0f318e6132c7ca8c7b202709dc63f82731a593e565c78c7718fa0b0c7ca4fdd971e31ea265cfdd18fe132c63b8b8f18fa404c63d507387de3212825d0a3017940c600c801f038a02fc5f380bd07d6321a7f0c21f18f13f760798c731ae3009410f8d2c8997132c6b84f95838a04b26b8c02503f12f365e6825f004a07e45e68f95191a09c46b84f95979a097c0128f94979b31dc1338c7904be009410f42c183062e141608c7e970f00a41c746558aa631e2283c3230c0e15e2131cc7f02fe31c40bd8262870f0714094409f813e060c63f8b8704ee07145ab8860813f0e745f383e100ae09ac03c809f0ca215043698507070e14c463b8bfd055e2f34638844f001214421c3c07904d60f84283805717ce3d0434086510da60e740e2838718e22f3463b86550259141e02b8be70ca21b4c1ce81c50a560e1c6388129025a0a8c07b8b970a0e2fcc63a4f1d872a3c7210ac26b04290f763408bd8838b071463b8f551762081c1ee8b9518f52f9e0648be69f97435410f4f05818e2f9e7aa8bb0838b071405b8be718f907167aa81c49ae32e4c63f47518a8a07ea0e2c1c5191a31c46b88bb0838b1d440e28c79030a062463982ed18fd39462cb8c7a8ea302dc7ca43dd87ba01440c38185031606246388c73191631fc6b88c771ca209c4304807702ee02e432887510d76113c2bc8c830a560e425f3c2c317cd0f761f083dd19063a346424d7180a635c4728c0c70192349c63d4387889e0e1a6b8c18918fe))) (q (q (ReplayFast.packedGroup 6 0x15b494a4031832e136a005c5b30b560b52002c285217d000e45e830d11990006000800501b6098463d4001800a2e6c0058c77000231f415f8fcc8003001464780011eaa2ec41048207000631d40de8c76800700140538f551762081c0fc8c76800331fc0058c77000201dc639807b190a01e463c8b5721b631f429d85df057a128c2db4001800631c40bf8005017e029c7aa8bb100a2192c36680530062000463d8c81041231d474190d1190614ac07d4053a1460012000c005014602840008b57006231ec63e82bd058a014c5c88c7480a706f41a8403181b60012005c0051eaa2ec406d90d2800f14f485b4005800e018c0038f051eaa2ec4028803104be0a0c13d8281191a31e463f80790016321c1eb80691906082463a81bd000a014c29585790aee18242a98c8b190a42643468f1d1901014e7aa8bb1000e3c14018825f0506323413d8c790016321c0348c83041231d414383d700f231f402985f115121542034c00b190e00c405d838d0a8a32041aa809a8017002c7be8c8280173d545d8806900620a0c6468007041231d463e8c69001501a60188283191a09ec63c8079050231fc12f800703ee02046428eb919020d140344081991a31e403c834b00d314ac1f08f051eaa2ec40288001038a082463a909919020e641c286cd0252192c0bf8c70806301740038f051eaa2ec402881c516ae00c46438f17190a01ec0348c8307b20d2c104858d18ea31f464690d11e26309c16182bd058a0994295853b18fe31c42db817f0c961b341c28741073e0e646458c8919022e742f890c680d300c4643805d038a0f9c05e80230a8a40aa018c0071eaa2ec45ab806919060f4c018852b0a7e150c29d8c8d04ca082463a8c7d000a3c4c61382c30af231fc15e8c710c1216dc0bf8c8b0c5212746424031800e3d545d890d1041231d2003cc7b000e00c463b827500d3151404c40319ca2321c63d800700be071404f803107ae0f446468c8504f2020c05e403198f62e5463d803100d231e41338e51190e2f9c7aa8bb100a2027403c864b0cfa2f64157809f000e017c00081c50102321404180bd04ee04bc63f408198f600c40348c7904ce39446438be71eaa2ec40288081013b027c0348c79037231f463d800700be00c40e2809d04c609dc19980bd0b1e0a7c0418c8d044232142a9868e813f01a463c82671eaa2ec463e8e51190e2f9c63d8007006201441e783f307da0fd46458c85191a0204160818118e102062a98079193101a67aa8bb118fa081463a8c7b067e0492003c59700d23d545d881c5190e027c642800718f202047c28c7721562eac1028c74800f320c0188f551762321c04f8c851efe1b4434081ad000e31dc1338bd9029618a41578b8518e1001e64180311eaa2ec4643809f190a3dfc36586dd00d2071400383b1191906b604f8c8519063d545d88c87073a01a40e281ad18ee001c7c2883b191906b60188f5517623dfc365868b0372099c314858f191a098c10a82771ee904be158812e82970f4c7aa8bb117ce014463e833318fe098c15882690cfa2f6204fc069038a020c7c28c7719063d545d8820518ea027c14c83490529027e7aa8bb10b1e3234643820518ea164c5ab812518f2027c645814b0c0a091c778921282973d545d8820518ea049463c809f0932322a092c2730f7501a664180311eaa2ec41e781250bfe180c0d981b50b1e165c6468c87029631dc12d8549035a32141f78c8b013e01a463c41ad9eaa2ec41ce8be7038a3dfc36686e908020ed426e8c8106e213140d6414b84420f3c7aa8bb1040a31d411d8c79013e06e40a541b5853206ce37392b8824b320c5ab81b32572164c09241b38b26088401883cf1eaa2ec45ab858f0b2e32346438605047a091c63c8c75036e027c0a5c68f1916154c8394125a03231f2018cd270b1e32340188c770a62320c2958355190a0ed47798c808063349c29590db18f207142c78c8d04d609d440b812519063d545d883cf17ce027c64583ef190a0d2c7aa8bb121b231d4018827503f606cc5fe805116ae2e5c6388c7d0f26441424f8c72824b09d404c40fd838e07ea07dc3d3072a3f3a04ccb870ea1002e1f082651e0a002c63c807900c6014e644839f1e262fbc63f82c318e2429c223817f22c5002e86d8062800f0a0c29f881680070e1c000c731190603f4639800107be0f642668c8a8003000c64680fb18ee00046458019003e3d5485890d31761000e02980011916006407e8c73013231ec7d18c870016132c63880fb18ee001c5e68731190614c40018c7f003e3d5485e83370d8e2ec41f792b918d6081464286d118ea1c0411d86550aed026607d8063971e31da029c00b01f631dc3988c83099631c45e6809900c63234298800300a631fa04cc0bb001603ec63b800119161cc464184cb18e2038404c8be71e0a321c63d8f9b04f209cc0928c8d18f2198429883dc80c7002c07d8c77099631c45e680e1050a09fc63f8c7902fe0ac47c9400b81f631dc0008c8b0e62320c0058be71e0a001c6438c7b01763e6c13c8273191a31e42988bd90cf60e0a005c7311906132c6388447191203ec63b8001191603f46398019003e002c0bf8c7f1eaa13c45d88063040e31ec85e83371c39018e27880a701763ea4189814b1a51002e07d8c7700c631fc005805384ee3f72005c5110996) (ReplayFast.packedGroup 6 0x69c92a80b3053e47e402d8059001e006c1a48c8917e208645d98a83026a0212644c4c3064a474c1754c878162028c0d78c7f034d321602e80590412080c60e4c8385f60952640c5611e9931fe17d856f24f931f62b290ec98ef113c61c4c7599b2344c2278d18906f041c25a859c8fff1a6c353867c864b20dc41e801d103647e463a87ff064a39b43a786c522e60cb40e7828718ed31d602d805d05a60bfc00e8f57105920de02e801d00be003c00d854d0a9e20dc0f3883318ee076c2c78c7498f7175c2f94c798916023a63bc05d00b230aa63acda11b0e14c46d54c7384123072638c4d708910afe81c82be98df2b1486b89c88b5309f42d44c6b898a1102082c4b7020a4bd23b0c761057131a603f8d6e98bb02847444c538d2e08d2628c223194d1f662608440850b1f641428c9b077e35a2627c18b09f90fae30e83eb09f919165eb86450a511fce0ed87f305a930b602281e6984f10142cc4bf787e20eca5f3c44501d105ce280817297b33b842f24bd39ee20b725e6c4b9096a256a5d8c4b912c12eb625a911e97573c2c0004b9da3d62afc23488ec973707741604b419e92083a24fd1eb120e2ad423f8afe8937127c5a0849b0875262e92289f90ac62cba4abc1db22d9251e0dc8c6287ff133c3fe43a988be3a9c1ff83a88daf0bec4c086d712ea12d437688a48daf180c4c5907d05f61b5c17b8957130203fc4a382a8972f15940ed851a93170bec17b86d712ae26045cb89478d36251c4c54b9792ce26048ab899106da15241c7899506fe22941758fb51d792e5605480b9034d251e1808b95128d1f3e28087ce972b0bfc182899d17271774267861c93173cb4739840d05e204fc5a28449133a131c2e5860e8e0f09a42a346d785f646ac36b858b13211b5e5c986c50d4a0bec2a4899505ee255c4c5898112ce11941bf83fd054e0cb48fe82090e0e1b5c1d64b9385f646ac2fb856113312e4634e84e28d5f0c043578d46971f11fc8e04b878c3a1c245c2c4c71dd52dbe4a48103119d138e38286bf065614b42714b5b97a604d466d4b5783f6436c13a82528537395c14d810312ed2b06013801702312a266168152942745c40d345fd85f6180c2fe860122e2061419c4a0b9416040c9664a0b91f6042445248f386023c6a466ce73218522f62d983dc910b4bdc758814c9077180c30088290a5118ae31589f28aab1554428483194262d6a2d4c5af0b5216d47e542bd857a12aa406c30d1e7918a62b2862887d703741f542358ac608d23ddc18b20391b7601286dc8f630be470a46bb896e41da328c4c10ca1090e2d286ba83d3090c76a41c3838607a23d7c0c11f311e7614c8bf68f2709dc3d7477388861e723a8c60719510f062f183c08d9b15b43664741897a1dca290c0750a411cc606990508e07159c8de470185463622148c2f705211ba62b6831e8dcf15ac89346df8bae377a36ec0131d291b462b39060878317041e046cd85ee4aaa365c4eb24b110fe1a68357087d1b1e0f181e7037e4a32327c0cf20a118260678cec85a3044408a804b06f503a60bc80e88593009c09582c905a20d62091c22502450dd6023834f06e9060e0c186090c9d04960928b6f073e0e6c1cb8c52824b049436383a507423172363ce4b074e313a092c1251c991b068a58e2a8d7716ac2d981c68d1f0a040ff468d86660972345d23b14e91a062b690348cfb0c0442e467b8ba23b1a330c57b183d197e26b90268cbb062c7d3465598261b047af4651891610ea324c48b025203ac07b8bc2824f3344093843a8c5312d483f4621896a1ec22efc5bb10190fae1f580048aef1c042bb45a18b7a2212092c1251cb115e68d28fd482970bdc0a545438212499229ecdf1199608946ff40f981f21f7a29dc55f0ace26fa288d041095108e604484b91cf208e2283cae108f62422275c4eb08d6498a275c4eb08de11ec54f44eb91c2118447144d39a56486c55088f308da2b5a266c4fb0eb9021604284eb1925132e8298bd68947036c0d74453a5e20d621fdc1f3023e0ae209dc11f02750fb602584351d46045a185c30b11110e1e07f83870a9e15344e489cb03b6444482c43e1855a440c33343dd85ae0b6414080fc87630a04100438d898e11221c3c5650a9e272215fc2bf0c390e160ed87588707077485743818b8220c21a8c10713ad01a622e806886970c1479e434595aa2b042338ab68667078c0f3856d1edd0c96237882c85ab14042e785a0858b14fc43342c38bb6134c2c086188583170c79342bf868242c430d42bd829a064425242b798a60ee462842858fb23592042c08509d634dc1168d4c84f70214112880684d30d6474c42678502402a131c0a72021098697c8109020623da12dc0cf012908ee7e8861c842b0c041868a6483f30124022817483ef15942b08b3080a70bdc02941f580863ee209dc103027648bc15441c786b20e3a0e2c305141506ee0ed81bb0559065e0cb86ac8377440c28b41b9804e005c08841b7a59e4b520dac08307de42ea0d9c601068106b67d981ad19b204dc5f541ad826a04cc5e8417f8b5a16d416b414b85320d02097cc6d18de1824624412596de0e8c62f40fb896e04248c340bf8ad2027e04484b9226d027615b84451da5026e186811f08de358a04cc21324ed0206230806988160dac25a842080c7212c3a28e7080a7)) (q (ReplayFast.packedGroup 6 0x2aba5e7c70b09c52ef68d7846713892ebe0c68d5e973b4bc413447078b6216d43834b6383ba273a5a4c4d5154f069433c486b821245da41ec6ad0aa120ae4b3846112b92056261808e902717147a64811a20605ca007c00f18d10afe00782be836b003c0da4005801e0012326c00f0c991efe00788108f0b003c8db4781801e20523bac00f20711d4e00791d88def003c79c4679801e19e2370c00f21610f2600783c88c8b003c7c0462d801e48f22acc00f0f7d106e0078c60864b003c370430b801e415216ac00f0ab10a56007905a84af003c14a40bd801e02f2015c00f005508d60078e6a816312d4907408f801e493a040c081011e2a8c2b2854d12ae2a92047c25705aa0204047854d04ae02c44ae8ab306d6076c8c240b18816023c04080b1046a206c12b830b08ba106c1928acb143e140c1b592408837123c76c432584ae023c040823510360c92185c565157a0c2c76c845b232d0c9620585010b9e1e02185caad06d6286c55d840b0649095e0478961096e1e12058c0b115460b54058808f12b62a8c0408aa7046a157c55084b3070902c6058825705ab12b42c542578102023c05882351036162a11ac5d50cbe16e4267861d0ffa07940c7814d082a22120f2c4cf168a496c25440b1955e02042a68ac3011e02c455c85cf158a14142058257061502c64b084b714ba175426784bb01621874557845b05fe102c43588e6811f02040478aa3097e42244e1854d0e5a2a92047c081097e422404782f903460dc45df914d1fc608d40f282d5091e134c40991fb03d62acc1b582131be50b565df81e5139a2714205845d232d07964e3836b157a2ab40ec8c5b11ca1c5437981e4846b023c0d18bbf0f09023e040841b097e08d416a84af211215342b2862d0e7a1c443788c13011d18b62b284af23f6271216ac54d155a102c16a4235a112297455c89c9095e2b142b185f70d2e0a2c0eb82348b133f1c4e4441b801e1754267910f0791021e3e489c4810302045518565010e18b45e6841b001e20ac26784bb0ffa1dd455284050806140481c91b70c3e16b42d18aa70ae216245a28e9d027e43bc4e1462d810e15940d1862c810f15945548087179a1c2c3a286f7154234bc32246f7899e12ec3fe8aa522d23ba450b845b0bba02c2043caa914ae159455380870c5b2efc20dcaa1155233bc54f40879056133c3a987fd1066216c5528a1713860c0486482131d7502060408d2f096a021c20d8ab5247e2b42040c00f0102133c88784bb0eea101420190390b1a187a2cdcbdd2386025220dc5650b35023e55d80691561020620d84b50c5a159420d84b50c5a1cf475a86f1254e023c04089668c5b2b1c55782570c59106e37b8bbf107a2d245df8d2f06d6106a5a4c6f7177e20f425f856d05f618141b88d2f091a0dac5d1483d958e2ae4562856119de2aba37bc4cf221e1ff4043875310b620cc8a684b50ded20ce00785dd07911d4e007910f099e168c1e446f78dee1cf43aa86f11e5a1d4c531882d810229623a9c82d042639a43a98a22905b2b440408ab28def273c4e591691341021e5638ac5096a1584043441b8dee159c39e90dd210a1c440ee841a8def273c4e386f713891a7e081869e903712dc257895e8f0b239c3768aae8eeb133c24984fc8b371cf482f87110b3643aa3a9c081143118a63148ede8e8f076c28091810ea50b5655d8aad22ae1a9416a472da2ae440c60946458e7a1e5c3a384c71dd21ff4552427d843e483413e861a810f021c557449f8ace157c4e643eb8cce314c38b43258a02174478142b782121914000411795520dac56341058baa12f424580b1801e133c88783eb00bd023e4ae909b153d017e267861880bb2e7424f405b9dae13a202cc18502b6069a00ec3370e59006e5d7812880330adc5de400fa3f2023c058800f00320c9408285b90162023c00d84c1003a016c19d860522aa110200dc00f0162006408b805b011e006c02c81a30eea017202dc01d0be2041200dc08f0976006a00ec01d0162041400c800f011e31e42f985ad034604445e1401d803a017c3c240598162016c02c833f03591f767168dd10a6238f2082c83d23f200740588105105a39c43a2869d011e130415391cd03b61f7441987b585ee177a082cd3308f60074058882d17be1d1437781050f6a068c047401b801e006c5a481e080bb017402c881b16c62f2c1018bce96c708141048cf2969302c417b800f0036413487e481b80ba01646718bc9040e339a1a4ccf3179e081467340a390b6024a02fcd33003a20b405880a300be016c02c8019001e045c04781ad020e068c7d68c74864b068c08841e588c63a92058c3251eb202c2061c4bd20f902ce7688d0c809f013c5f240b1811e02cc05881e5018601f443040c380b20d245a481e510b6030a1a4c1e523f20c9400c801b06922d8c0988c85103634347bb904f18fe0baa642c1e500ba006464282071b162e0c67f856d22be44fc7bb4b6380ba016c8928d54869307948fc80b10146017402d81350692081c89d8b630ada069c8af913e869347e409a8137064a016c00d881b19ae413c64382ea83cb0d240f2481ba3f2017440d81351b3608146e2481b80ba016c69c829f840a35020f2c81b24aa0a2c05180b3053e47e400e805b00b2003c00d81e5106607646018d39026a366a1a4c0b10146) (ReplayFast.packedGroup 6 0x45d402989d088f7113423d85e90e064ac46b34703889a11ec2f486d1a56221443a18e730cab2ae44068aae8bd302045648aeb0b0f076c8b9447b889a020451285c11436285c93784c9143111360d1809a888b020451292b11439026e2268081010e11ec2c38445119e026c52c44458bd215543408655115a238c0ee8805088a312a32ac09b138a077485945e991ce026c5574587810229944778d1b08de2ada23dc44d0b0e11ec32a8a5724be171c2f487450dde20b232ac6cb0aa911ee2e38aa308f6239a2c3c08115922aac2b29243156d11ee23d9130889b02040438a25143a11342c385bd10b620522c3c565142e490c50c444d94363f4c50c4215823e0c3410a885c82eb0c347398f2d02ea3b4a10ac6a910021ac40bac4c708990416415895a810f021c10a8a06810f0c041828a24810302042de80870baa04140ba82df06221f8460f922b0d5a161c2c788931f4a062c206888509560fae4a3921282eb020404381050baa05d43bc865f0ab6095c25e840d07d6078c2de86550a9a1e9c44286d1185519562ea855b0ca91b46255803d18c5195625e840d0b7a15342f888851f610fae0408053020905d60408105010e1754340877903c6103432f855b02ea095c09680ff007a0e1c1f581d90caa48d455988eb0556174c08f869b1a722f8c3538207057119568b58a2087d702042de80870baa1a04082840d07d6078c0ba83870ab604b450e88e7158a2abc0eb811f042634da1f5d0d504390bd632a8aca820b0bd4082923514c1041617a80870a9a041436881d9051619541f58aca8da348d44e642f5820a29744e4828b16fe0cb2082c08705ea04122adc4d91a62063c22442f58a9a0b0491a8aca858315944ab410581021a0404385d514ba31a44b0810515722abc4738103046f11a43ff410581020414043c2c10e06259c04389cf158e02045b18ad10112159c2818213046e1b4434882f50e4204fc2ad83af0f711c0e1608087139e1c0c563808115a22d8c10986d1098a0bd409f840d18e212ac8ee91f28da3140c2b386b30d6a1c4434a87270a321b441dd855a810f2f74043470385822b1c04380810b7a13043bf89cf0ace2fac5b187030d5a2b34280840d235a1acc95f8ad08e0716f4260877f05fe2f7a160cb910aca20d41608b91010e02043818bdd0e4a12cc3ab84bd15111d5e3eb89a08e4b271c40581dd081a12f409f875709561c941d78bc115791c0e04382c1172202040298703107a24a44af87d6907b20f425884c5151310348df483d881a2a241af91f28e07014c50d89a1081a12f4510850309621c0a41ac83d010d202e4e381dd106a202c7974835938e2e6c55d42c19722021c41a883d010231840ee82a705821a6c79683ff15962fac95f4c619e1216f4260877f1252314c22d91b1115930c60ee92b4907b0c4441e4b919722158456248938b7a224a5c8c08717222ae46188961157212cc87088e698632f744e48081098a2b1410984b120de31bc09f82ff0d5a2b0c2e18c310a0a0ebc90a8e8097bb014c0404b91906a258455785c511ce2f748d848358346021e043883511d909a61f982689513271c8a18abc906b021c47383db8aca4a6a043c08707b640da3ffcb9105510f6e04384b9010e02040818beb1511021e04383db12be0f6c04380810ffe20d44d9c4b1157d210610991ca906b1a0402e8495106a0e0c35f87451ce23ba455886ad05fe0cac52c4835938a46a488c47ff87b6021c349c4b115710f6e04383db12ce4b9c4b043db906a0abc3ff80810b7a216c42089cf152e2ad434983da908320d43ff80810b7a216c256884108de2714559850310c5210641a87ff010216f442d8e6d0e8a1d0c35886a7108245d44d948418cfa39a44e28213156520d63ff80810b7a216c6678815099e20ca40ac9a118ca077477047ff906a29745638aaf1ce21d0c26786a7106619f450e40878ffe06ac0408681010e20544208c610ace273c24089c6908321042b389b31a36273a420ca5d1a362b1a40ac08700ba02043408c7f21522b1a043c0810d02021c24fc49f1392158c562408780ba020440a86810e161d1463c85dd010e298c5e78abe810f39c4043481594ba287455c85dd179d1ffe40a82af0ffe259c4b0895d1e1221023ffc0810b7a31d43ff856519091ffe2de885b190e11bc53189cf0ffe0f6a643c7d71389321642d8c7f855e31fc7cb8ab4902b20544b3896112ba1714420c46f20e9205663a8565102a288c50c846f18f1205663a80810b7a216c2ee88410c3a186c26a857f1029210618b8319102b321422d88151d56210240ac833052a2052642c08718ff1f2468189ce98eb02042de885b17ba27242b48c7498f33e5c5114c75958e340c557413b88d204ea5f5c13f17d531a604089610966041455c4c65944622fc7388a1898c32b1c80a8ab898a71034840904316890b462609081099e495c1684beb881a2d125e0c2131ef5257e25c84b112bd2a5e5318301144521de30f818910ed1e163c28a9707720ed46604a979c420efc6624019803231941da83bf17811e166638e330776388a15fcd531a7608245f54175952e39747f282f9098a47a42de819f18a605d43c285d509ae003c3ba82bf0b060b7c286ce0f054a14323c2c5d50f0a47d43a04c5386ea05742554c1389aa18725efcb631e5d2f7656388e708de))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde01b805500c62e44475405580c6120c2378ab3006f00dc02a8063118611ac45f405580c600dc2378483143100de02a8063006e178c40c85c7013726e42f3405580c6171c2f387450d3a116c8d482a8806f00dc03180550b8e179c3a292eb113a11ac44c405580c6120c23780370b8e179c3a2869d19aa257201bc063013602c417485c70bce1d3c36287430d4e1d14358869d05f6053c15382a900aa073c01b80e70ade43ca073c8f5083a15849054037806e179c3a287230a0641943f381d50e72039c1a386571fbd0ba617491ea8163018c04d85c70bce1d3c36287430d4e1d1434e82a7055204cc15c82030659026e2f180630136486405882e98b7a216a058c8d508ce234a04dc0630bc6486494580630906026a031c06305d228440588389135902c603182e9119628442f5874f0d8a1d3433487450d3a02c41a289448163018c17488cb0d0202c451742e980c60ba468d88da85d30ba403185c70bca1d0c35387450d3a19f415442e99a36171c2f287450d3a018c17491cd137d0ba603185c70bca1d1434e8587151a4a2c7c78a6e84db1a748ab406380c60ba41368e97115109b603182e90bd61d1413692eb112d09b603182e904da231c609928b145243321a2c32d020626dc15642e985d2018c2b08344871345fc2f54345876e0d142f5874f0d8a3d7c41b89a2868b0d142f587450d3a0a9c2f587430e8a075c2a489ab1342170c282806523a226941af837f07110ede74b899e868b0d142f587450e9e1c3c36291390cce3d7c4d4434584da2832174c2e90abe17ac3a786c50e9a19a41fd8063068a17d4907893b065a040c5b7434587f6018c5038d0a85d3018c1fd85e305d224dc5e08aab1a1617ac3a2869d0982202449e82a9068a03fc03283b7018615241c78fb5229e250a5e0c3fb03552aae2f5874525d62aaa5b7ce55136f082409e493780c60fec2f587450d3a09b466a89408abf0fec03189370206479c88443fb8ac2018c1fd8c13251628a468543fb80c60fec13680b114550fee031856d0bd61d1417d85a10ac24a6c3e08a4084db140c2af81db1865018e13680631a36171c2f287430e961c7c3a2869d0a921a9c1548bc116de0fec5e188d90b3e07cc1bf853687f7335408f8e5e84db09b40318c130a92346c1fd48ab97fa219c2cc43fb8b8e17943a186a70e8a1a748e689b711560fec4de4c1389864a22136cc6100c6178c2a4856b05d209b46d38c131ba2318e5fe81ff10ce4642630c1cf25a1304e1028203187a408c6fe4bdd840e37d2031cd1b0b8e17943a2869d00c6304c5ee88d69827171c60940638b8e17943a2870f0d3a018c8ca8a8880c7171c60988d70d02018a609c5e517d71d14387919480c7018c53b4bdf89622b9a5eeccd512a12f4e131830a97872f0c46c406380c629aa5e1c50523012f064698cd51299051e095812d01ea051a5cdc3570871026e2f1809a8247030409147bb81ba1eea36ec0270db92b260408ac8828301dc0a0427b850e09ea33ec10312fe19f44aa4b7f89062dfa383c5ad0e0d2e46241846b120920062b685a08f731ee41d980b90f9a20025bfc46b11a5256625c8958944312e45104b678972264a208c12b1e8e10445e14b63804e0eca4b8c4b512e12c662e285c7146d2bae2e385c3148d283e2b08b1891bf237c5074abd896a2af24e8c5c313a12b2e258924a957b12e44b74971897225c2555c561128920365b3880c951347344dd4a29896212d45144a6585ce0d0249fc4b9127d252e25c84b512ed0f8e25a894a83070f8c0c1453b8a7646245464a398b3e146249fc4b1127d28862588988940f12d425c893a93a317142e38a389037206c12a49c7819e09624c3c7b9210125262b485611399251e0eb917291c73abc7fe8618906b436c41a48638bba2f4c3f04851862e15fc6f743dd896212d4572400b8b5616cc2d885bb07ba03ac09480b70326002a41ec0a720a120d60fd827504a90cbe19786048017142c0fd800a905b029c788482b896212e44c3481b9fae096240ac5dd0632304a2bcc57925962b62296ceeb0a5a0caa406c90b08e623d2405c4bb0c0920165818b1711122bb20bfc17f01f9200622483ef0f73103425e8757857a03b425547258b7a10342db4721882610541d987df0951136e26d819109551c0e2b0856515891bd6940843a8da34534385465589062ada283c50708c211bc47e4481881a12022f4c7e107ee307a11cc569047115e6237846111e912062de85788847102c08486f5084511ee32285b6888b12e44a44345897224e20bac1891df206a204ec0270fbd026e222847b0136120422d817521021a6c7d5409b88f6111404d85e9020a0d145e6830d0b8e19548c686a90ece027454f46559ea218a634e909a8bd311ec222809b10a21d0c73985e90c521954368881b09662a82368c5c720e918a642887450d623cec09f87430d4e171c18682b503da32e42638629097612a42538e8d081216b42d887391cee14042818aca8c531a7484d8aa28bd3171c4ad862912c111ee222809b08f5120642881750e8511ee0408ac912d2171c2b284b91e99113695086bf0aca4ba21a2d3031545026e04d8081089a11ec2f483451cca1b442338aaf098a4714281848110c6014c45646d1a5622ae22f4c5e90da221443a28a1d1436014c4d084b1233517a60408ac9144a) (ReplayFast.packedGroup 6 0xa4616891b1132d0876089833b0ad61682089c113043a026c2f18497117600e442881fb033e01bc4ac421d822608742b782f70522095215ed27b1ee20b4a148c8bb1032087a10ec56b0bc6044c04d84971176087415e829110a23c7c23e42bd8b360a4654182491dc5044e148856b022616ec294850b057a0bdc12a8e9d241a13e42cc447d83f6256215ec113013614a4285821d0a1216c40f284bb057a1f342cd8c1100263a2423e42bd89760af2089c11305230be407d41138ad6424c08982f705220952089d0930136178c089885103f6124c7da895882271ea4089856b21263044038821d08fb178c2498a83049234345ed820919e1026e04d92b3006d04162f1803881f715ac2dd913e813703ec04d84ea81f700dc07d86cd019a152404d88bb053207f4073c5e301cd03ee2a4809b01f6480c2f287450d3a329425c85e524123d2a07dc0fb08c211dc0828a1881f7026c2a488bb03fa00dc2f180fb05321b3406680e681f7026c0828a070a9203ec2ce810906ca24e207dc47d0e8a17942e180fb128511f634e86ef0a86473449341058b8e04142f387450d3a315c0848549013622ec0fe80370bc6473416882990d9a19fc07342d18ac224ca082c09b020a25b4854809b0c2104162a4809b117607f401b81050b8e17943a2869d21361bbc2b585bb128e24a414c8e9d0d9a19fc27b8958820b178c23b81050b8e42b20e2c0d704b9026e04d80370bc61b343ce82990cfe35b4073c2e71855026e168854908fa18bc073809b0b86171c49f81c48c5f11f474b862f096211f4685462f8a920b44497862f0972417a317c5c30b8e290a23ec2d10c5e15a45de82d108fa27ba317c9490bd618bc3a6870923f918be16889ee81cf039c23e895f24162682073c92f01ce269a168c4c1006e1ed41688037082315ac2dd84c120590b462a482d10982422c1748aab13a203fc2d8843908b64422168c5e305ce3d542dd836f0a3a30bc1688cb90b1a3ae4208862f190e17849308b9103ae49322f0cda7187a08246fe44118822178483d81ac9973178c173856b0b3232ae1628c2a985f00dc2f182e71eaa15ac2dd8c2f195630aa553c19d154d32ae3d385e103fe219c189859909de187a654c1b90f7107169058a4308fa287a043c1c5010e0dfc46f4ca792be342a652d1cd125520f67aa8c2a879b12e41e64291852220f410f4c9ba54229822cdc0952522166a64cd1db1a15265e2b088b6914f436c61543ab9306229c4cb837f0755325625d84a6992711a48e449b5936a36720dbc1b71a15323e2c68124836f4b640db42698af61ff41348ebe857b20a415e814d01720eca617c5b10a5210ac249492d889630641018c2e925324ac49691e1125107e60fc9206991b084c86b911320cd02362b6808c8fdf15843f74c8ba1aa09f22c1c3130b0531f61b58c7c9913322451e85cf149d32262e885d31619321e6b692c118553216459846f13c5037e06f840698ff4204224845b170931e618a814c98eb2bdc25b899898e73b143e94c71932212cc58d4c6f897226523e6c7570766484c05c87cd094d2b7e56f8af506fe2aa208bca73022d31a65b08b3298cb180441d852900fe1efa627cb0715e2222458d4a7f94fe2cba619c3f10c310b5e2ee82d71ee218725b1cb630fbd07ae73f81eb0c35306e24a9080982f2eac6724c0b8aca302a609c5650bed30469488c26981715a44fd428589821fc437a8f828033048400c81310509080605d8200810b02140988bb2980316142cc4bc991c20dac4734127830e049a5e1cc4f034d2f065e48bc317812f7e2368e2c97933904621839f1c892f0e1d28397188929fe10989f8838b29fc18681c494e70d9c1b28af0941329cc1828a08918b11944624bc198920e647244b6fa3e2129a555c56b0a5129e61b28ae29347149c2a848a9934622a24bcc089248d06860d0897907320e8c72341a19c86310c1ce8e40824304840d08d20945f2f241018bca945310e42ff8528942313141b84a0d8ad6142c2944979988a0e54623479192f2305202ec05d23d61e424edc4c11d3926de62a8bc5077e319a4d6cdd1026a350a4d5cc19072e305a4d1c9a318360e946ed49a3874e0e8460b499f802e0e3a4bccdcb073a373a4acc959228a303c1038d9a92b337146398d8a92a7303c6dc839d1b6925168b28205074636c2059c945040e02ca4a2ccff0262352a49bc371024923567438f328c5f23a447688bf0c5e23ba454c8a91839232e6d0839d1b4922a66ee83a31bc520de41b8c1c912f412410388379bba0e646f04819814e02dc0d447e793ba49b44f846c1981630442a98c008d0b1b04342910118751e463c8847f08ca241a3c8c90f08da2bfa3c3c44f1c611cfe7fd90b722dd1a1689e8395186d19f605d8f288caf44b471c45af9b4a30ec1028dce8b531a1410745138e7e1c4c1b485130b3e43721d4c3650751161e755879108d61e1a2afc36f021e030a222c959088a12e44a68e0b12a5079640a85dd0976133c02f851107e20ecc0f28027029914ce2e185c514f1120e2e2853288cf462c5154433926604244ed441d896a2f7a1fdc59f084d0ede282857324590e262b69106868f12c47a6408da00a0c9404680bc868b16bc90685a90c350ba6301860108650756258897881cf12e490540b18e3e14da031c40d253a112202ac4c91d95)) (q (ReplayFast.packedGroup 6 0xb0e9628bd881f7068c073c0fb068e1b3407387e10bd2214423e40e781f60a6436680cd0f3a35b407340fb87b60d1c04782c301f619844c2914d1e9a17dc2e186a5239a27d207dc2c3011e261407d85c7135244e414ac5690eb103ee04780fb130a3d3207dc5e70e8a1a748e6829501f50d4e5758f4c85870d1c0f2834700e60d4c16187530d590d4e047834715d60d4c1e481d717b2116c62943c9926232148d888b286a72af41e4835307ba15e44a343dd93c6370c4eb43c9928228ac6e18a3686a724c44b7897b08c2251a1a3c08f068e0d4c1ee8b1d234e0f221eec1f725350f260fb83dc86a70f6c1a383530346023c0fb899316ce0f248678af287bb33bc584434787ba0d4c340841907ba068c7a28745084217042b2834688431c3c21084b5231910868ca8ae688330d4c1ee868106a61b3433f83dd0ada068c14c808f0bc6203404d849116a62e341048b7687bb0d4c04783db00a6214c7ad43c985ee20021a9c08f06a60f24605929a87934ac41a9c08f06a6302c4fd81d70792469c3ac43c98346023c1a98b671326302c870891886a7023c38e8353229a068c8cf89ea86a745341a943c1a58a0a9a1dec59311250eae60283991b410d4e4078930852b3354498427f85f22992137d2e7159506de1b38a788227214c0ee8248820b4bc468440fb8aca2da204dc2f9222d023e2a4800a80ab0db41b78ccf0c8a1b743df8724801701542dd856b00160bec34088bb1cc61ba2005c09b00aa04142ee800b16261b74667855f0f7e3194392836d0c89002e00580550bc6041404d85dd0cbe4af469785eb0e8612342dd856b222e214410d80fb0226185c047841d07ba36dc2e1850503ae12c4771862508322752047c055020a026c2ee865f0b7615ac88b92bd0226131c0474113897e09ba07dc105013637bc84e8571098e002c2f18d2f0bd61d14391808f0bea10741ee8bbf0a0a120c2ab821309622782047c00b0bc634bc2f5874d0e12342c4f78ecb1291002e02a81050136178c089827f01f6002c42884c325123ed4175808f00424b0c0fd8c2a811f0db41b785dd10a220542dd808f0c8a10ac0db427f8136041440a85dd00aa044c2dd85e310a2438c249808f0022008c05086e7108e09fa047c4c307920a540474105820a015608981ab0136079402a41b78a3a16da02ac1b700aa075622d829080ab0f042f2874d0e1201540ea898d06a63d342b083bd09d22c9a1a9c3c10bca1d343848353131a1d2c36c8c81166e2b4c53a8b2683ab01540db856b0226026c2f1842103aa0d7c1e085e50e961b6440483ab12d107561e08561133646c44914055878217943a286b10226075422280551ad612b4235894e888b06dc2b581130136178c22284218b42002e175800a83ab15ac294844502260f042f2874b0e3e01546b58ca7144220ac25c8e0b03a901563a786c50e9a1c242b08c9b254215842108055150911160db836d02260f042378d6b09820f042f2874b0e3e1d143588063027e12e41e089f3088a2552237c1b706da044c2608063027e158431588db23622552235ce61105109fe175827e87c70f8c237846b11dd0f8e32a890886a72c048fe8ab6836f026c1a981b703ca25b20dbc1b70a86158475b41b78a860d4c0db809b0bba044c2c385eb0e9a1d3c38486c503ca1584573852d12e506de25a809b06a606dc2a181e508e506de68581b70ade17ac3a287430dde0f8c2e2840b1d4a0d7c29484ff0c490d4e2f183531a5e141a239c47308c2158457e450787820d4c2f3874d0e121d144b6850720be155494b856115ce47244b9455592d64bac56e450787820d4c2f3896d20be0f8c2aa874d0e12141a2aac96d224215844cd45078ac244844c4805512c90f8e2b0912112fd0d4e1e0811307c6179c3a786c506a6141a210c56114f50f8e0db859d078217943a786c50ade044c2108529107613fc09f85550b360f8c950894a8b37417c2c3862b252d155625a85e50e86417c2c3862b0b3614262058624884316743018113084214241f18555129514261e0811320be161c2aa929688430f0425a835f0bca1d1437786b120be108475285870812166c73085088b3b06dc45d856f106a178c08988bb0dd2033417584931535166e42189828b0f15844aa912114dd06de2f1859b12da34bc2c381b68b3715ac08985bb05fa202a2c3c5f5241215842b4918f116d150e7a685c50b8625f48678ada8a1702ec7764411889624b4604427f8b6222f2089c27f23d6044a13fc09b022609fc60f8587154d09fe089827f23d50a464c3908106f60d3c3dc427f84fe104414842e98b7615ac81642918bc600e413f82910a920ba2148c11304fe116c717898684ff178c365811381360a4413f81128523041408982990226026c13f81130ad616ec14884ad20590a4614885c119310a4682f856905210cf619e85bb0ad6202a284d2f31942129a13fc58f183d044e2a48112843b32a4061411382264bb4089809b043a15bc17b825504ba0ba460f87e10bd209fc23ec18b06150ba6174856f05a10ba62b785bb13b50876089809b0bc6087417483110fc217a47d283eb08fa1f840c585e9034a13c44288f55102e2562174c2e90ad60b42174c1130ad638bc608850880172aac00582e88a13261c7d68740843b087471781130bc611f624a898685a3206474d875d1801) (ReplayFast.packedGroup 6 0x254e0ed882f83ae27e2355c1cf011d17368c98eda856b173415a86ab1da51d860f9876123991ffe8e6828b255d11d6257810708ea1ffa3b7d0e706950f0e4ae882f12a629643b78aaf12d628642a78ab507862ac42e18ab30a0a1f842638c1f0ae221644e282f70bbe2d242568aad23d63b7242cc56310b125ae4b58ab512a6296463080e692d3073c073467b861a19ea4aecab712d62ad43b78aaf07863da40e7800a92a71dbc557898d138a265c54f928b12ba254c55684b312d22acc1e1899b1561254e4c689c512a62adc3b78aaf132e2a7c945832703ca260a4cbcab30ede2abc1e18ab1132e257425b854f156a266e2e18c8093071dbc4c18aae932f26344e2876f161e2aba4c6cab313130a2c1e24983806e25a24bfc1cf215d25ae3b7854f155d25a62a78ab492a70f0c90b830512a6439c306495387862ac42b98ab28edf076c1e18ab10a5f140415386a10e26159428a43c38a9215341e143c583ae050a1e1cab5155e02049588ab686bb254c60683a7073630221adcc031b2e0e7c6cd434380223172168c68506760cfc40582d085cf1a74152c6bf254107be2f38f4503dd07c67cf925083df170c56741e187ca13320efc0e30edd068664b82b1195d05062b581410a523bbc823859882833edc7ce859880671ab4041856b0b760f0c0148027069e0d741ad85290066153c1f792bd093213642678e9d064a050442890d124e1050615285b70c262952019c56b0a520f140ef83c306b6009c84e861f0c3a1634906858f0b7e2c3c01980cd1e324a340528b64806715ac2a7814105c600dc4b480330d0a2a5a0a0c2f70e6d00ce2b585290a922fbc0e7854f068625a40d081e105ce00cc1038acd1562380c704844317b100ce02881cf05ce07c410381ef03e638047028e03127200cc1e980c902823cba173c2e71b8d0f0e1e183b2878b3bc495e83c3a4260fc430f41e19886005c014856b0a520f0c30f81e10b1a311c1df8b0f07890f0e4b48c430ad6153c294803912d60f0c1e2c09117750f0e62183bf188e163462683c5078631142a785490a5e13345e0452f92de14bc6b58ace8a5f14bc7a6496f959a2b542b98ad092d702a41f28fd7188e0efc5dd49698a920d524b2c1db03ae26ea4afce071bae081c624495583ae275a18fc04d008e0c7a4a7c76d0695252e0eb901e902320448ab4947973a3a6249fc21311710116022887b1f76327488b492d9fca4262471c0a7014a0c6a1efc54f0101002632c86c9089e0f7c00484e683f3093c0fc429f853e238c49f8203125a111c5f2493f9812111c5f148e3889608241038d3490cf06240c58d30826b04dc899813519a50d661ac88e2853f219c2238d39053e2fa2499c4f10fbe3252498cd05185204c46a8492f9a12427a494ce1d0eb907162b681c4924f34745ad813702662fb2491cd6d17fa094a0e2c67f038a01ba45ec0a72019226e09285ef038d21c66668db5045a3842433c92d1b2d218e34788671d85211e0f9811f19a521161c8838f0152454241dc5d90be510fe21f838e90732fec6c2839d1b0520d66618bb9073a331a415cffb216e1862409c38f1c59195e32b8c3e87570eac6cf480f8bba0c4415e87e0901312fc5b747f5a5a622e22c3c5ad0b0d1efe6e583df1ba51ec641c8f6104b108e64b38239139d1d468f28391216e32d211cc28b04711d2e397876b1d851cde4e3881a8e4712d455446db8db61d6a23dc5dd0b76147423d470f9ff60d541c7835709491bbe2ec8c248dd310342de91a5239d11ee1b7842b06da11ea345c99902122bda32acaf502122652318c4b3028918be4ee8109126918b62b391668c5743ac77a80688aa7154c6c7417f8bb216e40bf82d28c2300045d5822d1a0110fe0dc843e85af009415082d68c1f1d4430745c7a4fe47da2cec48b1db1166e2588b208b0f16c42da8db28b0312d463e457986ce1a2c3e7455788be155a2afc30b04b1155e20585cf0e6d15561fe88708a8712c425a89d488e70dac239452d816e02e42c244e5896a29a2210c1b518650c5626b85810fe903ee07d8ba8852f00a4727400589ca178c287800501ce141c874829904fe0c4c18a84210ada0a643268297037e09f2002c4e50bc6143c073850721d20a6413f819f034619f400292a48a0f078c07344ff85ce052a272c47d039e211223ec0e703560f6c04784e508fa141c55e84b903ca264c27f8f448a0f11f428388130a0e35ac1ed808f03ca2c22283c08f07b61584582898f0b8a315c081891489ff1d0c73987450d6213a64f98ee7027e0e32272c3db01ce023c4a88a770b8a315c08188d6884f0dac213448381121eb223ec0e7006d11ce1b38aa488df12d425c889a88d723d41b288e688c30d9c5e444458c3e06cc318434588761bd47ed84388397072c1a24063897a018a1f5c3ef07d5060e1388182846317d411844238622218a1a3c4b70845007613b801c81f70e645d140e7868e039c07d85e9183e0be40cc84bf0c5a333c27240fb811e0d1c07385e301f615b414c90f10f6209fc18a83130c9a10862ed855081f70d1c07d80e70ef206641a9c19f0cf103ee1a3808f01ce03ec1a980730842176c32f841888430d1c4e8808f01ce12fc07d835305fe01cc767813f07ba135c20cc19f0ee90f768a4861887933cfc3a24353a29a1ab430d85bf253645341a984b12066))) (q (q (ReplayFast.packedGroup 6 0x196c3378ff0844b3054060805100ea373c126824507a60f441128dca849b373c60a802d0c660ee43d78dcd1d1a1e42122c179005a19643238f0f04be0c24157831b1b8d09066ea82651b8108967468dcc83f31a1c39e416992b60efc8048cae81e305a407884d31ba105a624780f1805a03c46e781691ba2089447281f91b9609041a680f11b9e05a46e884df1fee374a120c0f11b9e07e43078dca844b256c1d083a71b9230540258e8883f305a46e880f11b9e05b61cd816d078505de1ea84df202d05b622184471ba63dcc6a1416981e2373c21a81379b92022e1df808a81e3256c07892750e8103c64ad8b5481170b6c65740599cf6121a01ac39f088e3e443d7402d93aa30544f7895b006a373c27d802d244606a2016c14f00b232bc4ea8c15005a03040288075006a373c2c685971baa370413280f1011618f43218627051e0c9c79587bb02ee2dec6e940f1844208941168dbf256e361a04bc115022203c421c405980b205bc0b880351b9e2de47f54059806a373c4ad867f182a01640d484fb1ba226b409b824119e9016633f8c15030e350c098816c806b00d402c867f1829016604b8169006a256c02c81a909ee3744804876c812f256c0b48059012e069a02cc0350cfe01646e581871a86062c6e9844f07f21e441e1409783f205a401a819d019a30541228efd012e33d400981310252350a122cb7912b600d40b481f9033a03341278339049a30aa0fcc0350cfe256c0b481a9030e350c0c481ab006a30540988cf502963bf20f4cb7903f21b548168dc705da36fc615852703d107e6023895b03f105a601a827102de05c44ad8b790c0a05a46e4804703f3296c8418c2a82d3139401a817116f205bc302827102d205746bb824503f236fc61582ed003a371a138c67f0069016601a867f00b109060218ea082db0b6c67a4059982a183c01a8b7905b633d40988d43030e27f201ac6551b92016405c8fe9006a05b46a180590316374c1fc8dcb0f22086e22783c282db19546e4811b92b601c202cc0350caa37244ad8059135a01c460a40598caa372448e80351a86256c5bc8fb5182a04c467a801d1b8e046c0d3805902d605b46bb821b0c09046e32a8dc9006a350c7da8c15026233d421a804b0482068c08d4241923a00d46a18b7912b619546e48fb5182a04c467a801d1b8e06a40ad90691aee086e1768dbf04e6090410d4035923a19546e48caf018a256c5bc81871eda04b4094818d19ea009400f8d77006a0f5c0a88a071b96015c4f08c15026e37441bb849509e2374c1dc817d1b9a09e42e382cf1b8e25fc13982708b8f49ec30c879286ef061c0948027002604b42f685c70e02328c28e864906ed27860c3812900262782503ccaf0d5f3a34357427984f20fc47cf49fd869a03d41c7812d13e7161c29c491d92b619546e48071185619546e4891d1b9a0d3c7c449ef9ba226b409b8f6d19e91b867b58d42827b199409e43d787ae0f546ea86e11ba527864ad8e8893af19fc65749d592b601ba4cac3b51b9d25fe1768dbe84e301d410c920d0442375404582711e4103d607a8f6a92db0ee41a78dcc92d30efc6e4495b814a029c054830b195e25a44ad8dcc92d303746e780a5014e02a4185891c92b703746e780a9077e47746e449499eda350a48ec3b9195d1db609b8cf48d5f0ee46e64655877e32ba307ce8d1b9213961da8dcc883b12846bb434b8baa45bc805861a846708cc272834b131210722cdc74512fe023a272c4ad12da4a8c2728aca8a87084c7fa44e5846607748a3841c84df25a4153423384661394137874489cb36342f385c5096a12c456b426f8d3a363415381cf011e09ba1a5c4b109c90cae43381ae8467150c4b684ad2111089e1198f8a837f0d2c3b6832b09ba06fc54a834b044e293c180859b12b60e32195c1bf152a089c5278301132a183c59086af065604fc35f86c30d3a1c2415480ff18fe1952307c9d70695089e1a58227132a183c259876c8c1f2cd42b08227132a2524766438d8bee1ae43ac81cf1d0a0bbc1438211134d089e1138b390bba0d2c1138b39037e2a544eb868116422bd423a891c869727f40df8a9513122cd2113c1bf152a0c141c6860f054e3fcc797869b0d4a04fc739834b044e2c82307c60713aa183c6de80391655183e0df8a95060a183c17786b906961db64eb8b208c1f073c1c682870422088c4fe89a713a90e360df8a95060a0ca4362876d037e2a5418283290d7e1ac4178813f071a256c2fb438d837e2a54182838c869706fc54a876d06962c32113c2270bee0e3625a8af5071a183a4eac1bf152a0c144ea4227844e27f44ebc9d705fe06fc54a8301060a293c5c98b3893ab27544ca49d78aa216ec2b681bf152a202c36b89d58d3e24724a4c10312390fee37983fa837f25244ad81bf0b363b324adc561166925260df80ff2592306c57a41bf834606fc4fe856918de3a3c0df91cd13f906fe637891d00a62bd43768b0c832b3d4c42881cb0bd21f8413e81eb05ba06540df830b0d991e1e71f87871ac124de49b808083df15240f789491e9523866f18e13040e319a435c86b12b6040c47049c78a4e0dc24e2c4bb09f90a7e14f895893533d5409249a78ada320a308c0850c22305a4cbc0152035263603c900e9307045494f829b1a2d25ae6d58dff045a332a4aec19f0179) (ReplayFast.packedGroup 6 0x11ec01a8c2a8233152407b856b034e135440a818905ca18742d5852900e232aa07bc56b0072304429681a6804f273c4b38089155215ac01382b681eb12e471a40f384a6195c41a887301e6021403282bf18ee279a079cead114903c626884a8804f004c01390530dcd03ae27b84ed1389038e5ee8c3481c3076c0eb89fa8193254c5b8404383b6010a063c2cd01f903167a39221028d030622e9070814722442f582ff170e1d32045c1f30011019e62082071bfd01669088c40808f011c02c8ae2808f2a84023854d15ca0d9c40840598a9e011e57482332402011a028c0511e89015e14c856d05ee0c442f487e10bba21440c581950abd01463a2869d04dd011e7a685c515ad010e0eb88b28077130c23e403583fe176c6f6402d99d2341c1048bd08013010c6e7803500763a6400b802d1b9200246e6895b16f20eec02c8cae808700246e6802d027100ee0168dc9006a00246e683e7132900b601a834d1d322cfc7798b7901c200b407a89f31f5d00b601a83f31ba6275460a838b1b9e03246ea83cf0a5601440048dcd00f600b46a18181008600ec6e082650306437c34c8dc70c0e0abc33e404393aa30540648dd50012373403d8dbf0efa09ac2bb8d948077375401a83f31ba6275460a80c90a5601440048dcd00f6256c01d81831b8d00ee05c80bb066e4084436823d047e1ff43d84035806a061c4ad803b035200d40c38b79025a161c004818d25e500ee01a8187008633d4016814f0076305401780571ed603840c680f7025a35dc02384f109f6374c6e7879102fa03243d2404792b6011c0d740579ba200d40c3804316f204b42c3883b24921b2a023c80f101100ee8148035808633d46a180e3001237346e583d9005a256c0238dcf006a37241dd8caf00761e34051804d1ba500ee01d806a806b350c0238dcf1b96015c01a8cae809b13cc93a403580ce00246e6802d009a00d46e8404d8182010c67a80e3001237341ec807b005a256c27d92750116374c0c0804d1e29015e6a180471b9e2de47f78730808f00246e683b9076a32bc6e480470c9e18240a781711aee015c06480679f6a305202bc179008633d407180570cb619bc0a2405787f2010c67a80e3001237346e583d900ae01ec01684e71ba6062c7da8c150f2200bc03381e9048a18ca02ccc9d1fda3c4443d913e809b165c2c68240801301340f08dcf018a00b402c8dc9018e305496d8637019201440048caf009a256c0758d431ed606340c3812d002635dc03b80f102fa05ec6e98dc707de06d418b8fa881e30f4c041895b0c96097c05e83f11baa26341328dbf218a3702075c3d301c200b402c8dc9018e305496d86330cb218dc064805112b6139c6e984a1036a35dc12f807702f2192a070c04319ea038407186e0818f00244eb40a389ce113c33186d32001016602c8caf001300240f0804c80b3011c4ad8f11207e0d3c1b9928b06e9013602180a3195e013401d805901d6372202cc059029e03c46bb81191ba605f40218cf501ca37440168fdf0ca619b40a24059814632bc026803b12b63c42026c1191ba6028c6578dd1075e2de460a804d01e6031c6e78dc11d1a400c6e5839f00b205c40b7859480b3110c0218cf5005a1cc423e8dc9083e01643b941198232005c90941199942372424e804319ea03c46bb80e5014632bc6e8802d12b62de4788814f1fbe194c33681710dba20a40a2817902f6350c6e382c7025503ce60a80c9009903c60c2895b014632bc0788f1100260532078c0a302ba32ba051cdd1010600b44ea8c151d1a372c1cf87af014627541d780f10942374a078cc15018201366e88dcd008633d460a802f005a01340bb8dce809b256c1f28407182a01346e8804319ea00bc0168dc9074a019c31986c90ee60312026c04d0b2e30aa026c04312b60134293840301da0dc46108fe5046a133421d40ed880e13041b840eb869e0472062ce8d1b9500266e789690236373c0168c1501da1ebc319863b07721bac6e680831d1a372c0048dd30942028e0758d76801303141e98401005a00246a18f6b01e6028a076cdcf0d5e1e42075c04319ea054407286330c6a19b431f8145008633d40a8895b02fa05ec6e98dc707de156420d812281470efc6e4804319ea35dc0a8802d12b613741fe8071182a1cec11081870086256c09491230352004c25f92068117256c7f692752461010e02180a31b9203b40758dcb07ce3a640758dcb0146022c02180f106ae1fc456040ed82d2373a075c0a31b92022c6e880f109ba00b41cb80eb082e3db46a18447090a1bf4364865900121e3c0748dd3083a3732075c0eb1b9e0df40788f6d1a8603b427987be81db010c0458dd1014637241cb80f109ba00b422390010d9e150437f80e9091235dc23e80ed17ad03ae09b80a382da373c0518dcb011637447778c15073e022c0b68dcf1dde30540218731195e028c6e5804b1ba200b43d786330c72196437f819b082e046407580ed1a8635dc22380e88337022c6e880f109ba00b4242894882db028c6e5808b02da3742051c0a30716373a051ca0712b6010c804408b8146373c0458dc9086a022c6e4804312b641448ef896d195d028e27d80f080872de4078819b195e256c02180a2824736fc0918dc0833700f40a780f102b6066c0d18d77129200b40bc822509e613ec6e98dd117ce)) (q (ReplayFast.packedGroup 6 0x44647692e700a103be44c88ed022223bc040854911d2170c07785e6822322647a280efa5d61d12025c04b037204448d9851d01dd06be2b38758834f169c383419d97de248a0cdc3650aa9065625a8426830b15a41e641838b7a276a026c0dd009906064e88c8882fb07b44a2417b8bb609a2046c2fb011905c6259822d045e3e2a0a9c1030966054a0b7c54f00a105b6885870482d71bb41e140b580a222fc512800f1436153c01c8a231272040c355838080a3014405a85b902de05ac50e817114ba05b41538eb502ee127c39e41778ada026a0b8c16f00a22b241828fc713921c0c1c6416b95920c340bb8a5d02f61a6c15381cf02e21aa435882ef04221e740b54171959205c405a417b95920c3435383c310ba239a0bbcac905ce239c5648f8f154608541e1416f959225840b78a5d060a1a7c473416f816a05bc15386a30e121a6c3538961159205dc0bd8ab911ce324c1e1417b9db2116c2ce8aa3068e0f0a0bbc0b5159228740b8c67b0a9a2b0a0b7c96102d62b240b68a1d061a073c3ce821105de1acc75a8cd511cd05b60e782df0a9a075c4e482990d9a1e7433f88a6816b2b245638f69039e11f45648ac71ed2073c05a80e714b905ae0eb89c8816b2b2456385c10bce1d3c36287450d623da40e783051dee3d742e68211050e05aa028cac900a2297405a860b158d05ae4d389c8816b2b240288a5d060a16245d880998ada0bec05a4051895a026417b92ef00a22b1a04ccac9139205ac4e4816d143a2b14564809924521aca0b6c4b515461674349405180a22b220b5c71d158d05a69398a4482a33cdc0e2414797de399c3ce41399196301209bc5651d99048e4209113257504765a082a68237075c5a091cc8233073c23e40f783b60a2c1c185a881e70d9c5cb405f87fe017c88784cf1066079202fc0f3099e017c2ea88670475017e0798037099e12ec0df81190312047402f811b0b5a168c2528b4506aa238c18d80bb0502069c07b82e502be00247f5853123ba38ac66183bf1c3d047608c818901e63efa08dc18901e600dc26784bb00be16b42d184a5168a0d54847908d11c642d418d80bb05ca069c07b885b0f0e14f44f34119a21e133c25d861d0c3e16b42be857f094a2d1416a8b6281ef05745e940f3a21e133c079819d0ea606948d080bc81e70c5405c80a9017603cc26787e10976068c28883e507e2108427e861f0b5a24cc19a8337004a004c1d881b120a630aa079c4cf09760bdc2ef80f3034603dc252811901720fc40a6861f004a004c304833725522fcc1294119834612ec26780f301ee2d8c25240f78b5a105463c861c81e7133c25d8b4501e312a41ee841317ed03ae2b0892081b7383c8d940cfa5da036c22d85bd019e3a2c2918c5881b7003c02e40cf88b6110421c80970b6215ac44f40ad896a37dc77a87ce815713d42fb409d8a9e00e2013c5491f4222ec3b5400f801e007627c80ea801f152401382e921160cec067856b004e0ba40078f3703461ed477890c10b76414c3ef908b0676153c0ce85270a9202741c9851100c6007416886cb09e2132c4358d16813b009c00781a503463f5c3da856b05d23bc4860908b0676149c2018784806b2b444e780338a0a2162013c5bb0ad6009c0078f3700663a1c2c6859709e613ec293854f05fa00e40b58c6b05d621dc30f86cb0502494a019c0270066427c587809d003900ce2dd80270ad63a1c42d802709e613ec20281a70bfa03c2013c5490a9e15ac013859901ee153c00780350b7615ac01385990afe093c42d803305d6003c2938784806700cc0f29024806b003c2b580270b32149c2a785bb006a15f430292bd1f9200ee1758784806b15ac01385990a92153c07b4027801e153c2c7908b048e4084013861f007245e2013c4f1001e149c79b85492006422c123851f0a9e133c387837b007204945e681ef004d003e2a7800e805b172488d401d89f213cc20187211929003e0168f67001e165c016400f806a00b406d85bb015a00740798b9504c6069c8bc800f0316061c055802d0b7602b400e80db006a03cc0d3818b0c3e061c2b5806f0c0a168427b803b022a282c4c181ad1a1e497447d40ab8c3e02ac2b5806f0a92180c1258bc30722023c36b811903e21f8c1f6811b078625bc3c3411b906a20e40a8887282332ff44ff89b481e700b42dd801d0072133c30f40ad8b1e00b201ac33d005b00d4056808f005902b62b585bb0676202a016c035034606940378549037e06742b585bb019e00b42cc840309e613e43da86d5257a410461590db015a25bc6118b7d00ca4b72056cdff1b56082462040858ae625aa016c035034a01bc0168283185500b601a819d0a92033c05686f701d616141fb81a307ea069403787b5012a39fc61581fb002a00940888f6b01e600b44768085139d02b605680af0b09033e0d2819d019e2a9c2bf857d0ef2205c40740cf8ad616ec2cc844509f21b5201ac56b006a16642798f35019e00e4175861f10ee0a0461540cf8ad600d42cc8f35184e15242dd8263034e06240c382eb019e193c2948f2503fe30aa067c2eb1d0e0bf41298f53185500d6047854901ee15f42bf803509860b5494487f9111e262441240358ad6046420280cf05d600d429488650f0900d62a480f70232101407580d5014a02842bf84cf05d6284c2dd84930856) (ReplayFast.packedGroup 6 0xa40fe84c50986134c10082138a9e0dc2100c1250a9e165c14b8958833714ac1e1838f097e0be42dc92a31eaa05d41b891b3210105d67f5812481130cd4000408584ba00fc3634071a3ca22a2000c17500e200041bd84d2800300040ed854f02ea02142f985ad03461fc4044811503c633a2038c0010a9e05d404281db1a2e369c1bd8bf3214100062a7805102ea000404285f30b5a31ec03881a30fe202247aa81150402479473a40718a9e01440008c7b1d163b640388a37149a231c520837f099211b47168ffb1c7501c60ba80010be616b463d8ed903e601c400484d3016a180c21c41758a9e066c0288c7b1de63b647458fb500020804044814b037628440ba420183c6080448091ef13c508060f1837f17be010c6d041f18c5a26820ddc2f725dd066e000850106be02140dd40ad906e26ac1d2839f1bb101261c7839100520802000c54f0be616b4000819b03e231ec0248221015a379a0f8c4ad087208ca024c001010a31ec0f881db05561a843898667163e07c40ed808505561a84389866718f63a2c024821308d2247c0f881db010a45743b382ab0d461bcc35087130cce084c444819b18f63cf417f814b06f62762109cc7b161501266d38bf3010a345c024819b0be616b479141f1833600040428c7b06f643ec40241ef962e1194028419b8002021463d835f0336153c0f781e303e227d44f289cb03b611946d341f18336153c0f18c7b010a00041af81ef03ae454c0288da708ca2c0a0f7cb1722a627b20cdc54f06e2066c0008c7b1d1615b40a582990eba48e20cdc0010d023a6a000c5f30b5a000426081a30a9e0d12000c001011316e400e877e80033d540d18115010a31ec76c8faf04b606b400088a1011222d2056c5650ad2153c4fa408583de021463d8261034602b4745854f09a60dc40cd810715da11cc712419b91ee247c486819b11d107be04285f301fe16b463d8ed9087a153c7da8e5d025606b447480f3122502b604285f301fe16b463d80ad15b649244be8103120502b663d8085020e240a042c0ad18f63a2c76c808503e207bc57081f3001202d417c823e83df02b42f980ff0b5a31ec76c81ee83e302b42f980ff0b5a31ec76c81ef010a02b463d8e8b1db207c40f980091cce2fbc0fe8bfd016a005417b8bf113be201c1098af883e307c40a780ad18f63b64045823f858a1a3c5f781fd17fa02d400a82f717e21e84219830d197d07c604285f301fe16b463d8ed903e208fc12082c51cce1a3c0fe8bfd016a00547d282f717e210ec49589730ae614f2120c08b015908fe0568c7b1db20be405a808a83e3021405685f301fe16b474581f10346492402388fd08d201c20f8c085015a17cc07f85ad18f63a2c76c897703df10ec0f98603001202d63478bfd068102167458417010a041c0f880b503dd07c6745890883df041c0428e8b03de117448841ef815a01c663d8ed903e600243478bef03fe07f45fe80a7002a06cc7d283410bc201c4035900717e2332205ac1a30535021605a81a3082e02b463d8ed90b72042408381f300120b143478bef03fa2ff400a81b31f4a0d0474e8bf11146021412440b5820e042405a841709a602b40f781f10a9e25ea0f8ce8b013a24020f7cc7b1db207cc0ed800917de369a05ac0ad020e105c63d8ed901de134c1bf81f3001238b4162868f1ff64a7a056c54f01fe17cc2d68c7b1db202b4328843d1cba07c47da812b035a232446188c70af203ba056c54f1db202b45158a1718f628b45138579008e068c11f893a815b153c76c810706e2230c084854f015a31ec7458ed9016a287c523894303b6068c0cd81ee816b04241208939016a068c280862b1435090608482411282068c0cd8a408483117c1b48e24815b17cc07f85ad18f63a2c76c8a3f14a2153c5128a4d048202b4519424183b619442bc81ee847f3b6408181091181051e76c854d05321b340a3867f12b108f65f7838f0532225c5fa8c6d089e317a11dc921246a245a11ac1d713c508be2b28a0e844b13ac8f5805f08b6420407f8f5b07c504d633c80bd0c3609dc2cc404f845a04d41128133009d08b61a48a2f0412081c6714225826a443210fc73f0d0908566258307223a080c15a41f18a9e29040ed81ef8aca146c1b38a1a83d315b40f141e58eca0aa20e2d1f50765025e04b81e5116e140c2ae850f03b6145438a86f3038a22c407791e1115e122c142854d06ae0e3a0e2c09701de076c28781e3116215340e288b483cb03bc04b84bb0a9a22d40ed88b10a1e078c2a685b9038a47943a88007205a16620e2c37f038a17c46d041c58b9e0dfc7aa835d1b6a30242cb83a5082205cc0f6870d0e322d6204bc5b9038a216c260850f091615342dc80ef068a10fc2d685b50be61dfc1708f5503b607942cb81e90fb21cd404b8f6d05b600541298b5725520b720f4c50f1fca24b4398825304c6087a0f2c5b906ba24b444d41c58b72216c0e241e1852e0e3a0e2c0ef03b6143c1b88367022a15340e28d1119d617c479b82971a4a2f541d3839f1a4640ac68f41c58a9a03bc1b3881104c106d60ed82ad03760fec35140ef81de23aa088ce850eb217dc14381cf0d7238a412a40ef81de48d402840ef8a9e23b407781110102014488a88ee822323b42a4899b11d103be07784ad0222003c84582330d020be44568989119d)))) (q (q (q (ReplayFast.packedGroup 6 0x48406d812f05ee04c2097c07700ea1eac3bd812f0fc904c62dc87ed101504be63986ba824302dc096800109161e2c3de810320c5036e000848b01b60484007884c824301dc03c81dd1c19036e09080db03461dda096c0b7025704ac44690650d7a1ca2095c00f1101048603b8075021f411435d40d19e5a0f2a05bc07700ea02dc06883cb0d6a1adc3718677021e1f4425986bb02ae1fb442a80ff018604842de84bd1d3a1fda090c35f00f60612087c3cb0d6a1c9c087888120ca2232087c2f90b76043a068c0b301a1043e3f6911681a31fb42dc809b01a21eac17b92950f7a1ddc06dcf8f03920f2a068c07701a212f4803877b208a054a068c4b300ee01d48dc810302121e2a05bc07700ea21e405b87c7097246ec3ca40b781321fa4059c07700f243fa056c82700be207a049c19912b902462b682990e6d02267b7825c809f468c0f3404b83f643445064035806a06fa00cc1bd185900062a68f550a9e02441b880910032012c76c8093015a134c45e922323ca07fc000804f17e6078c87490a1053202dc04480b3009a1bdc4af8ec3025e2fd460e823d0562289205bc1e301223b6400c804b09a603bc026823c809f3b640258019012602b48f288bd03fe165c14f40018002006404884d31f7a0a5c100804f01dd02b6911812c81273b647d780190122134c76c85b9015a2fbc5f981e3052e024c85080db11c20494077822d016605345e283bf18a902b600085ef0096006404884d31db216e40a380ad024a114c1c740ad89a608cc077805103b634fc607811f026207c2048c01900963b6414880c5012202b47808c6b081203fc087854f0362153434081e502e605f40cd40ad852202b42918892815b3b640568fe5034902b62a68fb501220a4476c804b018a3bcc1de829e81230244148852511250246148868103c500660008019098216e404884fd06763faa048c1a3003213041f589868033068c76c8faf0a9a04540258ed901220acc7468ffb07220124779838f23ca13f40548017095a3c44056801901de22a40f992e10241006608a8018815b045413080ad016e0342048c115009602441308971015a03447aa80b681a31bb455240b780ca11b45ed40ad92e2098407788f706ca117c8c340918002012c76c809107f23cd406880ef08de02b41bf9093016e07f40f98c19138e0cfc22540d1800202442dc833b1d0e01c4000811501223cd419f80d100963b640278d6d033a18441248849001e04ca056c0011e6a0fe40258ed90b7203bc237837f0bde02dc0f980ad0d1e218c3d38bc108120c343a3800f123103460008f3507f204540258ed91f76034c3988f11002a07f402780ef08de0dfc05681f3016f0ea44604091800204540258ed9016e19fc068812510d60cfc048812b04b5034633f909320a207f406889c7053d02de000811500963b6405b8fb5212607f40f780ef06fe271c19f841083df00047da89c7009d02de000811500963b640f780b71eaa0494027833f179a35b40ce8611046902de000811500963b6479b8bef024a02dc423833f142e118c11642358dda270a0f7c9a901dd02de05b826103e6047c6a28c91077e3522099d13903de08d408f81330886337211ac1db10de010c89c845712a908b6077886b01662f6a0f7c1d703b60d4402141e98b7217541ac41e5807a010c0eb91391cb60e1a0d2c54d03f9066e0cd846d1189066e0778469143505f62e982ab0d421a6c38986a70c4a05f40f78667163e11a448d417d8ba607cc3f985050572047c48a417380023b6419a833f02b636b44ac8d731ada0bb46c8414d84a2398a099c1e319be33c408f913880971534025404f867e013a095c22d03fa07fc0ce80151059033e363825c816f4b8408181071275024e14c81e280e314940f4404b9db20f0c07980b7118617440f9812b03ca024c02588451de601c2025ced9016e230c07985d103e604ac0f280930786012c056803d1e6a066a049c8c310c604ca025c0b701263b64461812b05521a8438f871301e617440f981e506be05cc480804b10c624241db8904809700047da8ed911860f0c02580cf17960e7c67d40cf822a10dc0678133861a2422025c5b9009633fa095c093016e227407f8109210223c205bc3c301e6024c76c806502fa06940f98f5501fe000476c8335046a399c0fe81ff004a02dc0a6812b124e04cc49882ed17fd04ce07f81330cd60bb45f04235983a04cc7d78be4834b040c49e417d878603cc04980011db205f47aa81a503720e3c4cb81fd046a07cc51a847f171e199419f869d21ea256211ac3c30b7202b4025c5ef009506960328bdb08fe28d40f98bcb103207fa0cdccfd19fe0e8467c417d82fa0694037417d8786019407980931db205f408a8bdb08f2289c2e881f303ca2f2c431830d24cd05f60798ed902fa066c4d281d7055a003c350919d146d066e2608ed9147608d415686a10e26199c0cd423589823b640ed819b8f6a28da0bec4c101e606ec1e1806503e639bc00781748127024c2a680f38786153c0798b02809f013c4ac417583b608d206dcb3f205641aa049c52b0336036c0cd801703623b64295802903fa008c1e18391216e3bcc8f281a301521e0483588a90a9e134c04981e302fa26da06dc001002e06c476c83c305f216e411f92a302ea0dc484085ef01b508fe00b81b11db2) (ReplayFast.packedGroup 6 0x12c4ac40218ad60574054825700d5007e010801f21ee07ec21192c312b100d61a180410cfe055c2ee81eb001e152402a8d2f0ad6057406c80d70b3215c40b0851f1506023c3f3803482c315ac0c740418282177402a85bb008240ba0a0c56b0b66063c2ee85b302ae15ac0b0815d0152050412b80688283177400785491056059c29385bb0b6a073c02a8d2f10a203f492982bb1bde02cc0a041678ad6055c00780551a5e16d42d985bb0a92177442880fd02c20574054806b053a25620b0c0550022008c87b86e682bb21442ee80bd0c9a17a495c41578632062c84e4135801e015424840698a9201542b5800f0a9e20ac2468d2f00d2101c09a84d90c3a0c640c9803705c635740df8f4302cd01a602a800f0a9e1234052806b039e414c79b80b300d105062b88c8f006901a603490a102520bac0d640b39dc20612035c0a5014e0154007854f1a5e12342a488bb011e07ec10c91d500d63f0c5d28a8313ce27744e7840b0c4101ae697848d20f1015605986e90ad6064402a854f001e14a42d891f3035501560c891610a9e0574059816900aa05843d440558a9215ac3a8836f1346023c28e835f001e01540a0806b0ae200d40df81bd03362a1c57f81d702ad066e0cd8d9914f9066e1bf846510e1015604791d5037e0d7c02a81ed21b6066c0d281bda3aa279c4f884b10db629d20d2ca8317661ccc1cf828b197637a41148d968337298c4e78abf05164a4c25881f880ab023c0cd8a63139e30ac0eb82e300aa08e20cdc19b13ce29f40eb828b06b5066e1bf841082d3153c007849482bb153c05981910ad6003c2c7916125863c1c30d8277097a103494a84ab05fa21d418d91f308f64922059c56b0bb606443a885dd006e17542d6800f23aa458425e84ab0e82423c263861518c60b8c0df80b3001205a40ae837f03e6288a0aecd591bca288c0ae84b10ebd06460c8854f032f003c60d4191832215ac449836d086e10bc3e641918ad6224c25e840d01861d5c89487b8831f3cdc7da8528830b08942f5417d83c611f203ac4710a25003603a800c80630fdc30b803082e7388c2938da482cf14ac34780b282cb075c95a415d948a28f42328a2282af0a2c1bf8d9682ab065c3fe414d831e064469841478be21a12042c67f0109051620392751ca504ce00090a4826317c462f412f98723cdc8118da1040637e2087c2df0622043a096c479244904ae24580008243158c646410f8baa187416b874b057903ae403827b0452364a06dc1db165d0346084917c817f135c26c82568167022c51e40ad9666017c58d4079847601a405688dd25da014c4528921117224fc0eb80be80d3034447d8921015a237417c8069117212fc95189170fea0dac6188079230604fc4104069961e245c07580b3046623ec487873d0de201a448340d1816608cc47d892122b2229205bc2330eb102ce007823a815b02b4492805f121e02cc05b80ff096203ac76640b3815a249402f890f11f602cc8be8906816f017c60d40b391f6282c0808109021602cc48b8921016e2c3c45c40b780ea02b4492805f0466158439e86f10bee1ae43ac88fb0f464afc86b81d3060605144838d2f0ce23a941b18622816702b4492805f0f12243a056c0ad0aca245c007890f0ede241a056c3051f8e22e405584b5015a16f447d40ad8ada12c425c890f0dae202a03cc8b90aca24fc9198bc680ef37ac5314075815a01d482e87450bce171403b80790166217a056c07520ba1d1405640b383b63832056c5492192055203dc1150b7a41ea03ac07b00ea418c05687bd020e1dda056c07b024202b403a87d520c603fc1e586b100be1f1c06885d52102116c25884e280eb048406880b300ea02dc06d887c816f418c02f81030f2901d6059807700ea02dc02f810f008d02de090807700ea043c42b40ad80f602dc03b812d01590486090807b025e04c409587c30d72253a098c07700f21e7c3398f2d05e504be03d80b700ee04b63d983cb0d6e19dc0a987828243034403d80b700ee01d409087b3103e0f2c35b86770d76207443f80ff0972055a090c07700f20c1417986b30e223ad4068807b025a1f1c00787cb0a9a04843db412d8d3e04b40078794825b455c3cd412b80f602dc03b807905e61eca068c07b0fa204ac43c80b3a08a1e7a03dc07b01a21a4203dc07b025a1fdc05980b7104601d400787ad110104b603d886900f60f2c35986f1025a21548f0883e825b01ec059814f0dae2002059c4bf00f6053c05987f70dae21e403b8079096241bc2b2908b110101ee05b812d00f6026403b8079025e0bcc35882a4825f01dc03c90ff0ff504b604c80b30fb501ee04c85b90baa01ec8fa812d025e34c490281eb026204141d9413186320c2c290412f825a01ec04c807700f204bc2908131093a35ec33f8bf91d8614842bf8f6500f201dc6bc85b90a9a44141038d74826304b404c807b025e185c8fa85d5097e20a424e85b900ee01e42db8131057635ea098c07900ee360497882671aea1b7c0aa83550a6235f2097c5d503d504b62ea809903d601ec09684a123ea17542dc807500f234c4902818f063632c415d8d09076504b62dc816502ce1fb4302407b8132175403b807b00f204b40f58d7e825b02640ae85d500f601d403c81eb196504863e7815481b7418c07f887e816f02dc0d180b7025a)) (q (ReplayFast.packedGroup 6 0x9d42838f6481932d447468f63169e0ed45a540b580a216ec2de808116be0e8c5ae40818b7616e42a8808116ea02d42a28205170102d602885bb0b7a1d8a040c0510b7216f41ce83a3074e02042498ba8810316e42de92fc80ef2dac110808104e6432c03b805116e22e6423b8cbc810316ec2de8371010216ec2dc85bd022e26e40c2408196e608a45c440778b7616e40f180c880a305dc02881a302ee01dc028800101de0f0c245817d09ba057443582a90d361a8c35386f3010202d416f816f02d21f4c4b140b582ee01dc1e180ef0916285c3e989388103172c1868ec880a305bc0ae8a5f00a22a9407784b502d501460ae80510102272c05a9034810345040be405182ba258c25c817d02ce0204028417d80ee05740b783df159d05de03b854f00a201dc2a6815d0f122aea0b7c54d00ed057603b854f00a205742c541678a9e01da0aec07702de17d44ab40b58c0217fc03b815d02ce02d403b854d246a298417a89cc82d301dc55d86ef154905862f88d9e816b01dc2a68077000205842ff81bb0a9e078c2f88601016a164c41e416182c2059e30080770bfe4bba0b0c07705be17642dc854d0a9e164c2c881e300a206cc0ed8f55061e369461580fd0e5e0b2c7f28d3b1b3e0ed46d18e8d093a368410d8da882bb474c028407780ee0574035807682bb0f6c028408189ea304a03bc15d139e059c02881dd0ace1d644d9815d139e059c02881dd054e1a7435f808115aa05840d1807682cf05840ae89cf001e00e42a48055037e2b440588233004d05864b38161001e2afc259815d139e075c14a416192ce05744e7805109721f5a0aec56d02c212fc17d908b02ba162c02841618122259c25c808100a22b542b28c13254e2aa427a805314c5057639184b10b422afa0abc05f028723d4023808123ae158457740a38a9e2b62039c073008e143c7a788f903b60ab43518669171e0202039cf4f0a1e08cc04083690369001602f8005030a1d14119918c800b001401bc0370122007a002c1850e8a01cc02f8233028600141128842800b001402f80b1008e00d411280a2828741b44c74073806e01cc048814280e7055c0a182fb0712001402f856d10a202c4059808d015201cc32682ff050e08cc0c287450e9e1b141ed870b0652158454641498ada0bec935864c8287017c11981850e8a007c368412188fa02ce0e780b28163017c05885dd006f001401b40d196221a2c8be40b181a204842ea85db037e177451881f30b7e024457b89dd0a0a47343508adf0161048606885d50bb606fc0a185dd0b7e024409081f302920f0c4f38b1103ae1d841e281650066012c144828d0aea01944274149881607cc0a489cf14020dfc28287390e3614da0a4c40b03e6075c8e687ff068e1a8434d86890d4e18941058ec70a0a0a1c17f899904fe2a62090ca3d14a6024428289af02421a6c8e640d18baa08cc0a48af10baa2c1c58d80d102ba254c4c5875882bb17544c885a30ada1b5c88b41498baa176c16081be8287175469741418b6a4bdc978929c81e3153c078854d00023fec02680811eaa051c2ea80010b723f941b88e5d0856043c28640f18a9a03c42a78d31066a3d548b7858d043e0202078cd3100020cc48b785b90a9e0dc42188eb281d714fc60f40bd900e03ac6288cb6811f3aa42f540738c3a0fdc30d4005811e01cc05e80f100a60014309848108f90016047805f183e001481980f1011e307c0028b1900a6017c161808f183e001405e805f130a01cc0478c1f000a2c642f2874d0e1203c466780bf098e13841fc8c9f0b3103c605e808f00be11f40e780f100ae001458c880d17b102f60cf814105f233dc03984d909ae178c3ba80bd10a209fa0a0c2f919ee02fc03940f1811e141a039c7e1000a023c02f8073027e1124078823308fa073c9688a491282119c8438a2a80e701cc04787e1000a017c0a085a30b7e08940bb847d130a073c0a1905e82831f84002808f00be187430c82ff028215f44018418828311f44c28141039e050e9688561149105062fb86b905e101ce0a0808f0fc2001403980f102921ff45758353028203c409f861f044a0bfc1e485e481e312fc07884a68283023c0be4135897a1ed40c8412f81220152090c5cf0a1103ce003859881232c3c00780410355022640d920d002a3c440444041961e15bc0208299001e3a6c40c875d0b3215242c24041808202442a784fe81232c3c029831305ee02449548f0d1175023e04785490082073c2f181811e4d01a63408054801703cc005404b976a0832005c00b1606076c05981be8017002c0df404180ae007a005c1850e8a1a74445800a806b012c0208a6d006a29c40348a6b00d7166c0c2406983b601042978a6c8097012c538800f14d6010473e8a6c8097234452b8065001e29ac0208a6d14ce49a42e7837f03b601a40358ef3071e211414b804a80d704bc7aa813080d308345ac87190d05012e1b38c0680831524535854d07b629c201ac0470a9e29ac52b857914cd009e282812080432c940a189f0803f153c09a8851001e177402a856b1a5e15240ab8141006a007c0ae802121a2414c21180a900d10086007885100aa34bc2a48141006a007c0ab85dd0b7600840258311183e010428e801b004e0b72025c1570282003c42880551a5e152401a801f0ad60574054806a8083) (ReplayFast.packedGroup 6 0x14c03ec005140201cc02281dd016601f415386a10d2a266412d897922b601e410e8ca9050e040c7f38baa80fb00145008073131601140ee80b3054e1a8c37986a10e262bdc345807c8167068c0028a0100e601140ee898b081e2c92039c07300d60272039c00500f2266408182a90d461c240358b3b001e2c946498b1080d7001401b806b153204d400280b2806f001405a800501b601140358a99006e137403980cd054e1a8434d87131e5a42e40df86610bb61ff435682ff05e204fc25e840d095600ec90940cd800a1fba062c005001e0dac022406b800a01ac062800f164903160028037018a034457b40c5825e01ae002806b016b017c592406b80d6001401b89990966294c3f788f280d7001401b8999008a1374039806b05fe1fbc5db406b806e427426381d5000a00dc4cc84b30fde1e5a01bc005006e01ac3408af6806f001401b80b395ee01ae002805f164a12c403c86ed162100de00291d51402017c59284b100d21f24022400580d6001401b80b3044a0f6c58485c50bca1d144c992eb166102ce05a80378166066c0c287450d3a00141ed8507018a00dc30580c587b62a22059c0c501660014073818509621d141ed80cd20da2a32066c1850e8a1c2c30581f6818b02cc00283db163a3d143a287430d6239cc07380c5150213a411940c5800a0f6c58e85c1045e3d3201bcb31131227ea002c005030a1d1434e80c5006e0484340805f0781031600280c50d020482062c0c5030a1d148a687c0818b0154002402780be46ac02a80b10a9206fc31780270d1502b61b28050808b02b40628045033d03164c880cd15e2042425b80c51d9903360228a8f00a627e44c8807902060aa475a80f4818b060c056c079015a054c4c84045823e2c1c06285dd00f202b44c88103008a2a3c02f8b1b18e208da062c079015a017c09d409f82b2089a022c045131629fc062809f1321031602280c4813f27e4417809e808b2cbc02b8a4b034a2c1c02880cd008a1e741088f5304fa071c0e581cd081212ec0bd8b1b037e1194282872b0df61acc26391e305dd033625e80b0808b01142c18550808b015c14c856d05ee220c78682590292197c02f8053008a074c24680cd126d052614c81990291047e1938c6903e202b60a781ef02e2047c0564171840605c40fc8a8e840705c41018a8e82e305c4193819e82e305c4100c14f03dd05c608f8b1a82b317d411881590cea19dc75a86c3055a05c419641838402137448b89910206157405682a90d3a1afc9508a8f0306262a100c9170bea0804578415382060aa435187090de619dc58d8153027e2c6c5838c4f08d22e14224419f83462a3a08fc98b096220bc3ac40c593f2220c53f8b070332245c0cf8679183e292c06285d3023e08142ed8761037d08160f5861b066a353a101c30516363a7c58342018dda2c1a0fcc32716c23f1c4fc819b03e3264434f891683df1b5c2b681b6824b14740b741199b5e0e7c6d84105824a0142005c1050a9a002c08c82c114ed04662a7810594fa234c082811914ed04160f781050bc601a6034803883df152429985e3006a486408386ab2079046653d8beb030904164a6805116fe040c08c8e54807700ec08241ed8076114a063c03b018d079601d8eb2808b00ec02241d38076251a0e4c03b125d03f601d80fc813700ec04d417b807605ea0e3c03b1915070601d81c6837b00ec29c41bb8076202a0dbc03b222d06d601d88d4835b00ec19741a580761dfa00dc03b0035066e01d885a832b00ec442419380760b220c8c03b0381063e01d87a6831700ec4304181807640b20bec03b1fd505de01d8e9c82df00ec2db416b8076181209dca4b16362c1c09d899082d33d74111928282cf1a14028415d871e3bcc5cd40fb83ba1da2079c5651d2503be1b3805081d70da402840c980ca03da02dc30100b502d608c8f68811f0b7c40780eb021d02060ee916c80fb0dac51c819480773d5401d40778742014201dc0b500fa2d4c03b85bd0b7200ec5a6805125f62d2c1ca80c916a101f603b807d010200ec7fc8ba2807701dc01d85f908a213bc079408180fa01dc01d85b90b7a023c04080c91719020603e8081011f00ec2fc80f2810316f42dd85b900a229cc002807700fa03bc1f985fb0b4e3a3427784da80fb014403b84c70b7616e42de837100fa02041d1839914e62e9c2778233011e06da040c0510b7616f41b8807d00ee16e404080c989de123203bc5bb0b7a03240288b6b00ee0dc403ec0fb074a0e7c5cf407780ee2dac064807d016a03be7be8207170501de5b58051007616ec2de8b8d06e201da064c5b90b7a032405ac5b90b7a1b2a03ec07d007617e42cc85b90b7a001c06480510b7216f4249864081032e7c5d0839d169501f62fd845b09fa16e42de8d2e80ef00ec5a383a5171500ee2c785bb0b72154401d80770b7616942d185b90b7a165c03e81e30102151c05a8b4312a6274c064c49316a502d62dd81e30b72035c823867f1d12005c74c88952572141c4a940818b2e151481185bb007601442de8b51169a0e54963403b8b2e02d474685bb0b7216f403e81e301020dc444a895301ce00ea05ac0510b7616f42cb80b506e2221a05ac59700a216ec2de839d0e9101de2dd822103c6408c11080770b2e02d42dd85b90b1e15442d285a3167a2d0c4a980c90a8e))) (q (q (ReplayFast.packedGroup 6 0x2432011c00d003e153c01b805f0046422434084ad070a050a011c01f0a9e008c0288011009a3bcc7da840f0086075c0ba847f00ca27d41bf81311871013600f805100221cfc02b8f550099015e006805f003e153c0118143004217542c68def05fe3f1c1bd8ee508b62f3a011c01f0a9e078c028801100be076c1c2851b04660d7c061837b0e7e00f42f883aa801b007c01b80990042017c20b8233003e01442ea854f0022008c03a847100ae11d4157870b1d9a1cf437c810b02021bc40eb89f50fd6278c0e885cf08160dfc22a84591d4e077c1b085410019015e02f8417016d007e0028057003e080c0028057003e00440df805f008a140410690591d221c5c25886a50781015e01b805f01221a0402280570f12011a02bc091008a00442c081be8043015c0108011037e00dc04080910d0201142c080348103001402b8021002206fc0a9801f0e5a0112010c037008200142ee8851003e17a4010809280af00dc02b80638ada0bec0db40578a9e0014047805701020bfc4b2808912ca018a044c9bb0a862a32040c005011e015c2a78def0ae202044dd803315190206002854f011e259402b80638a7645b202bc54f0022259454589bd0ace0156077851a806f001401b8011003e154402f810f035500ee00081aa806f001402b805f035500c629d89bf01022a4a010c027008a008409d4023a58a1d62002c0050baa04cc00280231d86017c07888e30655008e0118005006e17542a780110062103425e84ab032a057c0f24023800a00dc011854f00be02942ad814d09b2488c1b884a9097e17c404a8784806f175401d81c48063017c2474023800a17540088031004607b481540238062017c031856d004600142ea865f0a9e01440a2837101be22f406c80d3251a05dc1a5848f191d00c603180050baa004402a80370061018e00285d50a9e0044340840d097a156c0ca8829094e0504392403783da3aba018c0050a9e0dc40288055006e3cdc01840558ada0014835859905260d2a01bc0050a9e0dc40288023006e19fc026c147020900de3ce800504a60a4c2c7834a804700142ea854f0022071c0e5827d082610340f4801500463b0c1bc858d00a206c4018c147191d008e00285d5038e017c0f5827d042e03c41a58031211a238c2b68413038a12a430184bf0b1e0222010c1dd054e1a8434d87271e5a048a002c01100be008c2b58c6300460244028805f002201540268365006e08cc0df80270a0a001409a8159004217442ab812d0a6a059414682890ec215d4427400580be0044011809100aa0014026c0b1037e05ec0f9882b041612346978de0800b008c048805500a20ff401b856b002206fc02f836508e2001417181730ea212342c687dc800b008c048805106ca00dc02f8055046615ac04d80051a7900de011809100a2017c02a82330ad600440e788bb03fa00dc0eb928f02e20d948c3809b000900de0488011037e0b8c0eb808b01e9008e02281db008a1594008916d037d004635680110622176c3fe802307d2074c02640238a9a008c2bd8549041a011401b86670e2e1a9438a86e50bb607ac0f1820300a2017c1e0836709620ff41e385531b75013601185db0d5a00440f5854d0af6152401b820d03c62db40aa858306221ff402f87990b22026c02681ad02820724926404d80a212f424c8371022e123408c86c0804700442a68040802315ec0088549004615b42a6804d0b321ff402f927501a601141f485db006e415c0e78253038e3d4c0d3404d80be08cc34081ee80473de40aa805f19c2153410681e300221ff40268051027215146154011850e05543fe80510022152405f84d7064a15341018045041a1ab417f805f006e0d9c62d87170d8a140c7e2832909620752008c0af00be028420380231d32152403f806300221534744848d126d03460fc8800819b024406640b387fa014203ec047006a2edc05940738ada1a32020c041003b15b400e81768083014c02882f700f2125c69781510082080408a806517b5010617b856d00a634bc24b815102d601e402880411422045c0328c5480d7009c91a8044804f01cc022802700d601f40cf80d10aca03ec0d281f90ada0c141c684b10376061207dc07d033e01ac22680d0804f01f40cf8027034a052407d818503e24b9490f40fb897201f40cf800f008a304c34b8482804f05240138069008a01f40cf806b01f60342013c02703e20244066802780d601f401382070bee067c27a80d0804f009c0a4818300d601f40cf870b0d7e37ac0684183896a0662013c19b033201ac0688185046603040c14005800a009a10cc00525ad01160028044804300140104079800a01e2108c0050c5d06fe00281be841b00144a9420b800a2b7a103c00518e9045e0028116840b00145d64203800a262a100c005141507e600286d683ef001494241f1800a47520f7c005235507560028a86839b001449a41a5800a26620cfc005153106660028af6830b00145924183800a2c420bdc005146105c600289dc82b300144f84153800a27020a4c005140104fe0028a04827700143fc4135800a2912097c005162904860028b28823f001457d40f5800a26ba073c0051339036e00289e681a3001459d40b5800a2602059c00512e901f600280b3016a31d44cc8af700fa01043f790ce816b0014100807c8167) (ReplayFast.packedGroup 6 0x2a4203ec48b0019002e000800a80f3000418e405b804610340649080805f003400082a3004a17640fd82d9250e49fa00fc01f1c6e016c0178e2a80b700ec02d88451875016e01d801f1c6e02247798e22805f024c03a8c3b1f6a388a00fc00d0a9e016c711802f00fa007a02dc00d042600be03f80c3001a000401d80791c56122c20b807f1a2a116c03e84310bda3ed461d802f0356053c0488055121a23640428d8501ca043432986590cda023c6ad81791e1e18c402d408f800206ac8f68a9d1c3a023a048c001035647b40a78a9d1c3a3454017841700fa23fc0428d8501ca0434329865901d2356c047c18701962ebc00d8dfb05f6070c1048da4810b057c0b5855d0ee101fe006807d07da388c03f854f003d01fe006807f007a17b421680790a9615140c885ae80ff0fb401e816680fb3d540328c3a80e70ab4350868900ca083a036c00d0a9e2c74077800d0a9e2c74408854d1645015e011815c809b00041704047801a01fc023854f00be01f4039808300ae013414d4057800200d4036800d03b6015c04b4083800200d401c88531f8101fe00084dd035501f6237800f00e6040c55e81db00af015c0328ec1055901ce25c807301460032039c8f103b6040c2b2901e80db466c90f404d800200d400ed2a104da1afa000c00d000217c4006804d000201b400e848e80db01340398115007601fc03e8bd11a2a01b477991e51a22022c68a407f9f6a3cd403781b11a2234540548017013a0e4c689407d80e601f417b856d029606240da407d801a153c0f1800d000213ec06e8073035220647aa854d0b2e061c0c48c2b02fe07fa03dc39302cd01ce006804d0002068c247406d97a20254689404d801a00042f8804d00f601b4327404d80fa003403d82f70a9e15b414c804d00e501f603e800d00f600047da854d0a9e078c218842b0bda063c6158593030101f6006854d00f6000404785d9085601b4095854f103203f403e85b31cba40ea03ec00d0cba17640b780f9089101ee7aa80c3001a01b409580011d3615340dc838f0be21d740b3406d9126164400680011eaa17c42a6806d02ce01e67468ffb0e8101b600684c505f23f8c0068001085617c42a685931eaa01c40d98021185501ae1c7816680bb041c425813c80a7152c0064045986a386c04980891c323bcc70b404384260032020c00d0a9a0e4201dc54d001900de21c843d1e0200dc01d800f03ea180c2ff8597019d00ee21e8f01007600342f985d7007a010201dc00d007610f42f78091032100ee00684390c0617fc21e8f01006e00ec2d585d7145201040368084808304140dc838e807710f401e8105007606f40e0403b887a00dc78085b300f500de37a8023801a1314260803a801f153c006c06b001e0034011804300d5009e03f8082801b00340d54011987a389404c8e2c801b00340118053041a009c8a38044801b15240208551002201e407f8005001e0174006807d027e056401b80b302da138203ec569001a252a03cc023032e154201bc1590992036a011c023019a010401b8233015e01f4083807880fb00dc11980cd1d9900de00780450046009c020820d003a0f82011c09f006e01f401180cd04661d54796870b0d7e00143ac80a1023e05a40b840a1846603343ac875b0de61d54796870b0d7e00140508ea508ba4a3c0b48120814304bc0b480da80fb033401b823300fa489c03c407d800a00dc04f80cd023e07dc050807c806f027c00280cd006e047c0588171014202aa058c005006e047c04f81f71f8d00de0668037016102ae00680aa813f00d425a809f019a17dc35280b1801e02c204fc0cd046617dc352809f0163455c022409f819a08cc2fb86a5239a02440a94023804602c40a9809f006902c60118035019a473401bc6a51ffd008e0028023006e047c18280a11f8e05c2050c005023e0c14066838d033608ca04fc36b01a500de011803701bd008e05080b1018a036404f8005019a008a04fc005027e084484b80da8047003404f80b50046039a062c0c50161037e1b5804481b3003406682191d9902c6050800d02e2033490e40a1801a001406680a10156047a050c0050ada003406680b10142042418281f9022103360668569040600dc108800f02b205c48be80da81a70244022409f8212027a057c0af0eb103460688c37012a387a068c09d011630e2050c0a1023d03268d98438818f01a461c40c1919a1a6a05fcb3113ee45045464083810612aa05bc4b5010202b421440b1801a3b3200fc01f08d5028608480e6803b00740d180a1001e0804000811303c6214c100837101de0582057c1d702e10286095800f00d501461d68050813b0e54028409b8736014204cc39900a102561ce805081270e7c028408b87460142044c3a500a101960328050810311e40284075872e0142034c3a700a1015e236805080ab0dfc028404d802a0c7a010c0210d1d010e2a780688073055c5794037800a0272011c4af0181008614080c6803f143c2304011800a00e2006c4b9040a07bc06881cd001e01140ec85f500a900160068005003e153c8a6400d803e00dc340854f06e20bec008805f02a2003439f848f02090036010832700be24a2002c005003e01442a78021006e004402f800d0046011c34092c507821a84389804313d6242c14580650235010e82c89ed0192)) (q (ReplayFast.packedGroup 6 0x1e00980eb002a076c00b800d000e03ca00bc4b5035d005600980eb0102041c15491870d421a8c2fa87130de610942cf81db0a31004e00280630002244c08389f503ae0ab435186f3016d001e00382328023001c47b400b800e2762004c00715d900160038005000200ec4b88261026d001600080050076244a002c0070016020a001c03b000e00d425a80010022027a000c00900c6001c00080350582003c05a810901460454040800702160dc40018d248003001c007800500260024160806310a6264c000830501820aa2009c00700260014007814f008e0b0400589188027001c0a780470c5200042e48767060a1832005c08100ca0172004c00705820024002800f13f6246401c807f01c2041c14580728013003c00582c100120c1400085c9005a18341458767109622ca005c00f0582023c00080330185002600480070582003c4aa4009800e00d400085c90455001e0048007097a1034001800b2102004c255849b02c605f2009c4bd081a000c37a8439004e03241a78645024a016a005c4bd081a000c3e240078006420401d8057007a002c0034011815a020491240018c0e15cc295800f0022000400e80308023003c2b980030b9215c42b680110142030c032850103b6012c153811d0a621a8434d82870e261b6431285990a2e10241fc835f006e034c0284011801e004416089148023003c87281db1f8203fc083908115dd000e04c80028017003c2178023236a0d140ad84aa801301340014007800602640824003800a002c0078003020200241b88006801300ec1c8838f048600440c98012800f001c005803b001213ec0b34011807600441c840138006032405c81030025002e01d800a8027006c1694011800602ec08180fa8017002c911800b019e001a005c0030012001c24780c9012e002c012802905420e3c81d8167085603f2005c1fb0016000c003848f005e06347b88448801703740014009800601bc0d880a7014a005400981fb025202c416940039f5e00ec0018009001e004400581e3052e15b47c380170032059c75785988033001400188bd244640ac2c680af0081005e0078f870b2e01aa005c0030012002c00780111856005c50880ef01b203e200bc0030012003c0088c2b0b2e001c065816703da0e3a008c1ff03fa02ec45e80291fca01ea004c00b0022003c0028f35003e19fc7da81b1002a005c0fe806f014e02940548efb011a0e4c00491391b4202746cf4011801e19fc01f81e31f3a0bec199400b800602aa004c009000e002c15881a1077e03c2005ce17013a3862001cf55000e13ec00f800b0076017c03c8ef3000630e40438c348007017c03c8065012a000c70c400b800e007c068805f00f201f406581ed03a60e3c05d80b900a61514066800901c6037c0018065186d001e00c80070b2e00ec8f280550016003c79a81e300220dc47f2808903fa0a7a005c019000e165c04885ad0076479402a800f1e6a078c0088a030015001e01d801f00d2001c0108071208e0112003c01f003201a4015804900aa001c007913901ca010c10a402b9e3243dc7789053007e035401540499b4e026c03b8da11de6367a021c4c71389010600480e30086039a00ccf5500760064034801f23ca004400785970ada16340488021184e16b420180ed06e23f940278c2a8033010402a80bf1ada003c01d856d0032012433f88ab134e1cc4008404180aa01040ce401180ea0042003c059000e0244062808a80b3001c02c8597003d016601d800700ee026c03480d7208e3a244cf8e1e800f001c020c0c50121001e00780db000e2cb491a8b36800f001c02c80bb014e003c0208091019207f45f78fe5002a3a2403a85e080b3001c0ff805581920242003c00903e6016403080db001e3cd404880c9147e2934042805503b603dc4d8856d0b32001c79b8da080b301642c68069003d01666158043001e0782021c00900ce016429890f8804300840388f35003e010c022c09b00ee024406480db1c3e010433e806c80873ed4010c071001e00ec04880690b5a032400f859123ca01d463180431fca008c37a81e71855002e00580db1856436c010819d017a01144d2830713d101c601d808b00e21634003801f1c5a01a404e8fb51c49022e2cb801f00d2035c8238e891c4a005c04e881280e301c404880c9011501c60078f35003e16642b680711b4e02cc962408ba4a62fbc2f0406980d2024c77980c71c5901a6045807700d230da045ce25011630f2036c09b1c3e0fd41f98e27195a137c03640938136025461e40898046049a03ac0751872022470f407580ea024c61b40dd81ea0b4a06ac02901523a6400780dd01aa3f9408240df81be03ac074410b815a00d205fc03b17f9000600080be8063000401840878002021a081c0010a15025e0008a9c801b025c00641018dde003207dc17f001903e600084a281eb000493c40f19aae0032077d089001903a6000883081cf000446f40038002000a072c00112c9037e0008a0881b73a2c00640d980023c1a069c00124d1033e0008f2a819b00040c540cb8bda0032064c5d9001903162eb800c818700045464035800200d205ac00112a102c60008320815f000419140ab800206aa051c00111ad028600088da813f000446c40998be20032048c5f30019023e00089ba810b000450a407f8002) (ReplayFast.packedGroup 0 0xf007600040038011000600040038009000a019407b80630015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29348 : (runProg 6 (evenMask 217) (s29348,get4 s29348 0) p29348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h100 h102 h107 h109 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29348 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4330,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5308 u117 117),Z969,Z969⟩,⟨(R Z2055 u56 56),Z6794,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3208 126),Z7697,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4687,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z5632,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,Z6893,Z2261,Z2261⟩,Z3505⟩,⟨⟨(R u26 Z450 26),(R (R Z4870 u76 76) u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u29 Z1554 29),(R Z5801 u107 107),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u57 Z2509 57),Z7107,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨(R u7 Z723 7),(R Z5027 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1779,Z6430,Z1779,Z1779⟩,⟨Z2868,Z7342,Z2868,Z2868⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4451,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5450 u100 100) u117 117),Z1076,Z1076⟩,⟨(R Z2157 u58 58),Z6818,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3319,(R Z7742 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z318 71),(R Z4746 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),(R Z5665 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u109 Z2336 109),Z6946,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3568⟩,⟨⟨Z514,(R (R Z4899 u76 76) u117 117),Z514,Z514⟩,⟨(R Z1603 u93 93),Z5845,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2596,Z7146,Z2596,Z2596⟩,Z3801⟩,⟨⟨(R u80 Z799 80),(R Z5210 u100 100),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1829,Z6610,Z1829,Z1829⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z7524 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4508 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1106,Z5488,Z1106,Z1106⟩,⟨Z2188,(R Z6847 u28 28),Z2188,Z2188⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z335 7),(R Z4803 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z5692 u100 100),Z1373,Z1373⟩,⟨(R u126 Z2386 126),(R Z6993 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3616⟩,⟨⟨(R u29 Z602 29),Z4960,(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R Z1654 u128 128),Z5962,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2647 116),Z7216,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3854⟩,⟨⟨(R u65 Z845 65),Z5245,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1939 38),Z6725,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z3019 57),(R Z7578 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4602 u107 107),Z141,Z141⟩,⟨(R u7 Z1132 7),(R (R Z5594 u100 100) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z6866,Z2245,Z2245⟩,Z3428⟩,⟨⟨Z387,(R (R Z4839 u76 76) u100 100),Z387,Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5760 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2475 u64 64),Z7050,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3674⟩,⟨⟨Z683,(R Z4996 u100 100),Z683,Z683⟩,⟨Z1714,(R Z6130 u28 28),Z1714,Z1714⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7256 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3879⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5278 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6748,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3069 u107 107),Z7614,(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4342,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z982 20),Z5433,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2083,Z6799,Z2083,Z2083⟩,⟨Z3231,Z7702,Z3231,Z3231⟩⟩,⟨⟨(R u38 Z267 38),Z4703,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u20 Z1183 20),Z5637,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2267,Z6897,Z2267,Z2267⟩,Z3512⟩,⟨⟨(R u26 Z459 26),(R (R Z4875 u76 76) u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u29 Z1564 29),(R Z5806 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u121 Z2541 121),Z7119,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3762⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5038 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1791,Z6462,Z1791,Z1791⟩,⟨(R u120 Z2907 120),Z7494,(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4474 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z5466,Z1082,Z1082⟩,⟨(R Z2162 u58 58),Z6825,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3328,(R Z7747 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z322 71),(R Z4769 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5670 u100 100),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6950,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3574⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4925 u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5852,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z7154,Z2611,Z2611⟩,Z3809⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5216,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1839 u52 52),Z6638,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2953 121),(R Z7528 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4048 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5495 u117 117),Z1114,Z1114⟩,⟨Z2200,Z6852,Z2200,Z2200⟩,⟨Z3384,Z7778,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z341 7),(R Z4808 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,(R Z5697 u100 100),Z1381,Z1381⟩,⟨Z2407,(R Z6997 u28 28),Z2407,Z2407⟩,Z3642⟩,⟨⟨(R u109 Z629 109),(R Z4979 u100 100),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1669 1),(R Z5990 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7222,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3861⟩,⟨⟨(R u65 Z853 65),(R Z5252 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1946 38),Z6734,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u57 Z3029 57),(R Z7589 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4096⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4615 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5610,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,Z6875,Z2249,Z2249⟩,Z3437⟩,⟨⟨(R u1 Z398 1),(R (R Z4844 u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5772,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7085 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3691⟩,⟨⟨(R u80 Z689 80),(R Z5001 u100 100),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1726,Z6202,Z1726,Z1726⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7278,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3883⟩,⟨⟨(R Z915 u90 90),(R Z5284 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2012 71),Z6753,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7636,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4351,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5439 u117 117),Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z6805,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7714,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4720 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1210,Z5642,Z1210,Z1210⟩,⟨(R (R Z2291 u76 76) u107 107),Z6904,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3527⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4888 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1586,(R (R Z5812 u107 107) u117 117),Z1586,Z1586⟩,⟨Z2579,(R Z7129 u28 28),Z2579,Z2579⟩,Z3778⟩,⟨⟨(R u71 Z746 71),Z5045,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6538 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7508,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4486 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1092,Z5471,Z1092,Z1092⟩,⟨Z2173,Z6834,Z2173,Z2173⟩,⟨Z3341,(R Z7753 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4775 u76 76) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R (R Z5675 u100 100) u107 107),Z1358,Z1358⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6972 u28 28),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3591⟩,⟨⟨Z548,Z4931,Z548,Z548⟩,⟨(R u80 Z1635 80),(R Z5859 u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2632,Z7164,Z2632,Z2632⟩,Z3824⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5221,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R Z1897 u45 45),Z6713,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2961 121),Z7542,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4571,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,Z5502,Z1121,Z1121⟩,⟨Z2208,Z6857,Z2208,Z2208⟩,⟨Z3390,Z7808,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z363 71),(R Z4828 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,(R (R Z5703 u100 100) u117 117),Z1387,Z1387⟩,⟨(R u109 Z2431 109),Z7039,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3649⟩,⟨⟨Z657,Z4985,Z657,Z657⟩,⟨(R u65 Z1694 65),Z6010,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7234,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3866⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z5257 u100 100),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u7 Z1981 7),(R Z6738 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R Z7593 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4115⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4655,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1149 7),Z5615,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2253,Z6884,Z2253,Z2253⟩,Z3445⟩,⟨⟨(R u65 Z422 65),(R (R Z4859 u76 76) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5777,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u80 Z2487 80),Z7091,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3710⟩,⟨⟨(R u80 Z693 80),Z5016,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6362 u28 28),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2825,Z7314,Z2825,Z2825⟩,(R Z3939 u107 107)⟩,⟨⟨(R u20 Z924 20),Z5296,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2019 71),Z6757,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z3117 116),(R Z7651 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4366,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u117 117),(R (R Z5445 u100 100) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2143,Z6811,Z2143,Z2143⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7734 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4739 u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1223 120),(R Z5648 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u109 Z2323 109),Z6909,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3550⟩,⟨⟨(R Z491 u90 90),(R Z4893 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1598,(R Z5839 u117 117),Z1598,Z1598⟩,⟨(R Z2585 u58 58),(R Z7134 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3784⟩,⟨⟨(R u80 Z787 80),(R Z5052 u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1822,(R Z6554 u28 28),Z1822,Z1822⟩,⟨(R (R u120 Z2928 120) u128 128),Z7517,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4495 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R Z5476 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2183,(R Z6841 u28 28),Z2183,Z2183⟩,⟨Z3355,(R Z7760 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z331 71),(R Z4782 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5687 u100 100),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6983,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3596⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4954 u100 100),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1643,Z5868,Z1643,Z1643⟩,⟨(R u116 Z2642 116),Z7204,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3835⟩,⟨⟨(R u1 Z823 1),Z5240,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1928 38),(R Z6721 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7557,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4588,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1126,(R (R Z5589 u100 100) u107 107),Z1126,Z1126⟩,⟨Z2213,Z6862,Z2213,Z2213⟩,⟨Z3422,Z7823,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z367 71),(R Z4833 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1391,(R Z5755 u107 107),Z1391,Z1391⟩,⟨(R u109 Z2443 109),(R Z7043 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3656⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4990,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1701 65),Z6046,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2743 u61 61),(R Z7250 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3875⟩,⟨⟨(R u20 Z877 20),Z5272,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1990 7),Z6743,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z7605,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4667,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5620 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2257,Z6889,Z2257,Z2257⟩,Z3458⟩,⟨⟨(R u65 Z430 65),(R (R Z4864 u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),(R Z5785 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u80 Z2495 80),Z7099,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3718⟩,⟨⟨(R u7 Z716 7),(R Z5022 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u102 102),(R Z6410 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2850 u56 56),Z7332,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z964 u84 84),Z5301,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2030,Z6767,Z2030,Z2030⟩,⟨(R u126 Z3204 126),(R Z7690 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4332,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z971 20),(R Z5309 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u120 Z2064 120),Z6795,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3209 126),Z7698,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4688,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5633,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2262,Z6894,Z2262,Z2262⟩,Z3508⟩,⟨⟨(R u26 Z452 26),(R (R Z4871 u76 76) u107 107),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u29 Z1556 29),(R Z5802 u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u57 Z2512 57),(R Z7108 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3757⟩,⟨⟨(R u7 Z725 7),(R Z5028 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,Z6434,Z1787,Z1787⟩,⟨Z2869,(R Z7355 u28 28),Z2869,Z2869⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4463,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R Z5452 u100 100),Z1077,Z1077⟩,⟨(R Z2159 u58 58),(R Z6819 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3321,(R Z7743 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4747 u76 76) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R Z5666 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u109 Z2339 109),Z6947,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3569⟩,⟨⟨Z515,(R (R Z4900 u76 76) u117 117),Z515,Z515⟩,⟨Z1604,Z5846,Z1604,Z1604⟩,⟨(R u116 Z2598 116),Z7147,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3803⟩,⟨⟨(R u80 Z800 80),Z5212,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1831,Z6614,Z1831,Z1831⟩,⟨(R u121 Z2949 121),(R Z7525 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4510 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,Z5489,Z1108,Z1108⟩,⟨Z2194,Z6848,Z2194,Z2194⟩,⟨Z3378,Z7771,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4804 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R Z5693 u100 100),Z1375,Z1375⟩,⟨(R u126 Z2390 126),(R Z6994 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3618⟩,⟨⟨(R u29 Z605 29),Z4961,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1659,Z5974,Z1659,Z1659⟩,⟨(R u116 Z2648 116),(R Z7217 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3858⟩,⟨⟨(R u65 Z847 65),(R Z5248 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1942 38),Z6726,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u57 Z3020 57),Z7581,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4603 u107 107),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1135 7),(R Z5596 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,Z6868,Z2246,Z2246⟩,Z3430⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5768,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2477 u16 16) u64 64),Z7082,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3675⟩,⟨⟨Z684,(R Z4997 u100 100),Z684,Z684⟩,⟨(R u38 Z1717 38),Z6182,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u62 Z2781 62),Z7261,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3880⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5279 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z6750,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7623,Z3071,Z3071⟩,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4344,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5434 u107 107),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u57 Z2086 57),Z6800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7705,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z268,Z4707,Z268,Z268⟩,⟨(R u20 Z1193 20),Z5638,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2280,Z6898,Z2280,Z2280⟩,Z3519⟩,⟨⟨(R u26 Z460 26),(R Z4883 u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u29 Z1565 29),(R (R Z5807 u107 107) u117 117),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u121 Z2542 121),Z7121,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5040,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6502,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u120 Z2908 120),Z7497,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4476 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1083,Z5467,Z1083,Z1083⟩,⟨Z2164,(R Z6829 u28 28),Z2164,Z2164⟩,⟨Z3333,(R Z7749 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z324 71),(R Z4771 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5671 u100 100),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6953,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3575⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4927,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5855,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7155,Z2613,Z2613⟩,Z3818⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5217,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R Z1842 u52 52),Z6642,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2955 121),(R Z7530 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,Z5497,Z1116,Z1116⟩,⟨Z2202,Z6853,Z2202,Z2202⟩,⟨Z3385,Z7798,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4809 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R (R Z5698 u100 100) u117 117),Z1384,Z1384⟩,⟨Z2408,(R Z7000 u28 28),Z2408,Z2408⟩,Z3644⟩,⟨⟨(R u109 Z632 109),Z4981,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1672 1),Z5998,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2694 116),Z7223,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3862⟩,⟨⟨(R u65 Z854 65),(R Z5253 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1948 38),Z6735,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z3030 57),(R Z7590 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4099⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4620 u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1145 7),Z5611,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2250,Z6877,Z2250,Z2250⟩,Z3439⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4845 u76 76) u100 100) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5773,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2482,Z7087,Z2482,Z2482⟩,Z3696⟩,⟨⟨(R u80 Z690 80),(R Z5012 u107 107),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u38 Z1729 38),Z6206,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7283,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3885⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5292,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z6754 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7639,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4356 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1032 29),Z5441,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6807,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3254,Z7723,Z3254,Z3254⟩⟩,⟨⟨(R Z296 u102 102),Z4730,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u120 Z1212 120),(R Z5643 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6905,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3530⟩,⟨⟨(R Z488 u76 76),(R Z4889 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1588,(R (R Z5813 u107 107) u117 117),Z1588,Z1588⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7130 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3780⟩,⟨⟨(R u71 Z748 71),Z5046,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u107 107),(R Z6542 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7512 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4490 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z5472,Z1095,Z1095⟩,⟨Z2175,Z6835,Z2175,Z2175⟩,⟨Z3351,(R Z7754 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z328 71),(R Z4778 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1361,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1361,Z1361⟩,⟨(R u62 Z2364 62),Z6976,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3593⟩,⟨⟨Z550,(R Z4933 u117 117),Z550,Z550⟩,⟨Z1637,Z5862,Z1637,Z1637⟩,⟨(R Z2634 u52 52),Z7167,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3825⟩,⟨⟨Z811,(R Z5235 u100 100),Z811,Z811⟩,⟨(R (R Z1920 u102 102) u117 117),Z6717,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2962 121),Z7547,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4576 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,(R Z5504 u117 117),Z1123,Z1123⟩,⟨Z2209,Z6858,Z2209,Z2209⟩,⟨Z3412,Z7809,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4829 u76 76) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1388,(R (R Z5704 u100 100) u117 117),Z1388,Z1388⟩,⟨Z2435,Z7040,Z2435,Z2435⟩,Z3651⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4986,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1695 65),Z6014,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R Z7238 u28 28),Z2735,Z2735⟩,Z3868⟩,⟨⟨(R u26 Z869 26),(R Z5268 u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u7 Z1984 7),Z6739,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),(R Z7594 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4116⟩⟩,⟨⟨⟨Z194,(R Z4658 u117 117),Z194,Z194⟩,⟨(R u71 Z1158 71),Z5616,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,Z6885,Z2254,Z2254⟩,Z3451⟩,⟨⟨(R u65 Z424 65),(R Z4861 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5778,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u80 Z2489 80),Z7096,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3713⟩,⟨⟨Z695,(R Z5017 u117 117),Z695,Z695⟩,⟨(R (R Z1760 u100 100) u102 102),Z6370,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2836,Z7316,Z2836,Z2836⟩,Z3955⟩,⟨⟨(R u20 Z926 20),Z5297,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2021 71),Z6759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3120 u128 128),Z7663,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4422 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5447 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2145,Z6813,Z2145,Z2145⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7737 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4741 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1224 120),(R Z5649 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u109 Z2325 109),Z6911,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3563⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4894 u76 76) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1600 u93 93),Z5841,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z7136 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3786⟩,⟨⟨(R u80 Z788 80),(R Z5053 u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1823,(R Z6558 u28 28),Z1823,Z1823⟩,⟨(R u57 Z2939 57),Z7518,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4500 u100 100) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R (R Z5477 u107 107) u117 117),Z1103,Z1103⟩,⟨Z2185,(R Z6843 u28 28),Z2185,Z2185⟩,⟨Z3359,(R Z7763 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z332 71),(R Z4783 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,(R Z5688 u100 100),Z1368,Z1368⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6985,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3613⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4956,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u80 Z1644 80),(R Z5871 u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2643 116),(R Z7205 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3837⟩,⟨⟨(R u1 Z827 1),Z5241,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u38 Z1931 38),Z6722,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7560,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1127,(R Z5591 u100 100),Z1127,Z1127⟩,⟨Z2242,Z6863,Z2242,Z2242⟩,⟨Z3424,Z7824,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4834 u76 76) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1392,(R Z5756 u107 107),Z1392,Z1392⟩,⟨(R Z2452 u107 107),Z7044,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3658⟩,⟨⟨(R u80 Z679 80),(R Z4992 u100 100),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1703 65),(R Z6062 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2744 u61 61),(R Z7252 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3876⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z5273 u117 117),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u7 Z1992 7),Z6744,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),Z7607,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4670,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5621 u107 107) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,Z6890,Z2258,Z2258⟩,Z3500⟩,⟨⟨(R u65 Z431 65),(R Z4866 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1546 126),Z5788,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u80 Z2498 80),Z7100,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3722⟩,⟨⟨(R u7 Z719 7),(R Z5023 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1764 u100 100) u102 102),Z6418,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u120 Z2856 120),(R Z7333 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z3983 u76 76)⟩,⟨⟨(R Z966 u84 84),Z5302,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2035,(R Z6769 u28 28),Z2035,Z2035⟩,⟨(R u126 Z3205 126),(R Z7692 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4334 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z973 20),Z5312,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u120 Z2076 120),(R Z6796 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7700,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z247,(R Z4695 u117 117),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5634 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2264,Z6895,Z2264,Z2264⟩,Z3509⟩,⟨⟨Z453,(R (R (R Z4872 u76 76) u107 107) u117 117),Z453,Z453⟩,⟨(R u29 Z1557 29),(R (R Z5803 u107 107) u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u57 Z2518 57),Z7114,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3759⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5036,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1788,Z6446,Z1788,Z1788⟩,⟨(R Z2877 u117 117),(R Z7357 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5453 u100 100),Z1079,Z1079⟩,⟨(R Z2160 u58 58),Z6821,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3323,(R Z7744 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z320 71),(R Z4749 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5667 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6948,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3570⟩,⟨⟨Z519,(R Z4903 u76 76),Z519,Z519⟩,⟨(R Z1605 u93 93),(R Z5848 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2599 116),Z7148,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3805⟩,⟨⟨(R u80 Z804 80),(R Z5213 u107 107),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1833,Z6626,Z1833,Z1833⟩,⟨(R u121 Z2951 121),(R Z7526 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4554 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,Z5492,Z1112,Z1112⟩,⟨Z2196,Z6849,Z2196,Z2196⟩,⟨Z3380,Z7772,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z338 7),(R Z4806 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R (R Z5694 u100 100) u117 117),Z1376,Z1376⟩,⟨(R u126 Z2393 126),(R Z6995 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3619⟩,⟨⟨(R Z621 u45 45),(R Z4962 u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1663 1),Z5978,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2649 116),Z7219,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3859⟩,⟨⟨(R u65 Z849 65),(R (R Z5249 u100 100) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1943 38),Z6727,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u57 Z3021 57),Z7584,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4608 u107 107) u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1139 7),(R Z5597 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,Z6869,Z2247,Z2247⟩,Z3433⟩,⟨⟨(R u1 Z392 1),(R (R Z4842 u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5769,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7083,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3677⟩,⟨⟨Z686,(R (R Z4998 u100 100) u117 117),Z686,Z686⟩,⟨(R u38 Z1723 38),Z6190,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7266,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3881⟩,⟨⟨(R Z913 u84 84),(R Z5280 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2007 71),Z6751,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7627,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4346,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5437,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6801,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7708,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z287,(R Z4715 u117 117),Z287,Z287⟩,⟨(R u20 Z1194 20),(R Z5639 u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6900,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3524⟩,⟨⟨Z462,(R Z4884 u76 76),Z462,Z462⟩,⟨(R u29 Z1566 29),(R Z5809 u107 107),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2556 u117 117),Z7124,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3775⟩,⟨⟨(R u71 Z742 71),Z5041,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u100 100),Z6518,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7502 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4478 u100 100) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,Z5468,Z1088,Z1088⟩,⟨Z2166,Z6831,Z2166,Z2166⟩,⟨Z3337,(R Z7750 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4772 u76 76) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5673 u100 100) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2348,Z6955,Z2348,Z2348⟩,Z3579⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4928 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5856,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2629,Z7158,Z2629,Z2629⟩,Z3821⟩,⟨⟨(R u80 Z808 80),(R Z5218 u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1843 u52 52),Z6650,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2956 121),Z7535,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4567,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,Z5498,Z1118,Z1118⟩,⟨Z2204,Z6855,Z2204,Z2204⟩,⟨Z3386,Z7799,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z361 71),(R Z4812 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,(R Z5700 u100 100),Z1385,Z1385⟩,⟨(R Z2427 u45 45),Z7018,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3645⟩,⟨⟨(R Z646 u93 93),(R Z4982 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1689 65),Z6002,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7227,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3863⟩,⟨⟨(R u65 Z856 65),(R (R Z5254 u100 100) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1949 38),Z6736,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z3031 57),(R Z7591 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4103⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4650,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1146 7),Z5612,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2251,Z6878,Z2251,Z2251⟩,Z3441⟩,⟨⟨(R u65 Z418 65),(R (R Z4847 u76 76) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1461 29),Z5774,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u80 Z2484 80),Z7088,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3707⟩,⟨⟨(R u80 Z691 80),Z5014,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1746,Z6214,Z1746,Z1746⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7287,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3886⟩,⟨⟨Z917,Z5293,Z917,Z917⟩,⟨(R u71 Z2016 71),Z6755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z3105 116),(R Z7643 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4362,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,Z5442,Z1046,Z1046⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6808 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3256,Z7727,Z3256,Z3256⟩⟩,⟨⟨(R Z297 u102 102),(R Z4734 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u120 Z1217 120),Z5645,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6906,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3531⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4890 u76 76) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1589,(R Z5816 u107 107),Z1589,Z1589⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7132 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3782⟩,⟨⟨(R u71 Z749 71),Z5049,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R Z6546 u28 28),Z1819,Z1819⟩,⟨(R u120 Z2920 120),Z7513,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4492 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),(R Z5474 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2177,(R Z6839 u28 28),Z2177,Z2177⟩,⟨Z3352,(R Z7755 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z329 71),(R Z4779 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1363 u25 25) u28 28),(R (R Z5678 u100 100) u107 107),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6978,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3594⟩,⟨⟨Z555,Z4935,Z555,Z555⟩,⟨(R u80 Z1638 80),(R Z5864 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2635 u52 52),Z7202,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3830⟩,⟨⟨(R u1 Z814 1),Z5237,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1925 38),Z6719,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2963 121),Z7548,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4583,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,Z5508,Z1124,Z1124⟩,⟨Z2210,Z6859,Z2210,Z2210⟩,⟨Z3413,Z7812,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4831 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1389,(R Z5707 u100 100),Z1389,Z1389⟩,⟨Z2437,Z7041,Z2437,Z2437⟩,Z3653⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4987 u117 117),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1698 65),Z6018,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2740 u61 61),Z7244,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3873⟩,⟨⟨(R u26 Z873 26),Z5270,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1986 7),Z6740,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3045 121),(R Z7596 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4119⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5618 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2255,Z6887,Z2255,Z2255⟩,Z3454⟩,⟨⟨(R u65 Z427 65),(R Z4862 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5781,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2491,(R Z7097 u28 28),Z2491,Z2491⟩,Z3715⟩,⟨⟨Z703,Z5019,Z703,Z703⟩,⟨(R (R Z1761 u100 100) u102 102),Z6382,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2837,Z7320,Z2837,Z2837⟩,(R Z3974 u76 76)⟩,⟨⟨Z943,Z5298,Z943,Z943⟩,⟨(R u71 Z2022 71),Z6760,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3191 62),(R Z7688 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4431,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5448 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2149,Z6814,Z2149,Z2149⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7740 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4742 u76 76) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1228 120),Z5652,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u109 Z2332 109),Z6912,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3564⟩,⟨⟨Z500,(R Z4896 u76 76),Z500,Z500⟩,⟨(R Z1601 u93 93),Z5842,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 Z2589 116),Z7141,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3787⟩,⟨⟨(R u80 Z794 80),Z5056,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1825,(R Z6566 u28 28),Z1825,Z1825⟩,⟨(R u57 Z2940 57),(R Z7522 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4506 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1104,(R Z5479 u107 107),Z1104,Z1104⟩,⟨Z2186,(R Z6844 u28 28),Z2186,Z2186⟩,⟨Z3372,(R Z7765 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z333 71),(R Z4800 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,(R (R Z5689 u100 100) u117 117),Z1369,Z1369⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6988,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3614⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4957 u107 107),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u80 Z1646 80),Z5954,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2645 116),Z7210,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3840⟩,⟨⟨(R u65 Z840 65),Z5242,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1936 38),Z6723,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7563,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4083⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4596 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1128,(R Z5592 u100 100),Z1128,Z1128⟩,⟨Z2243,Z6864,Z2243,Z2243⟩,⟨Z3425,Z7827,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4836 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1393,(R (R Z5757 u107 107) u117 117),Z1393,Z1393⟩,⟨Z2454,Z7046,Z2454,Z2454⟩,Z3663⟩,⟨⟨(R u80 Z680 80),(R (R Z4993 u100 100) u107 107),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1704 65),Z6070,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2772,(R Z7253 u28 28),Z2772,Z2772⟩,Z3877⟩,⟨⟨(R u26 Z882 26),Z5275,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1993 7),Z6745,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),Z7608,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4671,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5623 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2259,(R Z6891 u28 28),Z2259,Z2259⟩,Z3501⟩,⟨⟨Z436,(R Z4867 u76 76),Z436,Z436⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5798 u107 107) u117 117),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2501 u128 128),Z7102,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3725⟩,⟨⟨(R u7 Z720 7),(R Z5024 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z6422,Z1765,Z1765⟩,⟨(R u120 Z2859 120),Z7336,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z3984 u76 76)⟩,⟨⟨(R Z967 u84 84),Z5305,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2041 38),Z6772,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u126 Z3206 126),(R Z7693 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4336 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),(R Z5431 u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6798,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3211,Z7701,Z3211,Z3211⟩⟩,⟨⟨Z261,Z4702,Z261,Z261⟩,⟨Z1182,Z5636,Z1182,Z1182⟩,⟨Z2266,Z6896,Z2266,Z2266⟩,Z3510⟩,⟨⟨(R u26 Z456 26),(R (R Z4874 u76 76) u107 107),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1560,(R Z5805 u107 107),Z1560,Z1560⟩,⟨(R u121 Z2535 121),(R Z7118 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5037,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1790,(R Z6454 u28 28),Z1790,Z1790⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7491 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z4004 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4467,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1080,(R Z5464 u107 107),Z1080,Z1080⟩,⟨(R Z2161 u58 58),Z6822,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3326,(R Z7745 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z321 71),(R Z4750 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5668 u100 100) u117 117),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6949 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3572⟩,⟨⟨(R Z540 u76 76),Z4922,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1606,(R Z5849 u117 117),Z1606,Z1606⟩,⟨(R u116 Z2602 116),Z7153,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3806⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z5215,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1836,Z6634,Z1836,Z1836⟩,⟨(R u121 Z2952 121),(R Z7527 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4556 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,Z5494,Z1113,Z1113⟩,⟨Z2198,Z6851,Z2198,Z2198⟩,⟨Z3382,Z7777,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z340 7),(R Z4807 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,(R Z5696 u100 100),Z1379,Z1379⟩,⟨Z2401,(R Z6996 u28 28),Z2401,Z2401⟩,Z3620⟩,⟨⟨Z626,Z4964,Z626,Z626⟩,⟨(R u1 Z1668 1),Z5986,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2665,Z7220,Z2665,Z2665⟩,Z3860⟩,⟨⟨(R u65 Z851 65),(R Z5251 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1945 38),Z6731,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z3022 57),(R Z7588 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4095⟩⟩,⟨⟨⟨Z163,(R Z4614 u107 107),Z163,Z163⟩,⟨(R u7 Z1141 7),(R Z5608 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z6874,Z2248,Z2248⟩,Z3434⟩,⟨⟨(R u1 Z396 1),(R (R Z4843 u76 76) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5770 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2479 u16 16) u64 64),Z7084,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3689⟩,⟨⟨Z687,(R Z5000 u100 100),Z687,Z687⟩,⟨(R u38 Z1724 38),(R Z6194 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 Z2790 62),Z7267,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3882⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5283 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z6752,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7633 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4350,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5438,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u121 Z2117 121),Z6802,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7713,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z294,(R Z4716 u117 117),Z294,Z294⟩,⟨(R Z1206 u56 56),Z5641,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6903,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3525⟩,⟨⟨Z484,(R Z4887 u76 76),Z484,Z484⟩,⟨Z1584,(R Z5810 u107 107),Z1584,Z1584⟩,⟨Z2560,(R Z7128 u28 28),Z2560,Z2560⟩,Z3776⟩,⟨⟨(R u71 Z745 71),(R Z5043 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6534 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7507,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4480 u100 100) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1089,(R Z5469 u117 117),Z1089,Z1089⟩,⟨Z2171,Z6832,Z2171,Z2171⟩,⟨Z3339,(R Z7751 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z326 71),(R Z4774 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R (R Z5674 u100 100) u107 107),Z1341,Z1341⟩,⟨(R u62 Z2360 62),(R Z6961 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3589⟩,⟨⟨(R Z545 u107 107),Z4930,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1633,(R Z5858 u117 117),Z1633,Z1633⟩,⟨Z2630,Z7163,Z2630,Z2630⟩,Z3823⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z5220,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1871,Z6674,Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z7539,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4062⟩⟩,⟨⟨⟨Z88,Z4570,Z88,Z88⟩,⟨Z1119,Z5501,Z1119,Z1119⟩,⟨Z2207,Z6856,Z2207,Z2207⟩,⟨Z3388,Z7800,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4826 u76 76) u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1386,(R Z5701 u100 100),Z1386,Z1386⟩,⟨(R u109 Z2430 109),Z7037,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3647⟩,⟨⟨Z652,Z4984,Z652,Z652⟩,⟨(R u65 Z1692 65),Z6006,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7228 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3864⟩,⟨⟨Z864,(R Z5256 u100 100),Z864,Z864⟩,⟨Z1977,Z6737,Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z7592 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4654,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R Z5613 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2252,Z6880,Z2252,Z2252⟩,Z3443⟩,⟨⟨(R u65 Z421 65),(R (R Z4848 u76 76) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5775 u117 117),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2485,Z7090,Z2485,Z2485⟩,Z3708⟩,⟨⟨(R u80 Z692 80),Z5015,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1758,(R Z6254 u28 28),Z1758,Z1758⟩,⟨(R u126 Z2816 126),Z7308,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u20 Z921 20),(R Z5294 u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2018 71),Z6756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z3106 116),(R Z7646 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4364,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1050,(R Z5444 u100 100),Z1050,Z1050⟩,⟨Z2136,Z6810,Z2136,Z2136⟩,⟨Z3257,(R Z7733 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R Z298 u102 102),(R Z4736 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1222,Z5646,Z1222,Z1222⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6907 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3534⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4892 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1597,Z5838,Z1597,Z1597⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7133 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3783⟩,⟨⟨(R u71 Z751 71),Z5050,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R Z6550 u28 28),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7515,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4494 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),(R Z5475 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2180,(R Z6840 u28 28),Z2180,Z2180⟩,⟨Z3353,(R Z7759 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4780 u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1364 u25 25) u28 28),(R (R Z5679 u100 100) u107 107),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u62 Z2367 62),(R Z6982 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3595⟩,⟨⟨Z561,Z4953,Z561,Z561⟩,⟨(R u80 Z1640 80),(R Z5865 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2637 u52 52),Z7203,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3833⟩,⟨⟨(R u1 Z817 1),(R Z5238 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1927 38),Z6720,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7553,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4587,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,(R Z5588 u100 100),Z1125,Z1125⟩,⟨Z2212,Z6860,Z2212,Z2212⟩,⟨Z3417,Z7814,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z366 71),(R Z4832 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1390,(R Z5754 u107 107),Z1390,Z1390⟩,⟨(R u109 Z2441 109),Z7042,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3654⟩,⟨⟨(R Z677 u30 30),Z4989,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1700 65),Z6030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2741 u61 61),(R Z7249 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3874⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5271,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u7 Z1987 7),Z6741,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z7601,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4120⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4666,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5619 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2256,Z6888,Z2256,Z2256⟩,Z3456⟩,⟨⟨(R u65 Z428 65),(R Z4863 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),(R Z5784 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u80 Z2493 80),Z7098,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3716⟩,⟨⟨Z705,Z5020,Z705,Z705⟩,⟨(R Z1762 u100 100),Z6386,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2848 u56 56),(R Z7322 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z3975 u76 76)⟩,⟨⟨Z956,(R Z5299 u117 117),Z956,Z956⟩,⟨(R u71 Z2023 71),Z6761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z7689 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4443,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5449 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2151,Z6815,Z2151,Z2151⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7741 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4745 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R (R Z5663 u100 100) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u109 Z2334 109),Z6920,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3566⟩,⟨⟨Z503,(R Z4897 u76 76),Z503,Z503⟩,⟨(R Z1602 u93 93),(R Z5843 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 Z2590 116),Z7145,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3789⟩,⟨⟨(R u80 Z798 80),Z5209,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1827,Z6602,Z1827,Z1827⟩,⟨(R u57 Z2945 57),(R Z7523 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4507 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5480 u107 107),Z1105,Z1105⟩,⟨Z2187,(R Z6845 u28 28),Z2187,Z2187⟩,⟨Z3373,(R Z7767 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z334,(R (R Z4801 u76 76) u100 100),Z334,Z334⟩,⟨Z1372,(R Z5691 u100 100),Z1372,Z1372⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6992 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3615⟩,⟨⟨Z599,Z4959,Z599,Z599⟩,⟨(R u80 Z1649 80),Z5958,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2646 116),Z7211,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3841⟩,⟨⟨(R u65 Z843 65),(R Z5243 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1937 38),Z6724,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4599 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5593 u100 100),Z1129,Z1129⟩,⟨Z2244,Z6865,Z2244,Z2244⟩,⟨Z3427,Z7843,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z370 71),(R Z4837 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1427,(R Z5759 u107 107),Z1427,Z1427⟩,⟨Z2459,Z7049,Z2459,Z2459⟩,Z3670⟩,⟨⟨(R u80 Z681 80),(R Z4995 u100 100),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R u62 Z2777 62),(R Z7254 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3878⟩,⟨⟨Z897,Z5276,Z897,Z897⟩,⟨(R u7 Z1995 7),Z6747,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z7613,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4214⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4675,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5624 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2260,Z6892,Z2260,Z2260⟩,Z3503⟩,⟨⟨Z440,(R (R Z4869 u76 76) u107 107),Z440,Z440⟩,⟨Z1553,(R Z5800 u107 107),Z1553,Z1553⟩,⟨Z2507,Z7103,Z2507,Z2507⟩,Z3729⟩,⟨⟨(R u7 Z722 7),(R (R Z5025 u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,Z6426,Z1773,Z1773⟩,⟨(R u120 Z2860 120),Z7337,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z3990 u76 76)⟩,⟨⟨(R Z968 u84 84),Z5306,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2048,Z6775,Z2048,Z2048⟩,⟨(R u126 Z3207 126),(R Z7696 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4322 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29348 ok29348)
