import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s15590 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117002666804592712) (lf 90117) (lf 90117)) (lf 869299194305118368) (lf 1693419988264583256) (lf 7822320292945868685340)) (node (node (lf 14161240211) (lf 882780299124572168) (lf 14161240211) (lf 14161240211)) (lf 182524299526212) (lf 3260721) (lf 126456320278586)) (node (node (lf 2080595991) (lf 8781505956480817807402) (lf 2080595991) (lf 2080595991)) (lf 9224362949183415074970) (lf 3424633) (lf 9150539918246993887276)) (node (lf 1958059) (lf 1621353597059760200) (lf 1116994970222805003) (lf 8043681236124437119030))) (node (node (node (lf 1409359877) (lf 9150611997831264501844) (lf 1409359877) (lf 1409359877)) (lf 125907571876035) (lf 1126034063100707004) (lf 9150566931048665137180)) (node (node (lf 14563860629) (lf 7231790286609372577804) (lf 14563860629) (lf 14563860629)) (lf 6107619411) (lf 3522875) (lf 136352864600136)) (node (node (lf 2886000675) (lf 972886377069412422) (lf 2886000675) (lf 2886000675)) (lf 6510288929) (lf 3441023) (lf 100061329932340)) (node (lf 12550824083) (lf 15973843120) (lf 7114244107) (lf 1116992771199942710))) (node (node (node (lf 9740205138888510980100) (lf 1008926170412744794) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15436677319) (lf 3195149) (lf 119858310889516)) (node (node (lf 102814874558611) (lf 6272640659568023879692) (lf 102814874558611) (lf 102814874558611)) (lf 48934106587159) (lf 3473749) (lf 125359358771296)) (node (lf 94569074278532) (lf 15369789635) (lf 12885426187) (lf 1026930672914726964)) (node (lf 1531963) (lf 2056439) (lf 100066027552796) (lf 9150485886046581620800))) (node (node (node (lf 647199) (lf 1130496975696117792) (lf 647199) (lf 647199)) (lf 57729259970569) (lf 3178785) (lf 16643981364)) (node (node (lf 121506840682651) (lf 855785094202769428) (lf 121506840682651) (lf 121506840682651)) (lf 136904298930389) (lf 3539303) (lf 819749695953223724)) (node (lf 24741897609229) (lf 57731273252903) (lf 102258474123275) (lf 1026943867054456884)) (node (lf 1564735) (lf 991351) (lf 774704904928591900) (lf 8265096218100487585864)))) (node (node (node (node (lf 286731) (lf 116555346788436) (lf 286731) (lf 286731)) (lf 13624713411) (lf 136905573990584) (lf 8412616103305648078876)) (node (node (lf 46731190509573) (lf 7969885227341442498568) (lf 46731190509573) (lf 46731190509573)) (lf 5436465227) (lf 3473717) (lf 12885606464)) (node (node (lf 1318945) (lf 104465953325118) (lf 1318945) (lf 1318945)) (lf 14832853149) (lf 3187075) (lf 1116987273641639980)) (node (lf 1450033) (lf 1630361895557480490) (lf 1008911876090232843) (lf 8412670160794827784246))) (node (node (node (lf 9463472261) (lf 1035947767908483158) (lf 9463472261) (lf 9463472261)) (lf 125907571875973) (lf 3195139) (lf 8486529180390187106332)) (node (node (lf 14564139159) (lf 666609717644263436) (lf 14564139159) (lf 14564139159)) (lf 14698569875) (lf 3522881) (lf 125358553464916)) (node (lf 12013838499) (lf 15101296856) (lf 837755296490422283) (lf 100062672109620)) (node (lf 1387172460461588500) (lf 958547) (lf 119853881704459) (lf 7822320309438543102010))) (node (node (node (lf 221195) (lf 8486529217773582450784) (lf 221195) (lf 221195)) (lf 40136939708425) (lf 3211535) (lf 11543593004)) (node (node (lf 102265051635858) (lf 7305676342096147333132) (lf 102265051635858) (lf 102265051635858)) (lf 1777753) (lf 3473755) (lf 15301689444)) (node (lf 1368103) (lf 1876069) (lf 704519) (lf 1008922871206674484)) (node (lf 1414162721943142426) (lf 2056419) (lf 10469687324) (lf 9150539929242110165056))) (node (node (node (lf 5435957261) (lf 909831586185822270) (lf 5435957261) (lf 5435957261)) (lf 57730333745161) (lf 3162407) (lf 116560447045686)) (node (node (lf 103914654638221) (lf 891813891624452122) (lf 103914654638221) (lf 103914654638221)) (lf 16711885013) (lf 3441003) (lf 9150404810258172526636)) (node (lf 97318390292645) (lf 135805726941351) (lf 5771788299) (lf 125351439925300)) (node (lf 4228341815) (lf 974951) (lf 1035913683047710748) (lf 1008916274136924232)))) (node (node (node (node (lf 1335429) (lf 8486484175180238897236) (lf 1335429) (lf 1335429)) (lf 14161633475) (lf 2056429) (lf 954848890023739420)) (node (node (lf 117108525670547) (lf 972852293282758664) (lf 117108525670547) (lf 117108525670547)) (lf 647239) (lf 3424567) (lf 126456722931776)) (node (node (lf 10625756950164884652048) (lf 108863999836230) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 6510305367) (lf 3416479) (lf 1008900881645305900)) (node (lf 1581233) (lf 15906676909) (lf 109958276907019) (lf 1008906378532274230))) (node (node (node (lf 13221666949) (lf 123152416637014) (lf 13221666949) (lf 13221666949)) (lf 1026930679425286276) (lf 3293443) (lf 9150620974244193681436)) (node (node (lf 14563942537) (lf 8781325796003048243212) (lf 14563942537) (lf 14563942537)) (lf 12544308436063486623764) (lf 3293511) (lf 15033172054)) (node (lf 1351717) (lf 123709823844512) (lf 1026906483658555403) (lf 1116994970222805044)) (node (lf 11437512780695877238806) (lf 811091) (lf 123152416636939) (lf 9150539925943575281722))) (node (node (node (lf 3020038157) (lf 1117018059967381604) (lf 3020038157) (lf 3020038157)) (lf 57730333745223) (lf 3277079) (lf 13422362676)) (node (node (lf 1286173) (lf 7305766414088694906892) (lf 1286173) (lf 1286173)) (lf 53332287348809) (lf 3490145) (lf 954857684640104492)) (node (lf 15503646887) (lf 13134604253569890156580) (lf 868363) (lf 119852807929908)) (node (lf 9224227824150619963546) (lf 9224480056518695862450) (lf 126454307012636) (lf 8486484164185122619456))) (node (node (node (lf 3288604689) (lf 855785093397463048) (lf 3288604689) (lf 3288604689)) (lf 118760746287240) (lf 3244331) (lf 125356540198966)) (node (node (lf 8117288054694580748428) (lf 882806692772347936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16711885001) (lf 3482023) (lf 900814489246040108)) (node (lf 8707709976289488486540) (lf 1071983720075411622) (lf 125351036878859) (lf 7379535399074901999670)) (node (lf 105565935583414) (lf 7986798647) (lf 7822239228152575868956) (lf 8412697192288196706376)))) (node (node (node (node (lf 1597603) (lf 1008922871877861460) (lf 1597603) (lf 1597603)) (lf 5704851525) (lf 2007229) (lf 85769021210652)) (node (node (lf 10256632915856606773254) (lf 6272559594774731063308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 5839167571) (lf 3391803) (lf 119860189937736)) (node (node (lf 15101075617) (lf 972881979022901310) (lf 15101075617) (lf 15101075617)) (lf 745559) (lf 3539325) (lf 9150611975841031946284)) (node (lf 3959857203) (lf 7449927759) (lf 116555346771979) (lf 9150566945342316298294))) (node (node (node (lf 319495) (lf 1117018059967332438) (lf 319495) (lf 319495)) (lf 98531217785703672605851654) (lf 3383707) (lf 105564659515436)) (node (node (lf 1269787) (lf 8781343810401557757964) (lf 1269787) (lf 1269787)) (lf 9003002018649834406036) (lf 3539277) (lf 123159932829786)) (node (lf 55528894275589) (lf 7181492323) (lf 425991) (lf 954873077803057204)) (node (lf 136902151184567) (lf 2023669) (lf 1117018059967332363) (lf 900825484362317888))) (node (node (node (lf 10470137988) (lf 1130496975293464602) (lf 10470137988) (lf 10470137988)) (lf 57729796874309) (lf 3440925) (lf 15033172020)) (node (node (lf 1279039888305635340) (lf 8781541968785162420236) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 66526963769429) (lf 3457381) (lf 1026915279751774252)) (node (lf 10994520700901422022666) (lf 9003074083391570215076) (lf 1035922479140667399) (lf 136347495612468)) (node (lf 12685107357) (lf 958517) (lf 7822194192156302082076) (lf 9150611986836148224064))) (node (node (node (lf 1812127763) (lf 101164197216264) (lf 1812127763) (lf 1812127763)) (lf 1663170) (lf 3506477) (lf 109963645616186)) (node (node (lf 2214846491) (lf 882806693040783396) (lf 2214846491) (lf 2214846491)) (lf 120410684874907) (lf 3506547) (lf 8265096202707324796972)) (node (lf 1564849) (lf 66527500755045) (lf 102260353220619) (lf 864791189785149494)) (node (lf 1441187619047604256) (lf 16577781943) (lf 9150422815860589019164) (lf 1008916274808094792))))) (node (node (node (node (node (lf 286725) (lf 981901273039814740) (lf 286725) (lf 286725)) (lf 869298094524989600) (lf 136905708437720) (lf 900805693153017884)) (node (node (lf 1220629) (lf 7969876220142187741192) (lf 1220629) (lf 1220629)) (lf 182524299526156) (lf 3375413) (lf 136351925076026)) (node (node (lf 253979) (lf 882809992917844030) (lf 253979) (lf 253979)) (lf 1126020317460381850) (lf 3449251) (lf 981879282807259180)) (node (lf 1564839) (lf 1630363545429098570) (lf 954868679756480523) (lf 8265042165009354391606))) (node (node (node (lf 4630585349) (lf 1117009263874359380) (lf 4630585349) (lf 4630585349)) (lf 125908377182403) (lf 909375) (lf 8412724189696705167388)) (node (node (lf 12416458903) (lf 7305577262904345001996) (lf 12416458903) (lf 12416458903)) (lf 14698586323) (lf 3375425) (lf 14227783764)) (node (node (lf 3422871587) (lf 108858631127110) (lf 3422871587) (lf 3422871587)) (lf 6510223393) (lf 3539327) (lf 981884780365135924)) (node (lf 1387172460461703204) (lf 1949872) (lf 136347495612427) (lf 7379562422871689527354))) (node (node (node (lf 1188989885118226438) (lf 9150593986731289870426) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 15436669122) (lf 3244301) (lf 123156845821996)) (node (node (lf 120407060603027) (lf 7010510422517748121612) (lf 120407060603027) (lf 120407060603027)) (lf 5973401623) (lf 3490133) (lf 126458870415456)) (node (lf 125355869642914) (lf 15369789603) (lf 13422362631) (lf 1117002666804314164)) (node (lf 1414164371814629418) (lf 2023651) (lf 105563585773596) (lf 954868679890862144))) (node (node (node (lf 9961593097067841011718) (lf 1130512369530224682) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 57730333810761) (lf 3211553) (lf 102266795671606)) (node (node (lf 121506572230805) (lf 882806692101259286) (lf 121506572230805) (lf 121506572230805)) (lf 15101272277) (lf 3211625) (lf 8264961094718503436332)) (node (lf 1351106279510458380) (lf 61029808136231) (lf 105557411659787) (lf 123152416636980)) (node (lf 35738356244535) (lf 8121147495) (lf 9150359765465805717532) (lf 8412670170690432434248)))) (node (node (node (node (lf 548899) (lf 1117009263874195540) (lf 548899) (lf 548899)) (lf 14161584323) (lf 2056411) (lf 9150485866255372320796)) (node (node (lf 46732801187861) (lf 891787499989942280) (lf 46732801187861) (lf 46732801187861)) (lf 663631) (lf 3522869) (lf 119859653066816)) (node (node (lf 35736342749213) (lf 891820490707484740) (lf 35736342749213) (lf 35736342749213)) (lf 15101305045) (lf 3219847) (lf 8265123224305089069100)) (node (lf 167129056116752) (lf 13355938164155175485482) (lf 1026926274868150283) (lf 954863183674900534))) (node (node (node (lf 11074084997) (lf 119853881704534) (lf 11074084997) (lf 11074084997)) (lf 125908377182341) (lf 3219847) (lf 1026906484061798428)) (node (node (lf 12416458901) (lf 8781316788803793485836) (lf 12416458901) (lf 12416458901)) (lf 1744981) (lf 3547567) (lf 126458065109076)) (node (lf 15235063971) (lf 123709823844512) (lf 864776894657298443) (lf 1116992771199516724)) (node (lf 34638307581975) (lf 974947) (lf 1117012562409111559) (lf 900822185827434554))) (node (node (node (lf 352267) (lf 1026943867457142880) (lf 352267) (lf 352267)) (lf 48933703852103) (lf 3244303) (lf 136350985551916)) (node (node (lf 119857237680274) (lf 7453250294686092181516) (lf 119857237680274) (lf 119857237680274)) (lf 53332287348821) (lf 3490139) (lf 136354743648356)) (node (lf 56628540137507) (lf 57731139018789) (lf 15033171979) (lf 1026937269984591924)) (node (lf 105015911276699) (lf 1859795) (lf 119857237147676) (lf 981890277923536960))) (node (node (node (lf 2214731785) (lf 5460866824533992112136) (lf 2214731785) (lf 2214731785)) (lf 119310502125765) (lf 3227943) (lf 12214517814)) (node (node (lf 121506840682637) (lf 101165405175834) (lf 121506840682637) (lf 121506840682637)) (lf 136904298930377) (lf 3457387) (lf 8412580083304722071596)) (node (lf 97318390292621) (lf 131407143297191) (lf 119852807651339) (lf 1117018059967332404)) (node (lf 106115691405495) (lf 974935) (lf 85769020932124) (lf 1026930672914841672)))) (node (node (node (node (lf 1597573) (lf 9150566961834990714964) (lf 1597573) (lf 1597573)) (lf 15235375299) (lf 2056413) (lf 9150539909450900865052)) (node (node (lf 14295474325) (lf 5534689831825006821388) (lf 14295474325) (lf 14295474325)) (lf 909391) (lf 3473719) (lf 136352327729216)) (node (node (lf 12953329821) (lf 111063023091786) (lf 12953329821) (lf 12953329821)) (lf 794715) (lf 3441021) (lf 9150593961442522431532)) (node (lf 12953460909) (lf 1957999) (lf 116554004594699) (lf 100062672371766))) (node (node (node (lf 13221798021) (lf 1117015860944044118) (lf 13221798021) (lf 13221798021)) (lf 1026937276495052932) (lf 3318163) (lf 1116978477548781596)) (node (node (lf 14564139169) (lf 6272586616372495335436) (lf 14564139169) (lf 14564139169)) (lf 12544308434414017740820) (lf 3440973) (lf 15301640278)) (node (lf 29140078338083) (lf 1859683) (lf 85769020735499) (lf 1026926274868150324)) (node (lf 9076653869361651925158) (lf 811059) (lf 1117015860944044039) (lf 1116994970223034426))) (node (node (node (lf 1946263557) (lf 1130496974353940492) (lf 1946263557) (lf 1946263557)) (lf 48933166964745) (lf 3195163) (lf 14227767348)) (node (node (lf 18143888236565) (lf 7453340366678639755276) (lf 18143888236565) (lf 18143888236565)) (lf 66526963769431) (lf 3514795) (lf 94563771777068)) (node (lf 1400875) (lf 1099008066820260036) (lf 16643981323) (lf 123151745466420)) (node (lf 9224218816401005428890) (lf 991349) (lf 10469851164) (lf 8412724209487914467392))) (node (node (node (lf 5436088337) (lf 882806691161735176) (lf 5436088337) (lf 5436088337)) (lf 1663051) (lf 3309867) (lf 126456051843126)) (node (node (lf 8117414157133615939732) (lf 855771895499833376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6107521051) (lf 3359091) (lf 8043681230626878980140)) (node (lf 8707709974640019669132) (lf 1108012517094375590) (lf 7113965579) (lf 837769592020877366)) (node (lf 35738356162593) (lf 7986667575) (lf 8412535038512355262492) (lf 9150566955237920948296)))) (node (node (node (node (lf 106663500726404) (lf 9150593983432754987092) (lf 106663500726404) (lf 106663500726404)) (lf 6778593349) (lf 1941725) (lf 1116978477548617756)) (node (node (lf 10256777031044682629126) (lf 6493920523659648335884) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 6107603027) (lf 3440955) (lf 123158724870216)) (node (node (lf 1335331) (lf 972885277557784644) (lf 1335331) (lf 1335331)) (lf 12913153246644708950046) (lf 3359103) (lf 1116987273641803820)) (node (lf 3959873587) (lf 1958119) (lf 1117009263874179083) (lf 8412724203990356328502))) (node (node (node (lf 581639) (lf 136347495776342) (lf 581639) (lf 581639)) (lf 13423403202) (lf 3178761) (lf 109962706092076)) (node (node (lf 50031738724379) (lf 7453205258689818394636) (lf 50031738724379) (lf 50031738724379)) (lf 9002984002601856041108) (lf 3375445) (lf 125358956118106)) (node (lf 10773132750418740527108) (lf 7181459523) (lf 425995) (lf 109956934729780)) (node (lf 16711622839) (lf 2007267) (lf 136347495776267) (lf 8043681241621995257920))) (node (node (node (lf 11543879812) (lf 1130512368456482842) (lf 11543879812) (lf 11543879812)) (lf 44535120437257) (lf 3473693) (lf 15301640244)) (node (node (lf 1279038238836817932) (lf 909804095912099852) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 66526426865737) (lf 3506533) (lf 94565113954348)) (node (lf 102266125508770) (lf 1099008066820014244) (lf 94565113888779) (lf 1008926169741606964)) (node (lf 12953559213) (lf 2040053) (lf 774704903586414620) (lf 1116998268758081600))) (node (node (node (lf 10403094675) (lf 7305766411889671651336) (lf 10403094675) (lf 10403094675)) (lf 1786059) (lf 3522861) (lf 12482953274)) (node (node (lf 2214846487) (lf 891802893152731172) (lf 2214846487) (lf 2214846487)) (lf 1126020867820241098) (lf 3252619) (lf 8412670155297269645356)) (node (lf 1958065) (lf 57731273498697) (lf 981886979388424203) (lf 8265006136212335362102)) (node (lf 175926222913568) (lf 2039929) (lf 7379562406379015110684) (lf 9150593976835685220424))))) (node (node (node (node (node (lf 548869) (lf 1008922871206690900) (lf 548869) (lf 548869)) (lf 5570601027) (lf 136905708437688) (lf 8043681221830785957916)) (node (node (lf 46731190509587) (lf 882780300735184904) (lf 46731190509587) (lf 46731190509587)) (lf 182523896823820) (lf 3391797) (lf 109964048269376)) (node (node (lf 253975) (lf 891817192172601406) (lf 253975) (lf 253975)) (lf 15101305051) (lf 3506553) (lf 1008900880974135340)) (node (lf 1958055) (lf 1630363545429098538) (lf 105558888153099) (lf 8043735279319965663286))) (node (node (node (lf 1409392645) (lf 1008926169741606998) (lf 1409392645) (lf 1409392645)) (lf 125908377215173) (lf 210014640652350) (lf 1008892085552283676)) (node (node (lf 14563942551) (lf 7453151215494289850380) (lf 14563942551) (lf 14563942551)) (lf 14295916739) (lf 3408193) (lf 119860995244116)) (node (node (lf 6644097059) (lf 972886378143219782) (lf 6644097059) (lf 6644097059)) (lf 53332287299617) (lf 10469212171) (lf 1008906378532012084)) (node (lf 1387172460461703188) (lf 1933488) (lf 1008926169741606923) (lf 864793388808405050))) (node (node (node (lf 13422895236) (lf 9150621008329054142554) (lf 13422895236) (lf 13422895236)) (lf 1646665) (lf 3293453) (lf 125355869110316)) (node (node (lf 120409073885339) (lf 7453232280287582666764) (lf 120409073885339) (lf 120409073885339)) (lf 5839151127) (lf 3539285) (lf 136354475212896)) (node (lf 125355399856260) (lf 15504007363) (lf 13422362635) (lf 116554004594740)) (node (lf 1414164371814629402) (lf 2023635) (lf 109961632350236) (lf 8043735284817523802176))) (node (node (node (lf 1140957193) (lf 1130514568553513002) (lf 1140957193) (lf 1140957193)) (lf 48933703852041) (lf 3277089) (lf 105565330604086)) (node (node (lf 103914386186381) (lf 7453250302382673575962) (lf 103914386186381) (lf 103914386186381)) (lf 136903762026697) (lf 3359083) (lf 8412535047308448284716)) (node (lf 1351104630041640972) (lf 108203214755541699262988326) (lf 109955995041803) (lf 1117015860944044084)) (node (lf 4362592315) (lf 8121147479) (lf 819740897712701468) (lf 9150539933640156676168)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265123246295321624660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 13624729795) (lf 2056379) (lf 8412670146501176623132)) (node (node (lf 46732801122309) (lf 972852292208951304) (lf 46732801122309) (lf 46732801122309)) (lf 7449747535) (lf 3359031) (lf 123158187999296)) (node (node (lf 35736342732817) (lf 107764488208452) (lf 35736342732817) (lf 35736342732817)) (lf 15101304989) (lf 3375485) (lf 9150566939844758159404)) (node (lf 167130062790672) (lf 1941733) (lf 1116998268757737483) (lf 9150539923744552026166))) (node (node (node (lf 13221601413) (lf 1117012562409111638) (lf 13221601413) (lf 13221601413)) (lf 1026937276696404162) (lf 3252619) (lf 9150611967044938924060)) (node (node (lf 12416360585) (lf 6272568601973985820684) (lf 12416360585) (lf 12416360585)) (lf 48933972254741) (lf 3162439) (lf 14227947604)) (node (lf 12013887651) (lf 15101296800) (lf 85767678558219) (lf 900822184887795764)) (node (lf 11437512784544503578662) (lf 974931) (lf 1117012562409111563) (lf 8265042167208377647162))) (node (node (node (lf 614411) (lf 9150612004428334268512) (lf 614411) (lf 614411)) (lf 57729796874311) (lf 3293455) (lf 12214255668)) (node (node (lf 119859250954395) (lf 8781415867995595816972) (lf 119859250954395) (lf 119859250954395)) (lf 48934106603593) (lf 3244383) (lf 16643981418)) (node (lf 1324114368157466630) (lf 13134604255219359170628) (lf 15301640203) (lf 116555346772020)) (node (lf 9224227824150620029098) (lf 1859763) (lf 123155772080156) (lf 1008911876090413120))) (node (node (node (lf 3288473609) (lf 828747002958528520) (lf 3288473609) (lf 3288473609)) (lf 118760746303684) (lf 3260711) (lf 119858981978166)) (node (node (lf 121506572181645) (lf 7453340374375221149722) (lf 121506572181645) (lf 121506572181645)) (lf 15101272265) (lf 3506539) (lf 864785693569187884)) (node (lf 130303739125901) (lf 1108016365720846534) (lf 123151745187851) (lf 1117019159478976564)) (node (lf 12953575611) (lf 974903) (lf 1116978477548339228) (lf 1117002666804428872)))) (node (node (node (node (lf 1335443) (lf 8412724220483030745172) (lf 1335443) (lf 1335443)) (lf 1613893) (lf 2007277) (lf 981870486714236956)) (node (node (lf 14295408773) (lf 5903624713299868942348) (lf 14295408773) (lf 14295408773)) (lf 6510223433) (lf 3522871) (lf 116561655005256)) (node (node (lf 15100813469) (lf 891817185193279550) (lf 15100813469) (lf 15100813469)) (lf 794711) (lf 3473789) (lf 8486529189186280128556)) (node (lf 1466419) (lf 7449960551) (lf 981901273039798283) (lf 8265123229802647207990))) (node (node (node (lf 73735) (lf 1035953265466703958) (lf 73735) (lf 73735)) (lf 1026937276696404100) (lf 3449251) (lf 11543150636)) (node (node (lf 828750302433935496) (lf 7010456379322219577356) (lf 828750302433935496) (lf 828750302433935496)) (lf 12544308436063486509076) (lf 3457357) (lf 15435874390)) (node (lf 55528894275619) (lf 6913040483) (lf 1116978477548142603) (lf 105560230330420)) (node (lf 9076653868811560468630) (lf 679987) (lf 1117015860944044043) (lf 9150593969139103825978))) (node (node (node (lf 3020136461) (lf 1130496975025029142) (lf 3020136461) (lf 3020136461)) (lf 57729259986953) (lf 3244315) (lf 704564)) (node (node (lf 15944730714125) (lf 8781505939988143390732) (lf 15944730714125) (lf 15944730714125)) (lf 66526426882121) (lf 3391845) (lf 981879282806980652)) (node (lf 58826892337187) (lf 1099008066820260004) (lf 94563771711499) (lf 125351037157428)) (node (lf 12953559227) (lf 958565) (lf 136349911810076) (lf 1008911876761583680))) (node (node (node (lf 1812111379) (lf 891813890416492552) (lf 1812111379) (lf 1812111379)) (lf 7181262915) (lf 3375405) (lf 12214681654)) (node (node (lf 8117414155484147122316) (lf 7969849211738563002400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1558295504352788506) (lf 3391859) (lf 8412616112101741101100)) (node (lf 1450155) (lf 1108016365720617126) (lf 136347495333899) (lf 8264979114614571089974)) (node (lf 175926223028272) (lf 16712130791) (lf 9150404801462079504412) (lf 8412724213885960978504)))) (node (node (node (node (lf 1089541) (lf 8486529211176512684116) (lf 1089541) (lf 1089541)) (lf 55531042054213) (lf 1941693) (lf 8265123215508996046876)) (node (node (lf 12282159251) (lf 828743704692031500) (lf 12282159251) (lf 12282159251)) (lf 5704933443) (lf 3473723) (lf 125357748158536)) (node (node (lf 2617548835) (lf 107759119499332) (lf 2617548835) (lf 2617548835)) (lf 1843297) (lf 3383707) (lf 900819985864507444)) (node (lf 12550856883) (lf 1949932) (lf 119852807929867) (lf 1008906379203444790))) (node (node (node (lf 1188959098322862084) (lf 8412724223781565628506) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 126457260597442) (lf 3211529) (lf 116559775957036)) (node (node (lf 85231410240267290920763402) (lf 828752500785184780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 9003002017000365523092) (lf 3391829) (lf 126458467762266)) (node (lf 125905692565667) (lf 7181459491) (lf 12214255627) (lf 981894675969933364)) (node (lf 16711688377) (lf 2007251) (lf 94568469331996) (lf 8265042170506912530496))) (node (node (node (lf 94568470126724) (lf 1130514567479771162) (lf 94568470126724) (lf 94568470126724)) (lf 57730333745221) (lf 3490077) (lf 15435874356)) (node (node (lf 1279039888305586188) (lf 7969903243938975268876) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 66526963769417) (lf 3408231) (lf 1116987273641361452)) (node (lf 1417261) (lf 1892455) (lf 1116987273641295883) (lf 1035947767908483124)) (node (lf 12953559197) (lf 2007269) (lf 8412490002516081475612) (lf 954873077937373256))) (node (node (node (lf 10403111059) (lf 855758701360300040) (lf 10403111059) (lf 10403111059)) (lf 14631395522) (lf 3178801) (lf 123157785346106)) (node (node (lf 4228128799) (lf 972867686445547556) (lf 4228128799) (lf 4228128799)) (lf 1126020867820241050) (lf 3375481) (lf 8486457131592242069548)) (node (lf 1400999) (lf 66527500755017) (lf 1026922976333217803) (lf 7822320307239519846454)) (node (lf 106115691389105) (lf 13872496543863466164312) (lf 8412580074508629049372) (lf 1026930673317609544))))) (node (node (node (node (node (lf 155659) (lf 1026937269984608340) (lf 155659) (lf 155659)) (lf 13356277955) (lf 1121531563521802424) (lf 8265042150715703230492)) (node (node (lf 46732801122323) (lf 891787498379329544) (lf 46732801122323) (lf 46732801122323)) (lf 182524299477004) (lf 3424565) (lf 116561118134336)) (node (node (lf 516127) (lf 909831590682116158) (lf 516127) (lf 516127)) (lf 14832853205) (lf 3539321) (lf 94565114232876)) (node (lf 1958079) (lf 1630363545428901930) (lf 981890277923356683) (lf 8265096208204882935862))) (node (node (node (lf 2483200005) (lf 1026940568519524438) (lf 2483200005) (lf 2483200005)) (lf 117111478853765) (lf 3187075) (lf 9150593952646429409308)) (node (node (lf 14563860617) (lf 666609716033650700) (lf 14563860617) (lf 14563860617)) (lf 14295916691) (lf 3440961) (lf 123159530176596)) (node (node (lf 11476967587) (lf 118754235842640) (lf 11476967587) (lf 11476967587)) (lf 1585320401054597152) (lf 85765396856843) (lf 1026920777309929524)) (node (lf 11363716796102272647188) (lf 958563) (lf 1026940568519524363) (lf 8265006138411358617658))) (node (node (node (lf 106507) (lf 1117012562409242714) (lf 106507) (lf 106507)) (lf 44535120453701) (lf 3162383) (lf 126455380754476)) (node (node (lf 120409073868947) (lf 7010528436916257636364) (lf 120409073868947) (lf 120409073868947)) (lf 5839052823) (lf 3359067) (lf 126459138850916)) (node (lf 125355869642884) (lf 15504007331) (lf 14227767307) (lf 981901273039798324)) (node (lf 1414164371814563866) (lf 2023603) (lf 116558702215196) (lf 8412670166292385923136))) (node (node (node (lf 2214731789) (lf 138000118448170) (lf 2214731789) (lf 2214731789)) (lf 57729796874249) (lf 3227941) (lf 109963377180726)) (node (node (lf 121506572230797) (lf 855785094605422618) (lf 121506572230797) (lf 121506572230797)) (lf 14564368585) (lf 3391851) (lf 8486322023603420708908)) (node (lf 1351106279510409228) (lf 131407143526567) (lf 116553870114827) (lf 1035953265466703924)) (node (lf 4362592311) (lf 8121147447) (lf 1026906483658752028) (lf 981894675970048072)))) (node (node (node (node (lf 1204357) (lf 8412697198885266473044) (lf 1204357) (lf 1204357)) (lf 14161600707) (lf 3113076) (lf 8486457122796149047324)) (node (node (lf 14295408787) (lf 74773770665992) (lf 14295408787) (lf 14295408787)) (lf 647243) (lf 3408183) (lf 125357211287616)) (node (node (lf 53330676293661) (lf 909835988728627270) (lf 53330676293661) (lf 53330676293661)) (lf 14832803997) (lf 3391869) (lf 8412724198492798189612)) (node (lf 1450157) (lf 1941677) (lf 1008916274136809483) (lf 981884780365398070))) (node (node (node (lf 11074183301) (lf 1026943867054456918) (lf 11074183301) (lf 11074183301)) (lf 954873085387358340) (lf 3260675) (lf 1035913683316555804)) (node (node (lf 12416458889) (lf 7453160222693544607756) (lf 12416458889) (lf 12416458889)) (lf 12544308436063486623812) (lf 3227975) (lf 136353669906516)) (node (lf 15235113123) (lf 15101264032) (lf 1008892084880637963) (lf 1026922976333217844)) (node (lf 11437512784544503578646) (lf 974899) (lf 1026943867054456843) (lf 8412616119798322495546))) (node (node (node (lf 1155085) (lf 1117015860944126048) (lf 1155085) (lf 1155085)) (lf 44535120453641) (lf 3227927) (lf 12885426228)) (node (node (lf 119859250946194) (lf 882806691430170636) (lf 119859250946194) (lf 119859250946194)) (lf 66526426882133) (lf 3318163) (lf 864785690750517292)) (node (lf 10847144912192639614982) (lf 13134604255219359170596) (lf 15435874315) (lf 1117009263874179124)) (node (lf 9224227824150620029082) (lf 1728691) (lf 125354795368476) (lf 8265123235300205346880))) (node (node (node (lf 5435957257) (lf 738665112659066888) (lf 5435957257) (lf 5435957257)) (lf 118760746303624) (lf 3309863) (lf 123157516910646)) (node (node (lf 6936696433977169445004) (lf 855785095008075808) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16711950553) (lf 3285391) (lf 9150449846254446313516)) (node (lf 8707709976289488486564) (lf 1108016365720846502) (lf 125351036878855) (lf 136347495776308)) (node (lf 12953575607) (lf 7986798679) (lf 7379517370382741323804) (lf 8265123239698251857992)))) (node (node (node (node (lf 1597587) (lf 8486511196778003169364) (lf 1597587) (lf 1597587)) (lf 5704818755) (lf 2007261) (lf 1026906483659030556)) (node (node (lf 954848892909928580) (lf 6124985642184786214924) (lf 954848892909928580) (lf 954848892909928580)) (lf 1728595) (lf 3359035) (lf 13422477384)) (node (node (lf 123708011454621) (lf 7969885257028256448574) (lf 123708011454621) (lf 123708011454621)) (lf 794655) (lf 3506557) (lf 1026915280154820652)) (node (lf 3691421747) (lf 7449960527) (lf 1026937269984591883) (lf 8412697182392592056374))) (node (node (node (lf 188423) (lf 125351439925334) (lf 188423) (lf 188423)) (lf 56630687899719) (lf 3547567) (lf 100067101294636)) (node (node (lf 972878685320429716) (lf 7453178237092054122508) (lf 972878685320429716) (lf 972878685320429716)) (lf 9003002018649834406084) (lf 3490125) (lf 16643981398)) (node (lf 55528894341157) (lf 7181475939) (lf 11543085067) (lf 1116998268757737524)) (node (lf 12953526455) (lf 13651122103079349665842) (lf 125351439925259) (lf 7822320312737077985344))) (node (node (node (lf 80999653353768227677749252) (lf 1130494776270176282) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 48933703852101) (lf 3277083) (lf 14630469684)) (node (node (lf 1279039888305635348) (lf 7453376395475658784780) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 53332287332425) (lf 3424613) (lf 1008900880973856812)) (node (lf 58827831877675) (lf 1099004218327990436) (lf 1008900880973791243) (lf 7114244148)) (node (lf 12685107373) (lf 958549) (lf 774704901304713244) (lf 1026926275271098432))) (node (node (node (lf 5570207763) (lf 909828288926007304) (lf 5570207763) (lf 5570207763)) (lf 7181393995) (lf 3457325) (lf 105565599039546)) (node (node (lf 8117414157133615890572) (lf 855785095276511268) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 121510733373595) (lf 3424627) (lf 954857684774584364)) (node (lf 1450151) (lf 9076870067985174806694) (lf 837769590141796363) (lf 7379562420672666271798)) (node (lf 175926223028256) (lf 16712130743) (lf 7379535384781250838556) (lf 8486511190180933402696)))) (node (node (node (node (lf 872488965) (lf 1026937270387376212) (lf 872488965) (lf 872488965)) (lf 6778691653) (lf 1810621) (lf 8412697168098940895260)) (node (node (lf 12215050386) (lf 7010429357724455305228) (lf 12215050386) (lf 12215050386)) (lf 5704933395) (lf 3506491) (lf 126457259802696)) (node (node (lf 2885984291) (lf 972885278631592004) (lf 2885984291) (lf 2885984291)) (lf 6510288977) (lf 3408255) (lf 954863182198259764)) (node (lf 12550824099) (lf 15973843120) (lf 123151745466379) (lf 9150593966940080570422))) (node (node (node (lf 9740205138888510980100) (lf 8486511200076538052698) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 126457260597442) (lf 3227913) (lf 11543429164)) (node (node (lf 85232590831888008332066826) (lf 7969732107153134878732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 9003002018649834291348) (lf 3424597) (lf 136354072559706)) (node (lf 125905692565637) (lf 15504023779) (lf 12482723851) (lf 1008916274136809524)) (node (lf 136352328261814) (lf 2007219) (lf 10469408796) (lf 8412616123096857378880))) (node (node (node (lf 253963) (lf 1130534358689366042) (lf 253963) (lf 253963)) (lf 48933166948361) (lf 3522845) (lf 868404)) (node (node (lf 88521223397517) (lf 8781559983183671934988) (lf 88521223397517) (lf 88521223397517)) (lf 123709622493385) (lf 3457383) (lf 7822239236948668891180)) (node (lf 26941055131685) (lf 61029942616103) (lf 100059182432267) (lf 1117012562409111604)) (node (lf 12684992669) (lf 2007253) (lf 8486276978811053899804) (lf 8043735289215570313288))) (node (node (node (lf 12013756563) (lf 7969849198544423469064) (lf 12013756563) (lf 12013756563)) (lf 14631395522) (lf 3244337) (lf 125356808634426)) (node (node (lf 270367) (lf 909828291207708714) (lf 270367) (lf 270367)) (lf 1126020867820175514) (lf 3408249) (lf 954857686116761644)) (node (lf 1564843) (lf 66527500738633) (lf 102261695397899) (lf 900819986804178998)) (node (lf 869299194305118384) (lf 1693419988264583272) (lf 9150449837458353291292) (lf 9150611991234194735176))))))
set_option maxRecDepth 524288 in
private def p15590 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x26be4d182b4935b0e341d249ab871a10824d4c3db046b077c1c78420845b08b40098234934f251c1e18354934b065c24581a29347130c28949a182120caa4cfc30705460ae24cec2a30579266e0f281c6933314342728386932f0b642004995832e079c0d7422f89f213ac1c4420b87960d541a98033041608ba23ac4e508e9264e24d89450961264616789870561263e184898a931b085415b498b818a0bf24a0c225128126260ca81a4930f130c2828400930b12fc158498387c210024c0c4ff080125fe1a18341003525f615182fa92f7075c2104979926a07da4bbc2e3065125d6164840092e7042419649718592024c15c496f8116036a4b6c2cf12c925ae286819908d207224b4c1990391259e026804b110d2596432840092c70124023893d821e0362445c5010801221e19b83888a3b0a6c17a443b801e050211cc239087600fa220c2ed065d015e02b844102211466016805a88db0c3c210446388da053204cc4510131110622084628a2f06640e1451589f2144625a82848a1f068c24284a503e9142e04d893d001914261ed84208a0710741d2447182520502222c44500ad119e49d83508887015c221843f007903ae20784a903ed03a607480eb084104ee09d846708e113ee14d8219055d10ae081842a828f00e40a340058076001227bc40d110d13c6017814089df0994445403f806a00fa021c03500850d461ea8350817b012405e40bf809202fa11cc03b0471015e0238056829f00e40a7414d8072053204dc0370135026601b8098834f0f640d341a587b206920d4c3d903510ad61eb82b485670f5c15942b187ae0ac20d1c3d903450ffe1e983fe855f0f5c157434d87aa0d321a7c3d5069d135e28184f68923140c24844d38a06135a255c5110a1d119e27d8466888f142422344a9895612a2250c4ab0941122e255848a88f712ac23d445f8956117a268c4d309a1132e26984ca8987134c26144b789a612da22ec4d308b913ae27884ea89bf13c426f44b589e212d226cc4f109b110be28e842e89cb1474272446589de1192214c50b0851103e28c840e8a27145c207450f8a1e103a27cc515081d13ce289840e876f13e41db442f89e60eda006c42f001910a6214800c895f0f64257495d87ea100a1aac3dd06a9073e20681ce85730f7c15c42fd88160bf217fc40b05fd0c06205830085f7102c17d435387ba0d4a1adc3dd06b50d5e1ee835686b30f741ac42bf87be0afa15dc3df05750ade1ef82b6857b0f7c15e440587b61012203c3db080d074620681d0839b10340e6430388160c0a433c3f5128d2186106823a88ef13c423b40f183b605ba077c0f1083e03ba3b9c3150e0513d603d801a88c30fb4219402b80560112208c41102f6257221dc4610875139e18a882a80c7018c273809a808301b414883610081104620883a48083095401a8040888f111c0314147828e0532237c51109ea0eda22ac1e50cc5104e0f38772807b00d401e41f38826012c026886108de0b1c19688670646167a0c6c1f30319113e22784548893003403184490851049e093814092c305ec1ce415980960562431c3d310c52576208839c92b707940fa44cf8a3e1266288849888e70b24195444588e6133c22249358a02129a218c473001a133c2184865881e13fc288850e895b018c256803e90c70f841ff45018a06140225ec511097912c61ec8199034912be0cc81a2892b10340ad80150929125e0cd81e9038911be205886504a2218a235c4fb08d510fe27d843e88d3147424b44418a161102225c95d031510ce1db840f126a13ca213c03912b50016234846f084e10cc21d84b1000910b622580628083018c223844b084e10b421d84af000b0014020495b82420532227c4fb089d139e22784fb089500160028238885700dc21544ad92b610ea22bc4ef08ad11b6273846888a7142c22944618a1212b2224c50b08910336206840b019910ae03c8063088e11242258427085610b42308453089e044405f83110135114622884ef08d9139e284843a889b147c28884e6828f11bc03184330899050e206840b12bd00460a18011028d257e03e80ce92bb018c23e895b8a12111a4acc207047d146e1f48439884a146c21c850d8a1a103a24ac40d0816033a21bc4370929253e4a7849692af0f6c0de840488070f6c172840287fb0f8c1be83fc890b1444242495587ee0f6c0dd8404825704ac00d495383ee06bc251c4a3091b1474246495185e2251a243c41b073910d624381f7086a129a4a7c51d090525360d28939881e24e4243440187a6100227bc4f7076d252e22c84bf8a0612fa4a4c4cb09a6127a25dc4bb098f1474263494787b6100a4a2c503090d250e0ee842092830f741a9841b056d24fe1f681e7035922261eb82cd05320aba094c129024e074a443c1cf02fe074a128c20d04fd0936128888d049a2222128c88b111e094444341d3881a074a445c2630496222a49ec4ef08a124ee20784d71273140c289412b825204ac1e8440987b6102249bc40f03ea143c28884a4926b147428644d58a221352499c40f08ee13c428a493184ee0bd2497c425125b13f4065c51d0a35020604080ca854f0f4c1f38400854b0a94153801a9257066c0f181c28f9b1f3416982d50f791f363dc82dd0f9924a6494877f05ba1e42494c2d305aa1e0a1fec3d307f9) (q (ReplayFast.packedGroup 6 0x2a5c3b48757132e2a6614c821f13a12a5e1eb8a4913320e4c1ca836d0ecd2716206819d13892a56139815314ae2a4e32f83d714921d563b083150ea92a461088278951f083413c483185b20b3c4188a49105d297e5478a5f109d2a3e1ec8a4914c329844264a8d8ed629543b743bd861203141de4a8b832e0a84219478583ce1e121a7c93b069d08e60cb82389513061c1d04a0b866e282a543ca550ae10df61be86c6950b2104169882a950702ec3044a8187be25ee206897a89eb0adc15c820909e929fe18a882694fb082453e488b89360f844454a7d85d20ada53dc3d307aa1daa1acc10f064f079c1ac427f87ca0c9a00bc01704fd29e60f081ac94ef0b4c40349d5859e20ba4a4c2cb1071248e1da81a28a3b0fb40f3842489b70f644ea44c9929214721d4c4c309b50bd649183a707520e2426482f49247143411784c712451fe616c82db0ff129d6167883094e727741584a71886a27a24c2c22f130a13ca537c2cf0c31265e1678756930b0ec44c243ab87b22924255822f0c5a13fc1d5899694db0cfc5334a6b863220c2534c10f01b9268e4d182b294cf0fd41b64a658626298e18a880294a30b4c16e87dc824b2944166875280cb019409244bb8536147425d82ae93230c4c4234969853226420a2c0130289253e4b4894f095d0e2e19c8395071526460458990877b0bf41de840b12f526461f2899094c30c5441c44c5898a122c4f44a5f862a20ea4bcc3e107d61d621acc979054d04fe09f835894bb0f4c1eb874e94b712ac27f886294b30c543ab4a578e961d3452ac3d51491294e08780d694a30b5c165873a949f06041cf47ed85ae0b6416587ec899f133c2124a4d8562292e1da81a494930cdc11749b187ae022c4d849b787c2259242fc3e512c921760878a0890b70b64165875890b30b5c16c874290af0a641f8432785a62592033c10f064d015e0338056820f00e408345b7822a26da227c079089d0636038818c8acb0c242db43c1860e15921bbc0490816013442e825110b6012c42c817d10ae060442f83c907820dda523c029008905b60b68a4388ea016a4c5c27b04f20a8c10482bc88f309ec13c80190422262c0ad4475802609e2002c005071e11d423c492387620bd22dbc0c505fd166620e841b0b2303142adc2fd079e074a23cc41b009a011c025855b071a16dc09b816508f212dc1428215043e086c2cc8591148616c417382b70546248a522c049009625a2521c41b0ad5290600c827888eb0e34023804b0a9a14dc23a854d026e14da51fc339045d0dde1b183770a9d28ae04982bc8ab70e3c2ad4a09881e117c06c49238b420c442d44573826e05922b6c083035115ae16f83288acf045c5044565818a28ea276c4f9096a0a0a23ac16508ea259a002c41b009a011c1c685730ae2259c27684b709960a1410d8565000a15b42b3856b062215a22b3c41b0ae60e342b8896709da12dc0268047050a086c2b2821f0ace0854274850105460adc16482e50aea28ac2b440058092013410a821f0ace0b7c15b829705460bd42b540038006001204bc02f012d13be10f89ca849b0c2c15c406580ca0932092c065111e13bc44840659246049200fc01f00c928f6387821f0df128ee15182fc88870d1c00d406580ca110a51cc5bd0b9e04dc2df4235861a08d251bc1970865134614d82ae83fb07f41d2411d823a051a193c4d1064d018e07d807100c528d60a083589467129c280886294630f144a34a2f871a281a516c48b035128ae1f2840093db04840a3492384a609541278926924327b42584125824a09941338924824b2484134892282470494091842e86eb0cfc1aa437186ea0f0c1b84a298492243243ac3dd135508e627f84850345002e48588748007002c0018238943b076450e4a27871a0d4a512c1db0326080a485c24f04b6242a511c3f703721012510c299055d143e0cb850e943f12a42914a1d861203140794a1b8612108250cc9dd0961285e19f8372800b00140a64a1583ae073a509c61705a6188a508c21307a1283e1098278941b09cc17f4a0b89f213ac1c144c989d613224dfc1d5137d278620681d508410eb61d683af13c12826186832c940f0cfc1a94a05896e136a501c055050f13e425a828694030884114801a93ff079c0fb49fd85c6267a02ec02d00b9279e1ec89e693f713cc4a281a288c7118c01f49f985ba25921f8c3f1067210ca4fbc3f50809101e177840693eb0edc26182ae93e70e4c21249f18176103c250849693df06944f6c48b0a0e10024f5c34f09b212224f4c197034926c64d8840e93cf24e425749e589fe121425749e384ee0e224f0c2b113bf06944eec48b0989276e275849c93b313e426c834c870b13ac1c249d787ce06bc20084370a0d141628282a693ab06644a6495387ce066c0f1895293a7261427949d193460aba4e7c6a904361a5228dc3950a3504be0ab850d08d2070a096c12d025e0f42083c107085927361f4842493970cdc1a849c987a6271e43282a689a31344289407f80fe033a031c03700c5113e08080bd089e026a0acc11f02c205624e2c34513870fe41e8407d80fa027a4e0c38503c2054c0e649bf83d606740e649bd85de10224ddc30b065526e614c82cb056126de17789b5861a0caa064c30b084101ee03d80c88403078410049b385460ada4d8c45f01b5) (ReplayFast.packedGroup 6 0x108c0fc83a28a2b25841d244c5879a13da1f1c4c513710eb614c8a7313d10bde16782db0fd108e61eb89d0842704dc108c239054d07f6279822f0a02054c153856f0bc905c6045817113aa0eb20f6c2c912c9059e1428a0506a104ee02a8514823f0f8c3ab4059941215bc08f85c700b20ef402c811f02761bfc02a874d103e04dc1ec840f08f628d40b3413b80b20ef408f8a0900b209cc54781ed0bfa0f6420784f908f613ac0b1813b042207f409b8a0b07260e7c0c4805502cd07f60ea840d1042207428483f505ee10140fe81d084230f6413984f909d6058c09d84ab0a3e103c23d862f151e208440e87c707b609e41088213138a299c5088788827709cc09d86fa8bfb1d2c1ea813a83db07b41f0863d07ff0f4c28984b7081e11ec02a82850bfa08541e984ab09fe188c1ff82c904ba09b43f1462f80aa17f609b8a0b0baf059c1c9859183120e8a0f6c3d302761d2a08fca090ade016408f859103da17841d883bd0c550ec609b821f0bae18cc1eb851309e6130c269835107620cd4157862f0592219a2ebc3d70a2613cc26184d306a20ec453782ae83db01641de8059141215bc08f82730bae103413989f30bfa07540b0862d0a120bdc0f681d088c3065c23045fd87ae13e427584ab0a3e2a3c13981610bfa18b40b183db0c5209e41fa8211042627141b685f314230e4c28e49f387ae09cc09d85dc8baf15bc0b985d68ffb04dc30bc197034505ce0b0861702e5175e2b785dd07c2175c27f8401059e176a2ebc4d5147d16462eb83bd0bd609cc2f38161843e0f5c28984f3149212dc269828502c213ba2b7c30903b2164208fc059077a016408f856f01160f5c54782730e0e015428a8513096e130c142821504321ff4136883705920a64158451587ae087c28a499984222842383c3d70e2e087c28984c305660a643834989945a103a2b7c273077a268a08fc059077a047a25cc4f909d6058a0aac13106e9047e08f8a0900b20552259c08b050a12cc25c84bf08be0acc4b7829701720bf20aac08b07ae103c245856f02aa107c17b898903a505560aa879b80aa26644d8415581160f5c27c84eb0a26130c207848b04e6055438c816307561c522b7c3d70a2612dc207848b08be022c13989e90ade107c18282f703a606744f98a3d0f360154141832301b927ce1eb89f28adf15bc04583d7081e122c28984c3147a117c02a89b101ba02e408482fd065a0a5c1588a4d859e0b644174a3d826e06a24f9c13b0dc915be1f0856f12932524311456f87ae144c261840f0916022c0b881a5147a0ed208fc059077a047a0b1c339072a0e0a08fca09151e09cc08f8163083e0bdc0e881d303c20f340ce83d702761dac393851b07da12ac3b3851f13e6299a0b1c11f00b210341eb82730a2612dc0b181d50a121dac36e821f042f0154142416384e629340aac3d70277282c1c9839c823f282454781c104e604ec20f82f703a2074c0f083c7079a05541eb811f149105561eb83e10956146c28f8767084a0e4c1b6413b941201640e0827302c604ec0ea89e10ab60efc05c81cd03c2047c02583d70db215bc1f0815500aa103c28984ab08be12dc28f80d901b60a14141842501fe01cc0448085042e0a34224413b84e6058c0e08a4d023f087c1eb851309e612dc269828509de0154029811f02760562526c3d70e661b6402a840f08be25cc4ccc0b915220bf24b9c93d01b225cc3b0416387ae29244cc840f0db20e4c23d805502c606241d049a5934a103a51fca3909dd28d60c483a4941f07540ce81eb039d28260ba8a4e93a704dc499c055126605924d1c3d70db61da410f898580aa14521dec47504f200641098209146905a636d8055141101660eb83bd02d2016242fc10f01d51e4e1f08965059e1d4a30cc3150c3105c6045879280b3063c13c817100260162428c1930749212618a861a90770f84311483583ce29c2418c5131272069426183b5876a0aca0fcc18903f105ce1eb89b6809f013c0b94809872a282a1d5c867059229320b4c3ab074a05a45078354900f12340d6479385b20eb2154c20904f1031e15480c705f9185e16786168eaf0de41ff43ab8eae054c54781d7081a09cc1d5879314aa2024418880705920b4c4b4881890630fac311880790461424182831510311e4e1ec881f100e28fc1f5881d045e2664199839314ce208431182c905a625a440a462387b225921d5c75707b2054c1de81d7081a09cc1d58509060a188c16488671062295410f87930c4a0b2c30c479385920f6404589a3128e103c1fb848b13d21e4a418c831147e20dc165884a9063212416588348c470f640a9862314aa20c454c861890630f6442f46238c4620dc18a884a8c47054c4188623062a185a418c3d9011626121d5c75707b2054c1de82730756295442888310c6620ec045821f13470a644d14831859220c44b4c3050651214652a83d910a2217e045821f135d21461ec863310be18621d5c757077a09cc1d5830510a22526164832890a30f64428808b0c5a217c30b485187b20eb441c829913a50eae42883d902a60eac418894910992146428883712d218aa1d5c1530756022c52f83ad87b20eb21d5c3ab0c450eb61d689648eaf054c0eb840d04e6295c3ab8509060a2a4a4cbc21f14411d5e139815314ae2a3c5468a95060a25ec1dc83bb07ae))) (q (q (ReplayFast.packedGroup 6 0xf7c4f0838f0c96014c00980c702ce0f64139826c88eb13cc0f6c94509a6069c2ef835082cf0f64151830707be27841c6838f04e61c6402a816705ce0adc27c82150a21059e13980310ffe0b8c426829509d9031e02983c1018e16fc063801300a60c1c1ef89e1071e18d4139805305460c1c17e80b907a607f2063c01300a60f7c18389e1071e0f040b385bd07be0c1c4f080c705460f041c68475066e0f841e9813709e6134c1a8821503da0ada23ac3e107a60c1c15183df04e613cc27c894509d6058c314847509ea17ca0b3c01300a60f4c1ef830713c20e341c782a305fa02e4063827309f2103c25a845f0ab6059c23a85d704da18da2ebc5fd0dc9059e1ef89e10ab60f4c27c84eb02c6103c22f84b5071a0e3c0b38a5502a626fc13686e68ab70f4c279894507c213d64f4855b12c9059e2fe871480630c1c15182b7133e082401882308027014c183816700250ef64bd83ab871a0ef20b3c38d077a0e3454040138756014c1e085d905460c1c17e801309ea0f640b385e3026e13cc26989cb042a086c15b82e70c15059e02982a3060e0f0417e83ab066e176400984f504e6175c3778055026e059c10a821b056e0b9c3e045d780a60a8c18383c105fa25dc1d583370bb2004c27a82730bae1c4c09b805502ce085410d82b705ce1fea1d5c05307821764151830705fa004c27a83d90e321f6431680b912ee0eac42644f594f61b742f68737017225dc3b283ab80aa21720fdc2d5105d004e02983c10bb2004c183897703f60f4c27984d3060e0a8c1d5883b05920adc2f3821505a6272c09b85da8757284c41d41fb8bb2004c139805305460c1c17e80b912ee07ec27a83d309e6134c2f482b7042a0eac4e545e987a60b244db44f587a61bac0fec51300aa117425b85f083f70f4c029827309e6144c25584d308ba12dc25284f514160e4c0fd81fd0bcf0c1c15182b7042a272c2eec1370c8507ee087859103f513d6151830705fa02e413984f50bfa1c3a27ac2a3060e0bf405c8a5301060ae40fec2c91075004e02983c10bba179c02983c104e607f42f48337002507f61e984b88027014c1e982a3060e0bf41ef827304f2006400989c509ea0b240fe45dd8bb2014c151830705fa0f4c05c827312ee144c22e84b70c1a183c087893d0bba07e4505460f8bfa1b3a306c6d70bfb01542f8c28501b6177e10a80830579177602a86d88bb30e3c02983071501175e1ec84ab094a043c18a88391416108c0fb45c785ce0ae22ccc071023915be041899e8ab7020c16482b88ab3043c4ff450f87b22692274c1e7126d11361ca8163089a2732259c38d073910c62188746888b0f6425544318e920c443a2440583ce143a1ffc2a110150ec614c882c875704dc31c4383866e0f5c51b86e286e30c4c36a4283843e08e20f5c2d9107505ce14d82388293065c237898082770c644174059821e20d2029c27b00a601641c6838f083a106c13985990276052430886ff00aa207c09b83d909f2144c23b84b508ba059414181530ab602e406c8109065a0c8c40c4149827601641c7859900a605241c6860d07b209cc5058173072a183a0b9c38d0c1a0e3c2ec813707b209cc2798a0b128a0e4c30b862f0be105260b9813b07b20164029838d04e61aa413683d9151e0e341c7841d04e61c042558a49141615bc24781530726299c1b8862f079a052436f81cd032e0fb453c41738276014c02c83d9071a0e3c139817303d609b609b805509f2282c23b85d683d70e3c31e4173951e09cc37d83e107fd04ee029865280d3054c443405380b20e341c782730b32014c034862b0bd60ec42f04069871a0e3c20d8069134604ec045870680d30f5c3b4871700aa022c289845d0986037441b81091372171a029c27300a60584034417185e210220acc9df056901a602c838d071e1664034826d00a60f5c13984f909e613ac4a281630c52056431683f5080a06ec2f981971472068a0acc27302e501a6136805300b2106c3cd405384da014c0b881c104e6087c1eb84f91492136425a84ef050a0a0409c815900d211120b8c05304da022c10f813587ae20c2029c059071e1664136805308360e342ee83d709e6251428984c3011604d41d58718826b05c41f0894880a70e34002838f04e60e0c02984e90bbd014e10f838f08360704139808b0966014c10f83d7141613e45248513072a1364261855909de0acc09a8159053a0a7c21841b9833a26fc0f583f7037205f40d9438387ae0e341c784b90e2909b602c838f0b322a3c1c6841d083609cc2fe83830e4e05842f380550e6609b437e876a84db0fb41eb84f909e612d42808285042a08643a0897504d91cce1eb87330a1a144c065845d0a3a0e4c4b980b906e205f42ad472782c21c9a274c16309d2134c51f472787ae0e3425c8766870717f402c838d04e60e0c3ab81610e4d1d5e2fe8059071e16641398161082a106c0638475071a179c02a875688eb0fe42068a0f137e0be423a812d138a006a3abc38d033a0f5c20e841b0e66144c22e89730172156c0bf81ce87070e0c2fec5fd00b11bf61fa89568b33106c23c8598870701641c682730dfa09cc02c875706720e0c27583d709f11d5e1c683950dfb05843b3462f951e05441b845fd871e18d22f2c2cd053229ca2e3c32d109515be37d88090df907e61c9840f0952) (ReplayFast.packedGroup 6 0x65409889fa810f00342f381d9081a02e4062812303720c9404380b907b212ac28f81030f2a0fb40de85df02520384100842482530e4c259408787b2144c26580868247031405c83d9001a179c28984cb064a021c4aa83d9081e122c255851f094a123c08185a50f9e1e540cb81e70a3a185c4ff893f0a3624dc1cb80ff0b31040e1ec851309961b92043c80d12620a84402400d801a0c242f0402784322222006c5e7001a2974043875f0bce1d1c0138750810f0034288800d0bce297418980868183085451340878bce1e4c3a440518a26132c30780b9071a13dc2ed819f03422802006c00d065a210c2f3881300a20b2c4164051908e0f640ec80510f320ec40cb83d904720fc410a8a2f1089014628684e5081a067408188450db20a5c0288238804b065c306400d801a00940f585e7004a20ec1698802804b179c40683d9004e2092006c025010e0c4c006402787ca25b2006c0c102520f6428984cb053624c406881c110760b3c22783d90a26132c498804909e62514286848d01a207041f08791032e06c40d1860d0072048c013800c825306741ec85130996030414d8931017204a2099c38d06e904a60ec84f68207146c1ca83391381030653a883a810f0c4c1ec85130a1a13cc26584e5128a021a006c4d71262040c19d80750019021e2f3881904ee07640b18817071a28bc1ba8229044204c406081290172248c4984025804a179c3218173010e0a043a1874f0ebe1dbc14d827702650a0601285e702e6021c3218a5d05020a1c147c9c70e450a1e52e8287138e1c72143c29b043204cc2688277098614143944281804a179c0b9864314ba2194153871e810f190c39f87250eca1d24043875a804b05cc012413384320a541578281096a1302043c21907ce021a05ec38d06b5023613b831f0501014610a8a2e804b179c1fe802507b207ac289840f096e130c24583130fe61e642d585ad0e1a0b5c10c8295032e08e415a828705020a7414f808d00a20a3c18b81a302661122012c5e707fa03440124087930e1342012c3d90382144c25b84c3099610c43cf87fb0b6a16cc36a8843109e1bac0cb821907da10cc13b82850d9e040c19e833b004a021c006c0bd08ae0032218c3d9081e122c21882db0ff218e43f78277032e12e40d187f702ab0e340aa443187b2144c261856d0f0613ec3ca43fd87b20ff418987df10260f844fc43fd87b2206c3c387e1101a206413b83e712ca144c52d84b704ba17620b9c5e70dae190c218817314ba067420684ab09fe0c4c3af873d04320ff411c86db0eb905ce39f875b043205ca218c5e708611b5e36b86e68dd71b544218931109d1b9e2f386e707b20674375851309860c4c3f98219111220b2375c3d90a26132c2f381d90daa210c4278931017213da373c8130626206a372c29b12611b6e14b86d987ba0cfc4e146d78bce1b5a1d7c40f0916068c1d789648daf0f6416889b68dab210c14d881a8d9f0acc40d46438c861d0c3b282d70e9d190e321885905ba1ce2321c73f05b61d2231cc78705b61e0a17bc29904710b4617b87ed14a20b4217bc64305ee18e2321c80510360b543f046398ff60b3441942d190160b443f2462f861e024c07ac51901e918ae3af82d30ea105a618782c902d118a618887588c4b0c5418987508c1f1d6c498876281830764307801b018213da30cc321063e23ca308c8f506462462307c19f0342006a306c3d9129917f628684c7126117c61ee840d033e0d0c1e845d7861e175a2f5c83b05ba1f9a2f4c339072a27044e645e7861e17860ec83dd081a26aa15fc30f01260b9c15f45df871a14222edc4c506a50dce11d83728bb3098c14045d785d205a22b7c08b14a515b61f386228ab70f94311427b80ce09ea192ca6b108105a604982be80cf014c183897700a6019c0b482a985d207f60de840882d3014c1ef830700ce0ef415182fd01720f040098273055207f439a85eb0ec61da408783d502d107f61ec830705460bf405c855b0c320f64279894509a60c9418382a30fae07f43768137034e0ecc1a882e913190c961ec851308ba294c0fec08305d2267a033c053060e0a8c17e80b90782004c1ef827300ce27841c7838d064a17ac36d8a7b03f90c961ec830705460bf41ef89e1071e02e41e082730ab60c9431981fd0e350c961ec830707be27841c6838f07820c9431585e107c204dc27989450c460b242b6899e864b0f6418382a305fa02e4139883b0592267c15b8083042a144c22e84b701ae0c94140406780a60c1c15182fd01720f0400980670ede1cd42f5876307a6144c4db845d059215bc52943bd871e25ea154c38d0779019e1ec801300a60f0418382a305fa02e415486330fb6213c289845d14a6020c4cf82c905ce019c14a880085530c1c151883b05920aa415b455b8c4a07f43884013802609ea23ac13708e909e61898a7e8027014c1518307002629f413c451186261d9227ac1370a1d13b609b864a865b0c64189883284db0c2c08c832c8027004c13d422f86fe1a120f6c1370c81059e0e88153045d031e18589768027014c1ef827305460c1c1e082fd0172004c4f0838f071a031c0b38a7b0bda07f436e4167818e014c151830700260f7c4f0838d071e0f0413983d902ce178c3168137066e13cc52a81ed02a6065c4df85f482cf031c02983070026)) (q (ReplayFast.packedGroup 6 0x210a197c435034506ce1ec8a5c815306cc05481b4864b0fb44ca431783ca07da188c1e50ee10bfe3da83150f650ab615684550cc90b563e481e50f610abe1718330855b079c0f4867681c70f840714091861e0a9400d809105710a760f284cf038d0a3e1ec896a850707942094281822a0cba13fc1e5038507ae167865482e70f4c4b64163861a1082094c7b705aa1f0a034c0c50601014e0068053022a26d40064053801a0b8c17b805302c601a207ac2ed066101a60ce83d5055e05cc1408129066e03d414d806908c21ba207ac0f50e1905ce380874f09ea1e32094c71b108e1e8410f812880d304dc10f806882c7003417783c7128d04ee177886682531ff44ee84d08247148428e406983d61342029c16303b205cc094812300a601a409d4173901604a418c881282c716dc0064149943e109209dc2831045048e081882c80a70a6c1ff400d80a600340918149078204ec41e41498292014c006812302e6213452688148293014c006812302e621343b0855b105d048e09183c105fe014c006808d0626209a091c2ff00a600340438a4d14ed02361e9827e80a7023402981230ec61c440ce84f50f39048e02983cf02c60c3c4b8829d051e058c1878337011a014c0ce8195079e0f541cb81230dc61c2c0a482a10e090a7614e828f82e602343b2871306ae058e156828f02c60234029819d072e0c4437c86e30e160f9c14d838286230a1c27a8786855b023432c429d811a014c0ce829c811b014c1e7808d061e25c419d408d811a014c0ce8163051e0b643a6878b09ea1bfa147c2f702c505a6150863e82470cdc156408d82460c3c1cb8317066e014c0ce8195079e0f54046828f055a05a416482d305ba0cf2156c3d508e902361cb837102460e5c18b8053033a05cc192808d0621048e156831700a606740ca8123067205a2091c3d502450ab618b83d502e60ab44db4397855e014a1abc053079e0d5a18bc173062e0cdc029819d07aa0e5c374870907e60abc545870c872f0c5c02983cf02c60d5e0ca8137061e068c24484d913960854515431780a60f3c0b98317131e1d7a029c3570782014c35c83190d610e161a28442850f0f5409b84f3128a134c143435780a6058c1c283571076058a1c2c6a7059e1ac21abc65900a70c4c029433d861e076437882bf012618bc15c80b9052e17f20b4c55b0ada1b82046c3d502d2085428984b701190cee17b82fe86230cec188872086770f544e342f787aa26da156c2d310b61d12029c0530782190417b813700a60f0417f83d509e6134c41d82d3150a17ac15689ca80a70bfc1f082f700a6188c16982d910050ce616982d90ded014e18480c500a50bde17f83d502e60bdc31589b685ef076406281d302a60c241ea84f909d629645068886851f0bdc147870305a6188a147c28f05a613d43c743258c560a3a18fc3d5026e13cc0d0c4d3128a06a40d180830766068415e42ff86260bfa18bc1730c510bfe0b1817307820c5441642f787ca0f9c3c742ad842a0afa0b1c16302e60034530416382e6058c3898765026e213c02882ac85af065c1f684d682c705cc0b182d706261c3216bc17302c626440b982ad02c60c4c02881370ebd0abe1e7898e825303140ec8128855b05cc40d82ad0626204a156c1730e9e07640628701026e143c3c6819d09ed0a3e1ea828f026e0eba14fc3790d8505261f38148853b0f544e38724850f272c15681a885031b743af81610edd08864ee82b284170fcc0cb83b683d70ea44e5417383d605cc00686c083d705cc0f581630649080609b865883d7058c0b981d9040206741fb83d50a1a13e406584e509b217a40f583190e0a1d4c09b84ef1396201410d84030fd107ae3ad870b107e04dc27788671396203417281ea840305cc0b182010e160c64382420182e6058c10581370402143c18c879084171d6c18c875284031d6c27a879483d7086c3f7406780ce15920b9c163001a09e4189816302e60f5427c84d9062a1894415813709de272c40182150bad058613b8160834308541a8417386261dca0b1c0c503b2263c1e781298252074a029c05305fd04a618480c508f20bfa092c4f9066e0e12091c13713f501a613b821f09a212ec26080b909d601a40e94103843e0bda07ac13700a30f5c49d84ee801b07640288309081a177c00640e3925e1002043c3d3136d014604380510eb6014404380b7862a1d42028c3130bce02dc04381d90e920f5c14d8050816f021c2f381d90c4a1cfc3a4875b043204943b1827701c612ea043c1d9001a058c04380c509ee0f1c4ab4087810e02dc09440e38172048a05bc00d02c6076407a810303b21034511807d0bbe038c07080b681eb03d42f3800d02c6021c0ec80b902e629941ec850d098e1b941ec850d09ca032c18a8957078e17a441440b785e206f405b419f85e207f20b9c38d07ea28bc0b9837481eb0f64207848b03b2131427b81950c1a068c041813106aa0d5c20d80f482c700340ec840d02c60c242ef4163801a179c1c6816307ea219c517837505e205ce019820b0be205020b1c00d02c6021c2f3895507b212ac28f831302e6067c0cb81a10fa2215c3e541a18a3a0c541ca8828833f0c543c7417390221f143c2851a82c7021c094c31309cd048e262838d0bb60d540198470810f021c0ec8103898a0f641c684f706aa) (ReplayFast.packedGroup 6 0xf8e04583e287070c1c4ce41e383c60e0c495441f83be05ba16fc30b05bd10761e183c505ca25021f5c38d05d2269a1e6c4ad0cb1048609082190e950f1e2fd80bb0f750f06023804d116d0ebe0eb81cc872f012c023804d119501be08a830d00dd01d616782d90d61008603a83c100410d861ec808b13110cce153892d0a3901ae13d8290807b17541bc85d080430084035803c85af012c02388c883b70f1c1e6836e8183107c0ef861b03b6184c0eb85f90bda0ccc316836105ae18c41f78299033203021b4c41f05da0ca21b0c2c905960ca431342d783be0ccc31681d703be17e42f6841d05ae0dd2199c1df0c36076c30982990bda075c2fc819907b20d841b441db83be076c0eb85f906660e5c31083190c350e5e2ff85ed072e120c0f283ae872f17b41cb84b0875f11a421a837d8172114a1b4c3eb08650d860ef83370c650cce0ef88490c4d0b5e09889e6829b05340fb422f946607da0e1c22f0d1d05de087831681a7222c1d4409582ee260a047c0d3062d01e60e281c300f21144213401b811e025400d418d85ce0632078c19301e101d6069807485230c1c4be428d808e11c2145c3d713e90a261eb893884ab0c341d7423987b20b5a104c37f06f904ae3f383150fdd04061e983d90ebd00be017812a80f3040403c402d805a0824118400b80162442113c38f08d903061eb843304720ccc06041c987ea29b40c28a16834f0a8c21d418d812a089c15d4117861a045a064c3df019105de49a831682af015406c40d781160ad204bc08b01ad005600a809681470cd4051414d894606b20a3c9e5130504863a08107843e1ce207ec9cf01fa086434e40fd843e273a001c1db000503ce141877881ab0f6449b40bf871e2142051c21f069901be0ef80f280db0e3c1d24061833204dc0e481570ae603540d340438116286415a4041844a0aec1e58a26807f0b0c0d740358b2207d2011c2cf132d000e1c7805a8003028c453828b0006228c0378107112e03f4435806d006a2284011825b017e0004026855a806b00fc44c828b0006228c0378107112e03f4435806d006a081c020842d009a22940c088ab00860d74000824510c1010e083889706d2153a020c0031146010411d403f914e0a2c00188a300de041c44b80fd10d601b401a804b0a1e10b41ae843f007e2284103823d008303f4435806f048a010a001c00300c20102001c107112e144407e886b00de01b400188a8808301bc083889701fa21ac036804106ba22a41488002808301bc083889701fa21ac45483610a9e0102083c1850b2201be44d88a90ad601bc1af856480df05ec4558177112e05d444c806f02f2012c213889f08d60a34083400384aa000a07ec121028e22ac2cc8897115203f44518361028e22ac23188950302061c44c889f031a109a090c1470a4103f60a388ab02f6226c2318895030a06040c388971132227c09080fd06ba05340c6c46b08fe063207ec463112a051c4558187113e03f40c08899009605ec44d8185112e00e403688a7031a11f42238289041a22920a3c147112e108c0c1889e828f146c14988a908c622540a381791135010e036843f008516660bd889a8ad705dc44b456582f622aa2adc8a506ba0832037c06f114d0da61af88a886cf0d9c1b440a3820a03fc44980a3112914860c288aa80e7156c198406f80de01cc290455b88360e92036c07100da148644a846310d5146e211889e851b0a3445340a381462272145c28b114d14461b088a88a1f012c4f64463815e22720a3c07101fe0d7c0a3804b08c5051e0a3812108c705fc44c4001800200242314505932610d227dc77b03d21e9a27bc7c90bfe022c39b4233806608ca273c2d90d35139616787ea89a307940f387748623079c18843b581160ed430643e5861a045407a417387ca05ca267c30b0651132e045860c898f09dc52a42df85be0cc2262c1e5087112e60ab84b886db0f1c1e6836c89730e5448044b5871e142209fc391045604fa0a4c1e502920c5a243c487065112ce0bb836e895b177436043b38766068a08bc1170655123619a89d8807f01bc01f4417882e0ca2244c08b0b9907260cc8157039111b61ef81df08d912061c8835480b70f7c2058307084100a6014805a88f307a40cd81c288eb0b844a344658d9613b4330409b88ca120203cc07901350abe18582ae838b066c0e244718096012445944578c0e0c4c30242438c321842106c20d048503c61c780f088ab0c2c2b5444f8816113a092c3d5024910ae167842a817f00d4256407580ea03e405f4453860e28ea227c3090a11112606283cf039d110e24b8499094a0c5a21ec08b13d110ee18780930b8d10d60cc81c488630894513442b930613fc25e8a2088270e341128a0680d30c24034413d872204f2203c30713650ffe1ec8a7a87fb0fdc0dd840687e70f6451b43f1809210aa01fc25b004600fa1e8c3d7135d0e8620e83a0849b0b8c126434182f22a22111c34104460d4a1e0c45308790da61b483d0876f0a6c15943b183ca24da09ec343027a0d521d7c115055d04a609482cf05b61ee2097c64b03661a4c34181e5025e1db428d876e8753066419e4397810627f21c1c15f03e904be0cc812e86e30f4c52d435782a6145a097c6830d9a0794097433d83ca071219dc9ad02f612ca00ac01508750ce6196882d062a)))) (q (q (q (ReplayFast.packedGroup 6 0x22fa046c031011a28e427785f2811b00c43268671043e035a03cc0310cd100be01886748047022c0ac400f8676003c094401b832e132a007c00f0176006c187802f07be0ef2007c07907f600c405d801b061e00bc011833f072204f40078481044604c404882c9139206da00dc02f02560cfc05d813d027e0a941c88223003600bc095803100f20cfc2408131036a1e0c046877e836f1c744f38770825700c405d8079005e06dc1fd838f0046075c20680c9025602fc01741b787f60e3c01181d7081a03243c1831300d61e02017c33b005d06d61e9840f0916185c22340dd8212020c06e412b87a6070c0f3869b10be1712017c079005e1a7431d84f50ca101e6036833b017604ac0da825500f106d61bf812b04c609741e986451406173a095c37f025615b432d412b86fe04aa0cdc0550116000205dc33b017504ae0188670805f00c4333837f0ce1006e00d824c801f003c115812b04460f741a983cb07920f0c017418d831e26b20abc3150d3504ae1ad8355045625fa01ec3150d6900c619d8030805301740148270806306340188129007a021c35982cf08aa1aa2071c305084100f6071837900621a44094818d033606741fd83d307ca0bb41b4803d082e12ac20784a509fe117c4c1807303c2073c05c812b059e1aac18582df077a04240ab8646833700c40c6812905da038c0cd8393036a0f8433f868f03ca109429184a900e506d61f083d306f21a042628690833700c4071839d07460e3c0ba818902f2066c33f868f0d8e1b2432281e50971066e1e983790d020ec4348418d80620542054c0a90d8105de08c844082a30544359808d0d81038e0f780e282a30a7c18a812a828f0de414f83130d7904ae1bc86b48253082421a82090d39047e24486a6806300c40f7803101c706dc0c8850303fd02a618a86b2813b07b432b4031806202a404e80e307260f840f083d30871038e17383f902a205e41b78147025502761cd8031015205441fc836f03b60f2c0da818d013a0e12036c18f00d902a6018809500eb021c03a86a305a61a9a04ac2ed0736121a01ac415074900c6054819d032a00d41f08393025202ec0e180310592038c08f81e505220c1c04a89ef0106262a054c035072604a405d83df07f200c416480e3023e078420582a306ce02a2095c347025500d609480bb006a05dc1b64035838600c40a8803482ef2184148811e806b0b244c1850709520fe401a80a8806302ec0948031023d04ae1e5834500360ae2094c0bb05c6133c05d411f82560dfc069c2790d8102ee05d8086806b078401a40bb81761a5c167869480e707dc0fa8109031201ca05dc37f05b61aa2017c02f05790256396837f0e5d01e616e837f03f501be16986b2807f2684075402380460f4c0378667007e01e404a811f0252034c05d8698825310b43d6411f80de09b401f40d386fa143205dc3d313e1025601185c480f3260c27f84fd093201e404a81e9038a0df405d80d308a1025617b87ae80f3260c27e85f704da0df422b403f8cce008c04a843f0cf20cac0cd81e907ce0f4c03c84ab091e00fc3ee4079859e01e4242843d0e7501e60cd81e907ce0f4c24784ff035e06b408f8079022b128420740959392199a037c023062204a404a81e3022a01bc3e681770422084c087819b07ce08bc24b849b092200fc3f4422f817202ec22987ee8427066c1f381f7045e254c0a684a506f20b0c10942118c0e0c8415341778c121fd40878210822b260c08a84ff09fa141c24c837d0952071422b80bb0f7605dc3f741e3812a0c440f182c9099d0a9e4a982c30c050846221846308a1078e4c184ff09fa1264108837d038a0f1c18581e284230c2c3d181e3864e0b8c4d040958ee217bc3bb809512520254164830b03c6268418b41e387a6052625584a4812b0254084810f055e1e0a094c023010e11c416882c906220844153832b02520c7416481e303360f9c0fb822f0292254c221814d094a0de414982c3020a02ec24c831b08f213342358426865713943f142a78592180430485fb059e078c0cd83e703ee08bc4a9814d094a0de4109c49900f108461e987a301d6078e08483d3095624dc28f81890a3a0cac1c9814788360e7a08ac7a30bee0d643d640d383d2260c27f84990e7a051c10985170262034c3794023804603c634d83150d2d008e12a80230d3a03c4164811681e31a544c184ff097a265c34b40d382a603c2011c31108da008c0f18211022a034c1648093133e04ae095831306321fa2069c0d101a5084612a802283c7008c12a806f8f5a0c543d5402388da0c44219802300de04563de83150f7101be03787e1062a1f72037c0d109ce034a011c433062211b403781150f6e04a41f3840109fe12f40114115861a034408a847301a7066c1538333012a275c27f850705261264254833d07e2256a037c30d0f7e1d0408a847307ce0a9c0698211124213fc28380b901061264254806f03c61bd2219c46d0f5210cc4e4446d88da0954238c77d02e61dfa236c783062a1dfa1bec1e908d20df40e2446386fa110a1f8c07107e1114654187f0887f10fc300431186221ddc18881e90f4504b6096815a8893089c00644478e7e023439d403180620a4221fc60b059e180a1b0c13706c1008e01187b8886b0de434f4433859e1eaa034c1d9089201a2216c2d30f55) (ReplayFast.packedGroup 6 0x2f2095c047011e012c4668423118d03860678117030205fc00b808f0092011c45c84231169033e20689a904f60134023808f0036045c07088bb00920134023804b11b60c8c2d282f50b6103362c281e50af1023e04780cd071e0124026804b04f623940b583a4819b077c1c7844f011e0ddc11380cf019a0c4c2ca83d70a19033e024804d009616242d2867d0d4e13244cd40cd8092012c23483130b0e266c2bd408f81ce10444d44017802e033a03ac3770286012c0f988548007000c2a9806f85de07f2013c0cd06ed000e001802700de0c4c2d6406f80de0c542ce406f83fa0ba417882c90092013418c8593029212ea013c0030b4a0c642cf40038092011c00183db03fa01bc32c82f105d2167c2c786a7000a023c297896f1296009a037c06f07b601d4002808f02530c54296407583aa001402d807502520c542c9412983fa0b240248047011625bc22c84bf056a26e4178814880eb0c542b4406f80ea01240268047009601bc32c867d0b6214bc522849d093e13ac22e838b12ce25bc2a785af0d4e2574094406f80de036e18a857880df01bc026804b01b62a1c32f40db8092012c147406f94460124026804b051e197c2af81e9033e1134094854e80cf0c542d0400f862a1552001c40b000614d418485750b76003c2c08a45093a13ac4b3806f0b71003e00180670a69000e2ba8049008e0f64001855d081e144c4d8845f096e166c06d812b001d000e0ab80030b35055e0248047136104ae10a804d042d01d61ed81dd000a01d208bc309081626a2086c10d0cb1038e1ea80e2821b12c433e410b89160eca032c33500c903561ec80d513ce103c0c4813109420d5c0b740f185de045a030c06102b216dc07840618d2e055c0b486850b8a05642a1854507fa199c030865102561a54045843d106a120c242810b021a032c252851d03ea0a4c225836102c104ae32881690d0a05641fe866705de0c2c09589a1106904ae0ac82ef0106267c095869882d305640b482ef01e105a60fe815882c30cec34e415980021a82094ca2f02520722018c03110c504d64338a2f039209ac094c20702510106020840e81931b7438080c90269054604581348293086434b4147872a197a09fc13f0e5505163268637026e19c2019c03304620b94119414182f612ca099c3d9081e12844f3813101aa145c0c48153026501860f3866680bb018402e413f8bea022c3c6413d88361452099c38f083d032606486dc82570c6434b4129867e0fd41b98185047629b2093c2e910cd0106254848b0942010208dc69303ca1a0a08cc87705e621b207bc21f076903d61ec898880ff072c03f40dd87aa0372079c6b706321afa071c3d90cb503761eb83d90e95035e04586ae81931c0404585e2817b266413e408787aa021a032c13700c902ee14c83ef0515025619183cc803300640a24093862a1852048c41d0805023e0ee8074811b022c110843c81131c0438482cb0e25021e10f848c810b0f54233408189a213ea03cc3d5091901d62058a1a80e703cc0f482830f4901b620580e280cb0f541a7406192b2019202ec06100ba09a412e82631101018602e806104be095c4474061910a099448e405d80ba018412c825b112101864468261124d017648f891b04ce220a01ec03d0d85002e005805d145221e202ec90b048e21ca020c3a9011e12c2000c00106e100be11f820f056d00a62068448803701241e04015871e0322007c08307050006036833b002a003c1f280150036000400781a701a6003c0d381468037006c00ac33b00ba000400a800f00620fec1e981bf0082021c1648029005e079c0a4807280bb003c0bb801580ea00040078087059200540a840418d1e0de4348402f80c200ba00ac431044a01041a184f101790006007800107ca003c02e80870002104c03c800d006207c41fd8011002a06fc47b83cd002a0b4c1e9840f09520c840fb868880f3003c02e800103ba0c3c15f80930226146407b406f871a0f744a1405d8002006e00783e500e9005601882ac80030d74007801b082628bc09983ab042a08a402e8131002a0504093811b072e00c4000806f00f21b4421586d280df1b7c0b986e080030d24007824500620e04271806f07a601e432f85bf0a72194c02a8985000209d40428089085101e61e989a480df1704326819b0cd1006e03782c9003600bc1f383d30b7a191431a864909e614340cb8337128a0694265842f010618f44cf81690c8101be00d89c9005f00c431b401b8062006c1fd81bf001e00bc164802900c201e432d809500dd01e6018801b07f606fc007802f059200a4030801107a613d432f85bf0a26015422e84b7117a0d2c14282770cae07ac3298307133e024406e80f480c3004401885c10c9a19c409b8055117900be4e4800f011a00ba00dc07900c2003c00d8081012201be27a806f0d81024632c82d30ca9020608c82de8037020432f85d300361ab2040c3d309e62514040865309ea1aa2040c0810b9e10f432d408185b20b24143865902c225a432b407993920186007802f011a0f4c20784a108f613cc269894500620b2404880790b8219343388137066e018449981a306a206a43318153032a085404181d503a60aec2038080812300c432682870ce102361e984f3097e134c0088031011a01e417380290b821934338813700aa)) (q (ReplayFast.packedGroup 6 0x19e184806682d3063400080db02cb054c26341638d0e217c06f40f3871e075c01a80f282c30e3c1a0415f862a03c2035c06b00cd000600086ca811300040444005800200120adc00105fd04fe000813e8013000400440c98002032208dc001023503ce00080f282b3000427640c1800203020abc00109ed055600082d4829f000419641458002202a0a1c0010eb1050600085d4826b0004313412f80021cda096c0010e6104ae000872a825300043a7411d80021b1208bc0010e0104560008712821700043d84109800217e2083c0010d050406000870881e3000435b40eb800217b2074c0010cc1039e000869281cb000430d40e180021aba06fc0010c25036e00086cc81b30dec03040d780020cec10f86ca81a70a8c00d40cf85f6006a066c4530035030e1668060817b0a5403040b7943a006a04fc3d90a1901b610d8060806b00d4036409d806a08d2042c03501d1012e01a8162804b03d401281448093256c0af827e804701c4024401b8096027c011801b0552298c353401b810a018410c82ab0046006c0ee8113037a080c19d822d0326004435d809d11f1027e01180f10035002e0058060810b008c0cf804b8d16195c0258085011f0f64047408580462554336404b8676012c13c883c8097008c2db801a8063065c0f3832e801f0214085800e80370cec35d86570062006c00086bf07fa0bbc336886700961af204cc21d00c1024e01a83bc806300c405b865880630cec069802312aa172c00d83d9081e12a40188795011f012c02640318ab219b200dc01b0d15008e00086be8037006c01186bf0062140408084f28047288c00dc0010d7e07f4177801b016e0cec00d8023011e209c3cb83e30c3d023e154833b101d008e15486a50036067c03081fd059208740498023032e19b200dc2a9033e018432c861d0f2a1a9c00d882480eb01c407f8048806b01d401a407f8002119203ac00103220eec1dc83bf083205d40bc8141039a0f6c1ef818f025d0136255840f0a3e0132025c3d5081e122c255851f091e0fa419a83f30a3a27a40f3832501d613a403b8399058a012a039c0010d8a0c5435b406780020ce202ac0550cb1013628e829303ce065c254848b086e07d40fb8617127e01c407f804c80c719ac02fc3150cdd016e18a85cc80ab0c5432a40038006142a026c0030239012e00180628093000c22540478436041a013c13713d6185a00dc43d0116179200bc24b00c1002606b8660800f0f5c20740058bda015436e4003800200140018540800b002429b8005008e012c00b8109021e152c003845b08ee0cec2a685730a75001e0028049008e001c2a3896f0a75001e00382ef1375005e0028049008e036400b853d08b2251400d81310c2e14ea00dc459128a005c29e8005000e14ec21e87fd0a8e0fac2a64005800a1492004c00900920134025801b06760bd4004804d009629542d3401b8b520c642d0401792aa001a007c3d5081d00262a880090006003c00b8049009615844cd8562802f003c004804d0096291419d8a550af9003e004800f000e0134025849d093e13ac22e89670716153c00d8017026a15f200dc33b0ae1005e00383f500060124023896f002e162c2cb896308ea16ba00bc04900960e441ba8131129d003e0028049009a012c2948533001e0e3c24e84eb12ce0e2c298854f06ea04c44a78526801f00140018049009614a44cd852a801300240eb8007000a009c00784b5060a019c2d8400f83ae003c0038005004e012402384b5060a0c1c29786a713621962007c00502520134025896308b6117c27580168013075c00280030092011c295838f00b6160c4d88562800f001429a80030b1a001c2da896308b613ac22f804d0096005c2dd4007867616e41ea80050a6a012c2ba800713a61572003c5750012166c1ef80070b5a0c14024804b077a0a3c2c04009800a14d40ab8574800f0c642d140058aa6000c2db8007001a150400480050a7e06ec026804b11fe05fc0f2890680130014024804d008e10440f88009001e15dc0f388ed11a621a407280e7009a012c43a857d149215fa007c005001207c402681e510d201240258115133500262c483150b0900160038005001e155a002c00501b619f2002c009000a153c02480470096071c24e847709d6006c2d8896702ca05542d7401b80120c54024804b038e127427584a10b420134025801787120e9c2074009819a0c542118008800b0014004804900960c541f48579053a1612002c01700360d74106805f01be01d4002405f808e012c16b83631182108c0c188c6802f006c00383db008e12540be818102fe005c06182f9025a0fdc1fa809f041a153c02f80730846230c1b188d080e7235446c88b1058e01ca02fc007002e0c2424a816d01ca142200dc007003629040ad401b800e290c14640098092013402585890cfa16c44cd89db070d00161ed80e501ce00142104007811e01fc023804d0096232c003817f11a5001e026807f008e023c003842311bd001e0478047009a01fc067801b030e234c08b895f115e033416382c311ae237400382f10481001e023804d0012001c02f835d06d623140d58099029d01fe0678117011e038403f80470096061c463804b008e0a344af88ad04a20b5c16380cc80ff023c14680470096214c067811707b604ac0f8807f07ee) (ReplayFast.packedGroup 6 0x16e000801500b6022c02a405b80b6172206dc071000d00de01b887080c30184438404b8632012a067c13d0571005e43080ce801b036c006812d002e21ea06dc87d122a04c448c400d90fe050c48b400980120032012c009004900064de8000806700cc00040d780120ab2040c009010103564d480008123024400040d392a20002065c2eb000103264a38000818b0fdc00040c187ea000205fc2e5000102a6004868e81470024343409f8012170a04dc00903e1025600487d281130024327407f80121f5203dc0090d1901e6004869080e70b84000407185e20002037c95d000101b6032822c80d70024344404b80960ca2028c00102e20cec000800705d20142033c8fd10de04c447d406585d2000202cc2ef000100be09e8959005d01265188000808f049c00040438276000200ac653002a0024343808f0cd200fe4aa8000802b0cec3544009800206f4000800900821ad40cf833b0d66036400a4009862a0004021803f00de011c0fe82c900120162021c001007e01bc0fe82c90086012400486a70cde0a640dc80ca80930c54021c001007e067c024804703fa0b242e486a30cd606e433d8149008501661d686a6801300240248047007e047a029c0650d66036435a4051845a03f448640498002044c512806f00920cec01f822d01fa004447c88f1012a2432024c19f0001011e000819f06760004023803f037a07f416486550ca6196c51084c109b227dc32e80d90145011e01f8047024101064fb8000807f0aa4000403792b2240c09789088037219c000400f8f2202a4417400d8b9e1a3c360867100b2196a003c40900010016056805c80030cec000831901e10006002800100820144003807b001d001600380370003001c069800f087600040078455000d0006006800107aa103c22f800701a6013c18f800701a6013c0078053000203ac00d800514d2020c173816c801f057c007811c8037012432c400f801e006c020811a806f00dc113401b800e0c2c029800107aa0b8c01f400f81d2000400d813700da003a00dc007008201ac00081590035014e02080e68093001c18f811480370f54279800702020c6400d4041800e09b4039401b809e034c0d0401580da01e2009c0d302dd003606a8114800f03a400380bf00e60cec004807e800f001c00a80e7000e004c00680c1036614342348445094a06644f3801b0092045a00dc9e70366144c261850d08d211142528199003628840248088803701240804013800e004c02980d702b5004e00380c101c205440628134801b001c006805102b50036006801301cd0036028800701ce06cc085815501b6058a003c0e70366001c094800d022e014408580db0081003600381290676000406080de800f03a414480e7001a070418e80c10366001c255809f0a26103c252846909860ea405c801b0116019c038401b85660edc14b804b0035001e19d8001063a03442578137000e01c625484a1062e256c1d4807101f2062c04d8110801b0cec00080c90676003408340c9818205440078109026e014406440df826e003a03fc07f01e9036e0f2813281af076406d40d5862a0402033c10900ce066402440c181ae0382020c04101bd004e00984db00260e3c04581e50182035206dc40d10ea0032065c2b113ba0432033c4af00ce06a203dc0d3009e0b9c0b6807b0035025e0a08119028623a4179890e80a301ac0c6816100a2004c04b83cf142a02e406580c500020f54207845f062a05142b786888197032c06d811c812f063400083d500a2032c06d84f3097e004c0358097026a03dc353409780a2025c062c31501c9025e00083150d120f54207845f0026043c13d80c50172025c0a2406b819601ac06dc04b0125032e0b080cb033a05a41d740cb81c602e40c6800101b6014400980f301960f54207848b149617f2071c0db02c2063400081d702ca0742065c13f011e055a04ec19707da0532030c90300c22412034c31307990096071850d004a032c327851d0c99019e084808b0215014e1868066801b0034000805100a60b24140400d801a0146206809d031a000406d8337029e014403483d503b205840e783cf024a09cc0b3414182e6244a004c26d0ace01bc004814082e70bcc475416f809e033a054c08f0cb100f605480d9007902a619d80a882db034c02782b882a719cc06c867080c309240304143849e0182098c25300c104be12d8060825b0994030412b846e018200dc2fd00350496180801a818b0c0c00d4069818a006a028c3090035013e183801a80970c1400d40378816006a01ac3d90415000e01b80028027004c05f812f025a07940258393071e0cec1ff804f0036005401a893703120e82027c3190285012e05f812f06760ffc009812d03ca25e421c40158cb20c540a1401381b6063400083ff066e012c27c84eb0026054c00a89e30035005605f804b031a000406d801302a604941ff80eb025e0e3c0eb80350cb2043c0fc4013817e0ffc000851308ba13cc0758337025e0e3c0b081d703a2073405c8195033a04ac1f681e709ae004c00a801b052200d402886590262013c49e401583ae1034189829b0cb20054094404b82c209ec034801b03ae10341c7804b06261962032c6b50c7e1acc032865480bb0174030416b8cb2141433e40f381e601aa028c001036601440b1c1630d4d))) (q (q (ReplayFast.packedGroup 5 0xc04080730009000e04d801d00060084003833b001d001e00380730015003e007806a8043007415786b080070074048806f0d6a0084157882f0f220f541f680030871008605f8004803b0074006c0650009002e017800b0019007604d806506320abc066816d0172020c121816a8037007400480210182006c02180d30592019406e80230056013402a402b80d6028c04c82991442130c0448035066e0c5403f40238042010c00d806501ba00740048023012a009e18a806a804701343aa402180121b1c00e8009003f19740478078803b002433980178086018a004c03f00060e5433a4003828e108c001819707d2002424781af00d60b1400e833507b21182004c01d00060fa40cb83d9066a11bc24289e90106009c03582a100ca05b2001c0170072008400e8335032e0f641cc83e903ce007c1928009094a11bc1628002802f065c1ec8017127e12442794017803a065c0118017014601ac014c099066a030c05d4017803a008c06c8335032e0f641f4806b02560d9426e84e108de10dc14b82a10362013c160801700ca2492011c01d066a065c1ec839507d2108c0d6848f08de008c013c0a3053201aa011c0bf027a01ac18a8005066201fa010c4f5003b0cec1ca86c8801307dc01081f48007065c03581e707320fa4004800306be06b42a4801e800701ac1f481e700120cd40cb83d90732007401c814b003e0c94011840503ea04e408284a509aa121423781a500ee000a011c39900d60fa40f38009003a00e400f8325004204140cb81f7094a12140d283d9066a11bc03b803109aa04e40a58003800608141a6402181f6008a00fc491094e07dc03a81f4803b0cd40cb81e707d202740d680ff0926124426f84a706ca07d401d802280130cd40cb87fd004e120c1af8806800b002409e8049057100060028000803302b4000400b815e0002004c0ab0001001e00080b30035000601f800700e200240058001000e01f405280a1014e02dc04d80d710e2239c470802111dd0026003805900ca0cec004400b800e000403e80a50142029c0208241067603bc005802d012d0006020800700e2007402d80010676006400f802b005203f447c83cd062a014a014c0290136035c01b806080570cec0368006803f0cec20880d102ba0e3c11380d5045a03f4439801f01da011200fc8730822034400f80b5010a233a00cc01d0676001c00c80330055011600f88ce805708f4005401d800e0194000805b00e202c4523833b045a014435380d10056011400e86c1043e238c47888cf11f203ec100805680a302f4028405b800e019419d800101b6002602d800705920054004809907a1) (ReplayFast.packedGroup 3 0x21a005c03f00e219ac025805e800f002c19a8005043e001c14c800c800f0234003809f00d60f9418a807a80170014005800d811e01aa005c005032e00a2003c0090472048a002c00106760014329865b0caa030c08140058caa0154065804a800702a40f386708003011c06380030002019400c80ce8003001c00280010676003409e809300150036032802e8017019401e80690022019a003c0bf027a000c15c80c9018a000404980830122006c01240058026083400280bf04dd0016032805c80070f1403280c8800300fc00680010006026c06b80bf04850006032813d01920f1406080010571000e0018081055e)) (q (ReplayFast.packedGroup 1 0x1b1c01f8001003e19ca001c0030086000403c4003804e01ea000c001000a0f641f48009067600fc00184388003000400a800706920d7401f800b02a6) (ReplayFast.packedGroup 0 0x676001c0018001007e005a000c00507b2000402640078002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15590 : (runProg 6 (evenMask 217) (s15590,get4 s15590 0) p15590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h46 h47 h54 h63 h64 h76 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s15590 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5703 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1655 u128 128),(R (R Z3094 u28 28) u64 64),Z4992⟩,⟨⟨(R u65 Z431 65),(R Z6858 u104 104),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R u38 Z1945 38) u46 46) u54 54),Z3548,(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),Z7659,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2346,Z3860,Z5275⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z2689 u20 20) u56 56),Z4415,Z5446⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5777,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1741,(R (R u126 Z3210 126) u128 128),Z5034⟩,⟨⟨(R u76 Z576 76),Z6893,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u57 Z2095 57),Z3596,(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z7823 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u47 Z2461 47),Z3883,(R (R Z5318 u90 90) u107 107)⟩,⟨(R u121 Z1280 121),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z4607 u107 107) u117 117),(R Z5504 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5819 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R (R Z1816 u67 67) u103 103) u107 107),Z3373,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨Z631,Z6959,Z631,Z631⟩,Z2193,Z3712,(R (R Z5172 u20 20) u84 84)⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 Z2541 121),(R (R Z4139 u20 20) u84 84),(R Z5357 u90 90)⟩,⟨Z1447,(R u121 Z2954 121),(R (R Z4906 u20 20) u84 84),Z5596⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6304,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1834,Z3469,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨⟨Z682,(R Z7128 u28 28),Z682,Z682⟩,Z2280,Z3792,(R Z5213 u107 107)⟩,⟨Z1082,Z2623,(R Z4259 u90 90),(R Z5397 u90 90)⟩,⟨Z1553,(R u63 (R u57 Z3019 57) 63),(R Z4933 u117 117),Z5665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5757 u107 107) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u65 Z1692 65),(R (R Z3123 u116 116) u128 128),Z4996⟩,⟨⟨Z458,Z6865,Z458,Z458⟩,(R u7 Z1981 7),Z3568,(R (R (R Z5118 u20 20) u84 84) u107 107)⟩,⟨⟨Z758,(R (R Z7736 u28 28) u104 104),Z758,Z758⟩,(R u126 Z2384 126),Z3866,(R Z5283 u107 107)⟩,⟨Z1182,(R (R Z2744 u54 54) u61 61),Z4443,Z5467⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5791 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1754,Z3319,Z5042⟩,⟨⟨(R u76 Z582 76),(R Z6899 u116 116),(R u76 Z582 76),(R u76 Z582 76)⟩,(R u121 Z2128 121),Z3619,(R (R Z5151 u20 20) u84 84)⟩,⟨(R u65 Z845 65),(R (R (R Z2501 u104 104) u111 111) u128 128),Z4067,(R (R Z5323 u90 90) u117 117)⟩,⟨(R (R Z1314 u28 28) u30 30),(R u57 Z2936 57),(R Z4635 u117 117),Z5522⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5838,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1822,Z3384,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6975,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,Z2242,Z3738,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩,⟨Z917,Z2560,(R (R (R Z4153 u20 20) u84 84) u107 107),(R Z5375 u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R u121 Z2958 121),(R (R (R Z4912 u20 20) u84 84) u107 107),Z5615⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6577,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1838,Z3498,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨Z692,(R Z7355 u28 28),Z692,Z692⟩,(R u76 Z2284 76),Z3805,Z5220⟩,⟨Z1103,Z2657,(R (R Z4279 u90 90) u107 107),(R (R Z5404 u90 90) u117 117)⟩,⟨(R u63 Z1566 63),(R u63 (R u57 Z3029 57) 63),(R Z4947 u90 90),(R Z5673 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5763,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z1703 65),(R u126 Z3197 126),(R Z5017 u117 117)⟩,⟨⟨Z473,(R Z6879 u116 116),Z473,Z473⟩,(R u47 (R u7 Z1995 7) 47),Z3575,(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R Z780 u12 12),(R (R Z7749 u28 28) u104 104),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u47 Z2402 47),Z3875,(R Z5294 u117 117)⟩,⟨(R u120 (R u87 Z1217 87) 120),(R u126 Z2816 126),(R Z4499 u117 117),(R Z5474 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5798 u107 107) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1761 u102 102),Z3325,Z5049⟩,⟨⟨(R u76 Z590 76),Z6916,(R u76 Z590 76),(R u76 Z590 76)⟩,(R Z2159 u46 46),Z3649,(R (R (R Z5158 u20 20) u84 84) u107 107)⟩,⟨Z864,(R (R Z2506 u104 104) u128 128),Z4099,(R Z5338 u90 90)⟩,⟨(R Z1365 u28 28),(R u57 Z2945 57),(R Z4659 u117 117),Z5549⟩⟩,⟨⟨⟨(R u38 Z263 38),(R Z5858 u117 117),(R u38 Z263 38),(R u38 Z263 38)⟩,Z1826,Z3427,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩,⟨⟨Z652,Z7002,Z652,Z652⟩,Z2247,Z3762,(R Z5198 u90 90)⟩,⟨(R u87 Z961 87),(R Z2585 u54 54),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R Z5382 u90 90) u107 107)⟩,⟨Z1497,(R u121 Z2964 121),(R (R Z4916 u20 20) u84 84),Z5627⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6839 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1870 u104 104) u116 116),Z3521,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨Z700,(R Z7445 u28 28),Z700,Z700⟩,(R u76 Z2288 76),Z3830,(R Z5249 u107 107)⟩,⟨Z1126,(R Z2662 u116 116),(R Z4291 u90 90),Z5419⟩,⟨(R (R Z1602 u79 79) u127 127),(R u57 Z3033 57),Z4956,Z5681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5770 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u38 Z1723 38),(R u126 Z3206 126),(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R Z514 u12 12),Z6889,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u57 Z2086 57),Z3591,(R (R Z5130 u20 20) u84 84)⟩,⟨⟨(R u76 Z803 76),(R Z7787 u104 104),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u63 (R u47 Z2413 47) 63),Z3879,Z5301⟩,⟨(R u57 Z1242 57),(R u63 Z2842 63),(R Z4575 u117 117),Z5486⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5805 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1788,Z3341,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z599,Z6931,Z599,Z599⟩,Z2185,Z3679,(R (R Z5165 u20 20) u84 84)⟩,⟨Z884,(R u57 Z2518 57),(R (R (R Z4125 u20 20) u84 84) u90 90),(R Z5353 u90 90)⟩,⟨Z1427,(R u121 Z2949 121),Z4687,(R Z5589 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z6248,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1830,Z3454,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z7021,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z2254,Z3780,(R Z5202 u90 90)⟩,⟨(R Z1044 u23 23),Z2611,Z4233,(R (R Z5388 u90 90) u107 107)⟩,⟨(R u126 Z1536 126),(R u62 (R u57 Z2972 57) 62),Z4927,Z5641⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z6843 u28 28) u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z3533,(R (R Z5103 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z7523 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2339,Z3840,Z5270⟩,⟨(R u87 (R u71 Z1163 71) 87),Z2668,(R Z4387 u107 107),(R Z5434 u107 107)⟩,⟨(R (R Z1630 u30 30) u64 64),(R u121 Z3059 121),Z4977,(R Z5689 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5753 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1658 u128 128),(R (R Z3118 u116 116) u128 128),(R Z4993 u107 107)⟩,⟨⟨Z440,Z6859,Z440,Z440⟩,(R (R (R u38 Z1948 38) u46 46) u54 54),Z3563,(R (R Z5113 u20 20) u84 84)⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R Z7733 u28 28),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,(R Z2347 u111 111),Z3861,(R Z5277 u107 107)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z2740 u54 54) u61 61),Z4431,Z5447⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5784 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1746,(R u63 (R u47 Z3231 47) 63),Z5036⟩,⟨⟨(R u76 Z578 76),Z6894,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u121 Z2115 121),Z3614,(R (R (R Z5148 u20 20) u84 84) u107 107)⟩,⟨⟨(R u1 Z825 1),(R (R Z7825 u104 104) u116 116),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u47 Z2463 47),Z3886,(R Z5319 u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z4615 u107 107),Z5509⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5821,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R (R (R Z1817 u67 67) u103 103) u107 107),Z3375,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨Z632,Z6962,Z632,Z632⟩,(R u47 Z2196 47),Z3713,(R (R Z5173 u20 20) u84 84)⟩,⟨(R (R Z912 u84 84) u90 90),(R u121 Z2542 121),(R (R Z4141 u20 20) u84 84),(R Z5361 u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u121 Z2955 121),(R (R Z4908 u20 20) u84 84),(R Z5608 u107 107)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z6468,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,Z1835,Z3470,(R (R Z5088 u20 20) u84 84)⟩,⟨⟨Z685,(R Z7249 u28 28),Z685,Z685⟩,(R u76 Z2281 76),Z3794,Z5215⟩,⟨(R (R Z1100 u30 30) u54 54),Z2632,(R Z4263 u90 90),(R (R Z5399 u90 90) u117 117)⟩,⟨Z1554,(R u57 Z3020 57),Z4935,Z5666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5759 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z1694 65),(R u126 (R u121 Z3156 121) 126),Z5000⟩,⟨⟨Z459,(R Z6867 u116 116),Z459,Z459⟩,(R u47 (R u7 Z1986 7) 47),Z3570,(R (R Z5119 u20 20) u84 84)⟩,⟨⟨Z761,(R Z7741 u28 28),Z761,Z761⟩,(R u126 Z2386 126),Z3868,Z5285⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),(R Z2745 u61 61),Z4447,(R Z5469 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5792 u107 107) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1758,Z3320,(R Z5043 u117 117)⟩,⟨⟨(R u76 Z584 76),Z6900,(R u76 Z584 76),(R u76 Z584 76)⟩,Z2136,Z3620,(R (R Z5152 u20 20) u84 84)⟩,⟨(R u65 Z847 65),(R (R Z2503 u111 111) u128 128),Z4071,(R Z5325 u90 90)⟩,⟨Z1358,(R u57 Z2939 57),Z4641,(R Z5523 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5839 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1823,Z3385,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z6976,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,Z2243,Z3739,(R (R Z5181 u20 20) u84 84)⟩,⟨Z932,Z2576,(R (R Z4163 u20 20) u84 84),(R Z5376 u90 90)⟩,⟨Z1485,(R u121 Z2961 121),(R (R Z4913 u20 20) u84 84),(R Z5617 u107 107)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6713,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1846,Z3501,(R (R (R Z5093 u20 20) u84 84) u107 107)⟩,⟨⟨Z693,(R (R Z7357 u28 28) u104 104),Z693,Z693⟩,Z2285,Z3806,Z5241⟩,⟨Z1105,Z2658,(R Z4283 u90 90),(R Z5406 u90 90)⟩,⟨Z1580,(R u63 (R u57 Z3030 57) 63),(R (R Z4948 u90 90) u117 117),(R Z5674 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5766,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z1704 65),(R u126 Z3198 126),Z5019⟩,⟨⟨(R u76 Z479 76),Z6884,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u47 (R u7 Z1997 7) 47),Z3577,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R u76 Z796 76),(R (R Z7754 u28 28) u104 104),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u63 (R u47 Z2404 47) 63),Z3876,Z5296⟩,⟨(R u120 Z1223 120),Z2825,(R Z4555 u107 107),(R (R Z5477 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5800 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1763 u102 102),Z3326,(R Z5052 u117 117)⟩,⟨⟨(R u76 Z591 76),Z6920,(R u76 Z591 76),(R u76 Z591 76)⟩,(R Z2161 u46 46),Z3674,(R (R (R Z5159 u20 20) u84 84) u107 107)⟩,⟨Z869,Z2507,(R Z4107 u117 117),(R Z5346 u90 90)⟩,⟨Z1389,(R u57 Z2946 57),Z4665,(R Z5557 u107 107)⟩⟩,⟨⟨⟨(R u38 Z265 38),Z6056,(R u38 Z265 38),(R u38 Z265 38)⟩,Z1827,Z3443,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩,⟨⟨Z653,Z7003,Z653,Z653⟩,Z2248,Z3763,(R (R Z5199 u90 90) u107 107)⟩,⟨Z1023,(R Z2607 u116 116),(R (R Z4183 u20 20) u84 84),(R (R Z5383 u90 90) u107 107)⟩,⟨Z1498,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4917 u20 20) u84 84) u117 117),Z5632⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z6840 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1871,Z3524,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨Z701,(R Z7456 u104 104),Z701,Z701⟩,(R u47 Z2310 47),Z3833,Z5250⟩,⟨Z1127,(R Z2663 u116 116),(R (R Z4299 u90 90) u117 117),(R Z5422 u107 107)⟩,⟨Z1614,(R u57 Z3034 57),Z4960,Z5685⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5772,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u38 Z1724 38),(R u126 Z3207 126),(R Z5027 u107 107)⟩,⟨⟨(R Z515 u12 12),Z6890,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u57 Z2089 57),Z3593,(R (R Z5131 u20 20) u84 84)⟩,⟨⟨Z811,(R Z7808 u104 104),Z811,Z811⟩,(R u47 Z2423 47),Z3880,(R Z5308 u117 117)⟩,⟨(R u57 Z1248 57),(R u120 (R u87 Z2858 87) 120),Z4583,Z5488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5812 u107 107) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1813 u67 67) u103 103) u107 107),Z3351,(R (R Z5061 u20 20) u84 84)⟩,⟨⟨Z609,Z6940,Z609,Z609⟩,Z2186,Z3707,(R (R Z5166 u20 20) u84 84)⟩,⟨(R Z885 u20 20),(R u57 Z2524 57),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z5354 u90 90) u107 107)⟩,⟨(R u76 Z1430 76),(R u121 Z2951 121),(R Z4715 u117 117),Z5590⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z6268,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1831,Z3455,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z7022 u104 104),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2256,Z3782,(R (R Z5204 u90 90) u117 117)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z2612 u116 116),(R Z4239 u117 117),(R Z5390 u90 90)⟩,⟨(R u126 Z1541 126),(R u126 (R u121 Z2992 121) 126),(R Z4928 u107 107),(R Z5648 u117 117)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z6849,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z3534,(R (R (R Z5106 u20 20) u84 84) u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z7550 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z2342 u111 111),Z3854,Z5271⟩,⟨(R u87 (R u71 Z1165 71) 87),Z2669,Z4391,Z5436⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3071,Z4979,Z5691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5754 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u1 Z1668 1),(R (R Z3119 u116 116) u128 128),Z4994⟩,⟨⟨Z447,(R Z6861 u116 116),Z447,Z447⟩,(R (R (R u38 Z1949 38) u46 46) u54 54),Z3564,(R (R Z5115 u20 20) u84 84)⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z7734 u28 28),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,(R u126 Z2377 126),Z3863,(R Z5278 u107 107)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z2741 u54 54) u61 61),(R Z4435 u107 107),Z5465⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5789 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1752,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5038 u117 117)⟩,⟨⟨(R u76 Z579 76),Z6895,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u121 Z2117 121),Z3615,(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z7828 u116 116),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2472,(R (R Z4051 u20 20) u84 84),(R Z5320 u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z4623,(R Z5512 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z5830,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,Z1818,Z3378,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z635,Z6965,Z635,Z635⟩,(R u47 Z2202 47),Z3715,(R (R Z5176 u20 20) u84 84)⟩,⟨(R (R Z914 u84 84) u90 90),(R u121 Z2547 121),(R (R Z4143 u20 20) u84 84),(R (R Z5373 u90 90) u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R u121 Z2956 121),(R (R Z4909 u20 20) u84 84),Z5609⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6472,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1836,Z3472,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨Z686,Z7337,Z686,Z686⟩,Z2282,Z3801,Z5216⟩,⟨(R (R Z1101 u30 30) u54 54),Z2637,(R Z4267 u90 90),(R Z5401 u90 90)⟩,⟨(R u63 Z1557 63),(R u57 Z3021 57),(R Z4937 u90 90),Z5670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5761,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u65 Z1698 65),(R u126 (R u121 Z3157 121) 126),Z5015⟩,⟨⟨Z460,(R Z6874 u104 104),Z460,Z460⟩,(R u7 Z1987 7),Z3572,(R (R Z5120 u20 20) u84 84)⟩,⟨⟨Z772,(R (R Z7743 u28 28) u104 104),Z772,Z772⟩,(R u126 Z2390 126),Z3873,Z5290⟩,⟨(R (R (R Z1207 u20 20) u23 23) u56 56),(R u126 (R u120 Z2809 120) 126),Z4463,Z5471⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5794 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1759 u102 102),Z3322,Z5045⟩,⟨⟨(R u76 Z586 76),Z6905,(R u76 Z586 76),(R u76 Z586 76)⟩,Z2151,Z3642,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩,⟨(R u65 Z854 65),(R (R (R Z2504 u104 104) u111 111) u128 128),(R Z4087 u107 107),(R Z5328 u90 90)⟩,⟨(R Z1363 u28 28),(R u57 Z2940 57),Z4643,Z5525⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5841,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1824,Z3388,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z6981,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z2244,Z3753,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z2581 u54 54),(R (R Z4167 u20 20) u84 84),(R (R Z5378 u90 90) u117 117)⟩,⟨Z1495,(R u121 Z2962 121),(R (R Z4914 u20 20) u84 84),(R Z5618 u107 107)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6769 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1865 u104 104) u116 116),Z3503,(R (R Z5094 u20 20) u84 84)⟩,⟨⟨Z696,Z7364,Z696,Z696⟩,(R u76 Z2286 76),Z3808,(R Z5243 u117 117)⟩,⟨Z1112,(R Z2660 u116 116),(R Z4287 u90 90),(R Z5410 u90 90)⟩,⟨(R u87 Z1581 87),(R u63 (R u57 Z3031 57) 63),(R Z4950 u90 90),(R Z5678 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5768,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1712,(R u126 Z3204 126),(R Z5021 u107 107)⟩,⟨⟨(R u76 Z481 76),Z6886,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u38 Z2041 38),Z3579,(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R u76 Z797 76),(R Z7777 u104 104),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u63 (R u47 Z2407 47) 63),Z3877,Z5298⟩,⟨Z1235,(R u63 Z2836 63),Z4559,Z5481⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5802 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1764 u102 102),Z3333,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨(R u76 Z593 76),Z6923,(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z2162 u46 46),Z3675,(R (R (R Z5160 u20 20) u84 84) u107 107)⟩,⟨Z873,(R u57 Z2509 57),Z4115,(R (R Z5348 u90 90) u117 117)⟩,⟨Z1393,(R u57 Z2947 57),Z4667,Z5570⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6188,(R u38 Z267 38),(R u38 Z267 38)⟩,Z1828,Z3445,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107)⟩,⟨⟨Z657,Z7008,Z657,Z657⟩,Z2250,Z3776,(R Z5200 u90 90)⟩,⟨Z1030,(R Z2608 u116 116),(R Z4219 u107 107),(R (R Z5384 u90 90) u107 107)⟩,⟨(R u126 Z1530 126),(R u62 (R u57 Z2970 57) 62),(R (R Z4919 u20 20) u84 84),(R Z5634 u117 117)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6841 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u38 Z1877 38),Z3527,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩,⟨⟨Z703,Z7457,Z703,Z703⟩,(R (R Z2320 u46 46) u61 61),Z3835,Z5252⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z2664 u116 116),(R Z4307 u90 90),Z5424⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3046 121),Z4964,Z5687⟩⟩⟩,⟨⟨⟨⟨Z35,Z5774,Z35,Z35⟩,Z1726,(R u126 Z3208 126),Z5029⟩,⟨⟨(R u76 Z522 76),(R Z6891 u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u57 Z2091 57),Z3594,(R (R Z5132 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z7810 u104 104) u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2454,Z3881,(R Z5315 u90 90)⟩,⟨(R u121 Z1274 121),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z4591 u107 107),(R Z5490 u117 117)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5817,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R Z1814 u67 67) u103 103),Z3352,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z620,(R Z6949 u28 28),Z620,Z620⟩,Z2187,Z3708,(R (R Z5167 u20 20) u84 84)⟩,⟨Z897,(R u57 Z2525 57),(R (R Z4131 u20 20) u84 84),(R Z5355 u90 90)⟩,⟨(R u76 Z1439 76),(R u121 Z2952 121),(R (R Z4904 u20 20) u84 84),Z5591⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6272,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1832,Z3456,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z7023,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z2259,Z3786,(R Z5206 u90 90)⟩,⟨Z1076,Z2613,Z4247,(R Z5392 u90 90)⟩,⟨(R u126 Z1542 126),(R u126 (R u121 Z2996 121) 126),Z4931,(R Z5663 u107 107)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z6851 u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),Z3545,(R (R Z5108 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z7562 u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z2344 u111 111),Z3858,Z5272⟩,⟨(R u87 (R u71 Z1167 71) 87),Z2674,Z4399,Z5444⟩,⟨Z1637,(R Z3092 u64 64),Z4985,(R Z5694 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5755 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u65 Z1689 65),(R Z3120 u128 128),Z4995⟩,⟨⟨Z450,(R Z6864 u104 104),Z450,Z450⟩,(R (R (R u38 Z1950 38) u46 46) u54 54),Z3566,(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R Z7735 u28 28),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,(R u126 Z2380 126),Z3864,(R (R Z5281 u107 107) u117 117)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z2743 u54 54) u61 61),Z4439,Z5466⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5790 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1753,Z3318,Z5040⟩,⟨⟨(R u76 Z581 76),(R Z6896 u104 104),(R u76 Z581 76),(R u76 Z581 76)⟩,(R u121 Z2119 121),Z3616,(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z7844 u104 104) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2480 u46 46) u64 64),(R Z4059 u90 90),(R Z5321 u90 90)⟩,⟨(R Z1312 u28 28),(R u57 Z2935 57),Z4627,Z5514⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5833 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1819,Z3382,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z644,Z6973,Z644,Z644⟩,(R u47 Z2207 47),Z3733,(R (R Z5178 u20 20) u84 84)⟩,⟨(R (R Z916 u84 84) u90 90),(R u121 Z2548 121),(R (R Z4151 u20 20) u84 84),(R Z5374 u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),(R u121 Z2957 121),(R (R Z4911 u20 20) u84 84),Z5611⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6476 u104 104),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1837,Z3491,(R (R Z5090 u20 20) u84 84)⟩,⟨⟨Z687,(R Z7353 u28 28),Z687,Z687⟩,(R u76 Z2283 76),Z3803,Z5217⟩,⟨(R (R Z1102 u30 30) u54 54),Z2652,(R Z4275 u90 90),(R Z5403 u90 90)⟩,⟨(R u63 Z1560 63),(R u57 Z3022 57),(R Z4946 u90 90),(R Z5672 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5762,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z1700 65),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z5016⟩,⟨⟨(R u76 Z470 76),(R (R Z6876 u104 104) u116 116),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u47 (R u7 Z1992 7) 47),Z3574,(R (R Z5121 u20 20) u84 84)⟩,⟨⟨Z774,(R Z7748 u28 28),Z774,Z774⟩,(R u126 Z2393 126),Z3874,Z5292⟩,⟨(R u120 (R u87 Z1212 87) 120),(R u126 (R u120 Z2813 120) 126),Z4487,(R Z5473 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5796 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1760 u102 102),Z3323,(R Z5047 u117 117)⟩,⟨⟨(R u76 Z589 76),Z6911,(R u76 Z589 76),(R u76 Z589 76)⟩,(R Z2157 u46 46),Z3645,(R (R Z5155 u20 20) u84 84)⟩,⟨(R u65 Z856 65),(R (R (R Z2505 u104 104) u111 111) u128 128),Z4095,(R Z5334 u90 90)⟩,⟨(R Z1364 u28 28),(R u57 Z2941 57),Z4651,Z5526⟩⟩,⟨⟨⟨Z247,(R Z5848 u117 117),Z247,Z247⟩,Z1825,Z3425,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z6993 u28 28),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z2245,Z3756,(R Z5195 u90 90)⟩,⟨(R Z943 u23 23),(R Z2582 u54 54),(R (R Z4171 u20 20) u84 84),(R Z5380 u90 90)⟩,⟨Z1496,(R u121 Z2963 121),(R (R Z4915 u20 20) u84 84),Z5625⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6804 u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1869 u104 104) u116 116),Z3505,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨Z699,(R Z7444 u28 28),Z699,Z699⟩,(R u76 Z2287 76),Z3823,Z5245⟩,⟨Z1124,(R Z2661 u116 116),(R Z4289 u90 90),(R (R Z5413 u90 90) u117 117)⟩,⟨(R u87 Z1584 87),(R u57 Z3032 57),Z4954,Z5680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5769,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u38 Z1717 38),(R u126 Z3205 126),(R Z5023 u107 107)⟩,⟨⟨(R Z491 u90 90),Z6888,(R Z491 u90 90),(R Z491 u90 90)⟩,Z2083,Z3589,(R (R (R Z5129 u20 20) u84 84) u107 107)⟩,⟨⟨Z800,Z7778,Z800,Z800⟩,(R u63 (R u47 Z2411 47) 63),Z3878,(R Z5299 u117 117)⟩,⟨(R u57 Z1239 57),(R u63 Z2839 63),Z4567,Z5482⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5803 u107 107) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1773,Z3339,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u76 Z595 76),Z6926,(R u76 Z595 76),(R u76 Z595 76)⟩,Z2183,Z3677,(R (R (R Z5163 u20 20) u84 84) u107 107)⟩,⟨Z882,(R u57 Z2512 57),(R (R Z4123 u20 20) u84 84),(R Z5350 u90 90)⟩,⟨(R u76 Z1426 76),(R (R u57 Z2948 57) u61 61),(R Z4679 u117 117),Z5588⟩⟩,⟨⟨⟨Z268,Z6244,Z268,Z268⟩,Z1829,Z3446,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7016,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z2253,Z3778,(R Z5201 u90 90)⟩,⟨Z1032,(R Z2610 u116 116),Z4227,(R (R (R Z5386 u90 90) u107 107) u117 117)⟩,⟨(R u126 Z1535 126),(R u62 (R u57 Z2971 57) 62),(R Z4921 u90 90),(R Z5639 u117 117)⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z6842 u28 28),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u38 Z1879 38),Z3531,(R (R Z5102 u20 20) u84 84)⟩,⟨⟨Z704,(R Z7522 u28 28),Z704,Z704⟩,Z2330,Z3837,(R Z5268 u107 107)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z2665,Z4315,Z5431⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3048 121),Z4967,Z5688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5775 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u38 Z1729 38),(R u126 Z3209 126),Z5030⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z6892,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,(R u57 Z2093 57),Z3595,(R (R Z5133 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z7813 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u47 Z2459 47),Z3882,(R Z5317 u90 90)⟩,⟨(R u121 Z1279 121),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z4595 u107 107),Z5492⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5818,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R Z1815 u67 67) u107 107),Z3353,(R (R (R Z5064 u20 20) u84 84) u107 107)⟩,⟨⟨Z621,Z6955,Z621,Z621⟩,Z2188,Z3710,(R (R Z5170 u20 20) u84 84)⟩,⟨Z909,(R u121 Z2535 121),(R (R Z4135 u20 20) u84 84),(R Z5356 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u121 Z2953 121),(R (R (R Z4905 u20 20) u84 84) u90 90),Z5592⟩⟩,⟨⟨⟨(R u7 Z308 7),Z6292,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1833,Z3458,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩,⟨⟨Z680,Z7026,Z680,Z680⟩,Z2279,Z3789,Z5212⟩,⟨Z1077,Z2620,(R Z4255 u90 90),(R Z5395 u90 90)⟩,⟨(R u126 Z1546 126),(R u126 (R u121 Z2997 121) 126),Z4932,Z5664⟩⟩,⟨⟨⟨(R u65 Z430 65),Z6852,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3547,(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z7646 u28 28),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,(R Z2345 u111 111),Z3859,(R Z5273 u117 117)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z2680,(R Z4407 u117 117),(R Z5445 u107 107)⟩,⟨(R Z1654 u128 128),(R (R Z3093 u28 28) u64 64),Z4989,Z5696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15590 ok15590)
