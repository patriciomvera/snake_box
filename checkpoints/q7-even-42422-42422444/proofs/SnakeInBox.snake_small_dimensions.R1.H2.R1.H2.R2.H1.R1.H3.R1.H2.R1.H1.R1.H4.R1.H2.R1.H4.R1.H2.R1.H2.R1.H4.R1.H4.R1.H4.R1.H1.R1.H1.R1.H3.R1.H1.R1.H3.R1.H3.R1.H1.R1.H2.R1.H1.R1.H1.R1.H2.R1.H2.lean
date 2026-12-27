import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s22076 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150503893848021368884) (lf 155653) (lf 155653)) (node (lf 3288719403) (lf 134700241027094) (lf 3288719403) (lf 3288719403)) (node (lf 66526426767385) (lf 936842186887659562) (lf 66526426767385) (lf 66526426767385)) (lf 3277145)) (node (node (lf 7527046286980976582794) (lf 9150666024534118629430) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 2040001) (lf 134705073340452) (lf 2040001) (lf 2040001)) (lf 1892579) (lf 131948912001035)) (node (node (lf 84022336846697872777953286) (lf 8412724213885960978504) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412634141899923931268) (lf 1130534361910591562) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 974931) (lf 954846689523875864)) (node (node (lf 12819095707) (lf 137999044263944) (lf 12819095707) (lf 12819095707)) (node (lf 16040730831) (lf 855760900920426508) (lf 16040730831) (lf 16040730831)) (lf 3252619) (lf 9150666010240467468316))) (node (node (node (lf 1597579) (lf 9150611980239078457396) (lf 1597579) (lf 1597579)) (node (lf 62126769446957) (lf 1103512760656707606) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126021967331803290) (lf 999903577189843006) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 819740903416971292)) (node (node (lf 1695903) (lf 1026940568519524410) (lf 1695903) (lf 1695903)) (node (lf 4362592303) (lf 16845045798) (lf 4362592303) (lf 4362592303)) (lf 16711983305) (lf 1035944469373550603)) (node (node (lf 48929945346057) (lf 8855464088253328293964) (lf 48929945346057) (lf 48929945346057)) (node (lf 14027399365) (lf 82465788182536) (lf 14027399365) (lf 14027399365)) (lf 1859795) (lf 8265042148516679974936)) (node (node (lf 1335331) (lf 134704133701640) (lf 1335331) (lf 1335331)) (node (lf 12396716473473078771784) (lf 7453250299084138692628) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 3162383) (lf 8855301941074556616748))) (node (node (node (lf 13221601413) (lf 8486367065097252634678) (lf 13221601413) (lf 13221601413)) (node (lf 12282388627) (lf 1130525562596212762) (lf 12282388627) (lf 12282388627)) (lf 53332689952801) (lf 94561892663307)) (node (node (lf 12013723795) (lf 8412616123096857378880) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 1103512761998884906) (lf 1597507) (lf 1597507)) (lf 16175177901) (lf 131948912394251)) (node (node (lf 711654513434574986) (lf 8855473099850629562452) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 44535388921925) (lf 1071961172301299720) (lf 44535388921925) (lf 44535388921925)) (lf 2023607) (lf 9150593950447406153752)) (node (node (lf 10773348927599370608644) (lf 137998104838156) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1794259) (lf 8781587010278994346006) (lf 1794259) (lf 1794259)) (lf 3211553) (lf 9150593961442522431532))) (node (node (node (lf 1400971) (lf 8855392018564662329398) (lf 1400971) (lf 1400971)) (node (lf 12819292311) (lf 16845045792) (lf 12819292311) (lf 12819292311)) (lf 15504023779) (lf 1116991671687872519)) (node (node (lf 117110136283283) (lf 8855473088855513284672) (lf 117110136283283) (lf 117110136283283)) (node (lf 55531042054213) (lf 1130517868430622782) (lf 55531042054213) (lf 55531042054213)) (lf 7449927727) (lf 8043591147639215128600)) (node (node (lf 10537353364) (lf 9150621011627589025888) (lf 10537353364) (lf 10537353364)) (node (lf 130305886822541) (lf 8781316788803793485836) (lf 130305886822541) (lf 130305886822541)) (lf 7449862207) (lf 981870486714007580)) (node (node (lf 95668988559498) (lf 137998641709076) (lf 95668988559498) (lf 95668988559498)) (node (lf 134154714382484) (lf 1071964470836232224) (lf 134154714382484) (lf 134154714382484)) (lf 3309867) (lf 8043645206227906461748)))) (node (node (node (node (lf 286731) (lf 954862084163272756) (lf 286731) (lf 286731)) (node (lf 3154468903) (lf 1130496975025029142) (lf 3154468903) (lf 3154468903)) (node (lf 52232909905995) (lf 936856480001851440) (lf 52232909905995) (lf 52232909905995)) (lf 3285391)) (node (node (lf 385055) (lf 1026926274868150330) (lf 385055) (lf 385055)) (node (lf 34638576115755) (lf 134701583253542) (lf 34638576115755) (lf 34638576115755)) (lf 16577847527) (lf 954868679756480523)) (node (node (lf 10256632915856606773254) (lf 9150611991234194735176) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1892553) (lf 1130534362313244752) (lf 1892553) (lf 1892553)) (lf 679987) (lf 83569997725720)) (node (node (lf 14966841503) (lf 16441982984) (lf 14966841503) (lf 14966841503)) (node (lf 1827023) (lf 8781559983183671934988) (lf 1827023) (lf 1827023)) (lf 3318163) (lf 810742498040643628))) (node (node (node (lf 873787397950750852) (lf 1080962874132480052) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1369155863667154990) (lf 137999044345882) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6510338139) (lf 936859779073704010) (lf 6510338139) (lf 6510338139)) (lf 864776899690758172)) (node (node (lf 13959831692) (lf 1117012562409111610) (lf 13959831692) (lf 13959831692)) (node (lf 864796144030826654) (lf 138004682096678) (lf 864796144030826654) (lf 864796144030826654)) (lf 2040049) (lf 119853881704459)) (node (node (lf 48930482233353) (lf 981901274113589332) (lf 48930482233353) (lf 48930482233353)) (node (lf 58829979607107) (lf 84664811470856) (lf 58829979607107) (lf 58829979607107)) (lf 2007269) (lf 8855337958876459368472)) (node (node (lf 2886000675) (lf 134705073340424) (lf 2886000675) (lf 2886000675)) (node (lf 132506252353737) (lf 7231979442191768993812) (lf 132506252353737) (lf 132506252353737)) (lf 3293455) (lf 8486403088396713525292))) (node (node (node (lf 188423) (lf 7822320307239519846454) (lf 188423) (lf 188423)) (node (lf 3557179412) (lf 16441983008) (lf 3557179412) (lf 3557179412)) (lf 53332220182560) (lf 1035922479140667403)) (node (node (lf 29139004465171) (lf 8265096213702441074752) (lf 29139004465171) (lf 29139004465171)) (node (lf 1614019) (lf 138002265882672) (lf 1614019) (lf 1614019)) (lf 1080994217999302828) (lf 1117024658312331376)) (node (node (lf 981871590588432522) (lf 9150666041026793046100) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 360330306353922060) (lf 5682263784414951669772) (lf 360330306353922060) (lf 360330306353922060)) (lf 991320) (lf 9150620972045170425880)) (node (node (lf 10847144912193109417990) (lf 1130507969470382092) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698569875) (lf 855768595756744730) (lf 14698569875) (lf 14698569875)) (lf 3195173) (lf 9150666019036560490540))) (node (node (node (lf 9887652997285959254020) (lf 8486484158687564480566) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16711606453) (lf 138004682096672) (lf 16711606453) (lf 16711606453)) (lf 15504007331) (lf 100064886734902)) (node (node (lf 99516339626117) (lf 9150666030031676768320) (lf 99516339626117) (lf 99516339626117)) (node (lf 117111747289283) (lf 1130534361105285182) (lf 117111747289283) (lf 117111747289283)) (lf 131957436039342) (lf 9150395792063801491480)) (node (node (lf 1302559) (lf 1117018059967381604) (lf 1302559) (lf 1302559)) (node (lf 1062962225558880396) (lf 6272586616372495335436) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7382745150) (lf 8265042150715703230492)) (node (node (lf 24741897609229) (lf 1130507970007253012) (lf 24741897609229) (lf 24741897609229)) (node (lf 1826967) (lf 1071961172301299748) (lf 1826967) (lf 1826967)) (lf 3260721) (lf 8855301945472603127860)))) (node (node (node (node (lf 548899) (lf 8855419039062914973748) (lf 548899) (lf 548899)) (node (lf 7449468967) (lf 1103489670912180246) (lf 7449468967) (lf 7449468967)) (node (lf 51683154083914) (lf 130849266401328) (lf 51683154083914) (lf 51683154083914)) (lf 702645114081869848)) (node (node (lf 1187979) (lf 1026930672914726970) (lf 1187979) (lf 1187979)) (node (lf 34088820293658) (lf 134702925594662) (lf 34088820293658) (lf 34088820293658)) (lf 1892581) (lf 1035933474257109003)) (node (node (lf 12282224791) (lf 9150666034429723279432) (lf 12282224791) (lf 12282224791)) (node (lf 48933703852101) (lf 138004682096728) (lf 48933703852101) (lf 48933703852101)) (lf 2007251) (lf 7822284261949826400280)) (node (node (lf 53328528777241) (lf 16442064904) (lf 53328528777241) (lf 53328528777241)) (node (lf 62128917192783) (lf 675621313871790100) (lf 62128917192783) (lf 62128917192783)) (lf 3260681) (lf 864785690750566444))) (node (node (node (lf 2483101701) (lf 981884780365168694) (lf 2483101701) (lf 2483101701)) (node (lf 3557187619) (lf 137999044444186) (lf 3557187619) (lf 3557187619)) (lf 15101321435) (lf 1008892084880637963)) (node (node (lf 3422724115) (lf 1117018059967332410) (lf 3422724115) (lf 3422724115)) (node (lf 864796144030826654) (lf 1130511270018580522) (lf 864796144030826654) (lf 864796144030826654)) (lf 61030076604459) (lf 1080987063388209163)) (node (node (lf 50031738724379) (lf 8486511196778003169364) (lf 50031738724379) (lf 50031738724379)) (node (lf 113813212455107) (lf 130849265942536) (lf 113813212455107) (lf 113813212455107)) (lf 8121147495) (lf 9150503878454858579992)) (node (node (lf 6644129827) (lf 1103463281961631756) (lf 6644129827) (lf 6644129827)) (node (lf 8855446076609906966672) (lf 82469277925398) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227927) (lf 8412670155297269645356))) (node (node (node (lf 1188989884648439812) (lf 9150485880549023481910) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134152566751380) (lf 16442064928) (lf 134152566751380) (lf 134152566751380)) (lf 17181712606) (lf 1116987274916986924)) (node (node (lf 46732801155093) (lf 8265123235300205346880) (lf 46732801155093) (lf 46732801155093)) (node (lf 1663171) (lf 16845045808) (lf 1663171) (lf 1663171)) (lf 62129856929871) (lf 8043555118842196099096)) (node (node (lf 15944730714125) (lf 9150612001129799385178) (lf 15944730714125) (lf 15944730714125)) (node (lf 114912724082885) (lf 6272559594774731063308) (lf 114912724082885) (lf 114912724082885)) (lf 2056429) (lf 8043591149838238384156)) (node (node (lf 58827831877675) (lf 134699570364428) (lf 58827831877675) (lf 58827831877675)) (node (lf 48384216547396) (lf 936833390794637338) (lf 48384216547396) (lf 48384216547396)) (lf 3211559) (lf 819754095341912116))) (node (node (node (lf 112711552868493) (lf 8486511180285328752694) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499289) (lf 16442064932) (lf 1499289) (lf 1499289)) (lf 55531914428452) (lf 1116992771199516679)) (node (node (lf 6641530511650192507012) (lf 8265096218100487585864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 125907840344261) (lf 138001863344196) (lf 125907840344261) (lf 125907840344261)) (lf 62129856716849) (lf 8043600154838469885976)) (node (node (lf 6375612447) (lf 1117024657037197418) (lf 6375612447) (lf 6375612447)) (node (lf 6376005711) (lf 855760899175350284) (lf 6376005711) (lf 6376005711)) (lf 17248952545) (lf 8265123215508996046876)) (node (node (lf 24741830492172) (lf 134700107235348) (lf 24741830492172) (lf 24741830492172)) (node (lf 66526963769429) (lf 104459510726694) (lf 66526963769429) (lf 66526963769429)) (lf 3227973) (lf 8265042163909842763828)))) (node (node (node (node (lf 1335429) (lf 1008905279691817012) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 134700241453078) (lf 16040583343) (lf 16040583343)) (node (lf 122610245001371) (lf 909831584239665214) (lf 122610245001371) (lf 122610245001371)) (lf 83572212318232)) (node (node (lf 1302667) (lf 1008922871206674490) (lf 1302667) (lf 1302667)) (node (lf 35738356244535) (lf 138002265882662) (lf 35738356244535) (lf 35738356244535)) (lf 2040039) (lf 1026932871938015243)) (node (node (lf 13745439023113) (lf 8412697194487219961932) (lf 13745439023113) (lf 13745439023113)) (node (lf 48383880929348) (lf 81366008102920) (lf 48383880929348) (lf 48383880929348)) (lf 2023603) (lf 8855301930079440338968)) (node (node (lf 10625756950164884652056) (lf 134703328296968) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 62128917192777) (lf 765693303332274196) (lf 62128917192777) (lf 62128917192777)) (lf 3195149) (lf 1116987273641410604))) (node (node (node (lf 4630618117) (lf 1116992771199549494) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 1130514567479771162) (lf 12282405043) (lf 12282405043)) (lf 1008928926708908190) (lf 810742494416699403)) (node (node (lf 10403094675) (lf 1117024657037197370) (lf 10403094675) (lf 10403094675)) (node (lf 4362584112) (lf 134701583630378) (lf 4362584112) (lf 4362584112)) (lf 60480320782378) (lf 1117018059967332363)) (node (node (lf 85232590831888008332066826) (lf 8486529211176512684116) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 927853687049044106) (lf 114354578391048) (lf 927853687049044106) (lf 927853687049044106)) (lf 7986798647) (lf 8855392002071987912728)) (node (node (lf 10773132750418740527108) (lf 134699569905676) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6107603027) (lf 765694405930991638) (lf 6107603027) (lf 6107603027)) (lf 3195163) (lf 8486484153190006341676))) (node (node (node (lf 352267) (lf 8043735279319965663286) (lf 352267) (lf 352267)) (node (lf 65425170161703) (lf 134703730999328) (lf 65425170161703) (lf 65425170161703)) (lf 6913040483) (lf 1026919677798285323)) (node (node (lf 83418980840616371656237060) (lf 9150593972437638709312) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 46734412128323) (lf 138004682096688) (lf 46734412128323) (lf 46734412128323)) (lf 61030076833871) (lf 6715425574329711493144)) (node (node (lf 17594132414476) (lf 1117012562409242714) (lf 17594132414476) (lf 17594132414476)) (node (lf 130305886871693) (lf 7453151215494289850380) (lf 130305886871693) (lf 130305886871693)) (lf 140754267570412) (lf 7084369465202851627036)) (node (node (lf 90068884532267569981440010) (lf 134700106776596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 117112149942421) (lf 999892582073188384) (lf 117112149942421) (lf 117112149942421)) (lf 3162411) (lf 981883680853540916))) (node (node (node (lf 112711552966797) (lf 9150611981338590085174) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482905) (lf 134703328296996) (lf 1482905) (lf 1482905)) (lf 1892455) (lf 105562444922938)) (node (node (lf 7822230220957683957892) (lf 9150539933640156676168) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 117111747289221) (lf 1130517869235929162) (lf 117111747289221) (lf 117111747289221)) (lf 7583957040) (lf 9150404799263056248856)) (node (node (lf 4228112407) (lf 137998641561608) (lf 4228112407) (lf 4228112407)) (node (lf 7449862223) (lf 7453250294686092181516) (lf 7449862223) (lf 7449862223)) (lf 3162371) (lf 9150566931048665137180)) (node (node (lf 129753983303820) (lf 1130534358286712852) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526426865689) (lf 855777393594843178) (lf 66526426865689) (lf 66526426865689)) (lf 3178833) (lf 8855337974269622157364))))) (node (node (node (node (node (lf 286725) (lf 8043735278220454035508) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 137998775910422) (lf 3288719399) (lf 3288719399)) (node (lf 12691792317210304249880) (lf 882809985133166640) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162463)) (node (node (lf 7527046286980775231620) (lf 918839882200645690) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711688345) (lf 138003608223780) (lf 16711688345) (lf 16711688345)) (lf 1958119) (lf 136347495383047)) (node (node (lf 10256524826167014998022) (lf 1008916274808094792) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8412670170696942895236) (lf 134704133767248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 974899) (lf 981868287690752024)) (node (node (lf 14966579355) (lf 16441933832) (lf 14966579355) (lf 14966579355)) (node (lf 1695947) (lf 882782498684698636) (lf 1695947) (lf 1695947)) (lf 3260675) (lf 7379508371979579588652))) (node (node (node (lf 1335443) (lf 1035926877456089140) (lf 1335443) (lf 1335443)) (node (lf 1369129474381430828) (lf 1130534358420930582) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1126020317460381850) (lf 1071961172301512766) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 85765799510027)) (node (node (lf 1695919) (lf 1035947767908483130) (lf 1695919) (lf 1695919)) (node (lf 34638576148527) (lf 134705073340454) (lf 34638576148527) (lf 34638576148527)) (lf 2040037) (lf 1008926169741606923)) (node (node (lf 18143619751945) (lf 9150611993433217990732) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663051) (lf 82466593488904) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 8412616101106624823320)) (node (node (lf 2617548835) (lf 138002668584968) (lf 2617548835) (lf 2617548835)) (node (lf 123709085573325) (lf 765693306419363860) (lf 123709085573325) (lf 123709085573325)) (lf 3211535) (lf 9150449846254446313516))) (node (node (node (lf 13221666949) (lf 864791191127326774) (lf 13221666949) (lf 13221666949)) (node (lf 819754100241744018) (lf 1130534358689366042) (lf 819754100241744018) (lf 819754100241744018)) (lf 53332287299617) (lf 954857688331354156)) (node (node (lf 14161207443) (lf 9150485886046581620800) (lf 14161207443) (lf 14161207443)) (node (lf 5033730115) (lf 1130534359763107882) (lf 5033730115) (lf 5033730115)) (lf 15906676941) (lf 136347495776267)) (node (node (lf 8043492070650799079562) (lf 9150621005030519259220) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535388921869) (lf 1071964470836232200) (lf 44535388921869) (lf 44535388921869)) (lf 2039929) (lf 8486529178191163850776)) (node (node (lf 56628540203047) (lf 1130496974353940492) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 1071939182068957206) (lf 1728707) (lf 1728707)) (lf 3244321) (lf 9150611975841031946284))) (node (node (node (lf 1663115) (lf 9150539923744552026166) (lf 1663115) (lf 1663115)) (node (lf 1107989974220161174) (lf 134705073340448) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15369789635) (lf 1116991671687872523)) (node (node (lf 117108525703317) (lf 9150620994035402981440) (lf 117108525703317) (lf 117108525703317)) (node (lf 55531042086981) (lf 134702925807678) (lf 55531042086981) (lf 55531042086981)) (lf 131957436235982) (lf 8486313005409049673752)) (node (node (lf 10537353356) (lf 1117015860944126048) (lf 10537353356) (lf 10537353356)) (node (lf 1062963875027697860) (lf 5682272791614206427148) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7919747166) (lf 1116978477548388380)) (node (node (lf 1417261) (lf 1130496974890811412) (lf 1417261) (lf 1417261)) (node (lf 1827027) (lf 130849266401312) (lf 1827027) (lf 1827027)) (lf 3178801) (lf 8412580087702768582708)))) (node (node (node (node (lf 548875) (lf 9150539922645040398388) (lf 548875) (lf 548875)) (node (lf 4228243499) (lf 134700241125398) (lf 4228243499) (lf 4228243499)) (node (lf 52232909905947) (lf 107758045659184) (lf 52232909905947) (lf 52232909905947)) (lf 3252619)) (node (node (lf 647199) (lf 105560230330426) (lf 647199) (lf 647199)) (node (lf 34638576050203) (lf 138000118136870) (lf 34638576050203) (lf 34638576050203)) (lf 16175128805) (lf 981890277923356683)) (node (node (lf 10671562903) (lf 1035937872572366920) (lf 10671562903) (lf 10671562903)) (node (lf 1892547) (lf 134705073340504) (lf 1892547) (lf 1892547)) (lf 64877763379250) (lf 1080947480969297944)) (node (node (lf 35736342749209) (lf 16844636168) (lf 35736342749209) (lf 35736342749209)) (node (lf 1958095) (lf 936825694213242892) (lf 1958095) (lf 1958095)) (lf 3178761) (lf 9150395803058917769260))) (node (node (node (lf 1089541) (lf 1116991671688314932) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 134700509478938) (lf 1466419) (lf 1466419)) (node (lf 6510338127) (lf 999910174259609674) (lf 6510338127) (lf 6510338127)) (lf 954848888546885643)) (node (node (lf 1204243) (lf 1026943867054456890) (lf 1204243) (lf 1204243)) (node (lf 105565935550638) (lf 138000118186026) (lf 105565935550638) (lf 105565935550638)) (lf 1974473) (lf 119856096428122)) (node (node (lf 10268893333) (lf 8855419056655101018196) (lf 10268893333) (lf 10268893333)) (node (lf 99739700883462732043010058) (lf 765696601867108360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007253) (lf 9150485864056349065240)) (node (node (lf 3422871587) (lf 138003608223752) (lf 3422871587) (lf 3422871587)) (node (lf 8855446076609906966728) (lf 855765298966937620) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3326223) (lf 9150485875051465343020))) (node (node (node (lf 319495) (lf 8265042165009354391606) (lf 319495) (lf 319495)) (node (lf 29140413874196) (lf 16844636192) (lf 29140413874196) (lf 29140413874196)) (lf 141302345490641) (lf 94565113888779)) (node (node (lf 46732801122323) (lf 8486457142587358347328) (lf 46732801122323) (lf 46732801122323)) (node (lf 13624713411) (lf 134704133701680) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 9150287705672744402968)) (node (node (lf 1286173) (lf 9150593986731289870426) (lf 1286173) (lf 1286173)) (node (lf 43985633099788) (lf 666609712812425228) (lf 43985633099788) (lf 43985633099788)) (lf 2105593) (lf 1116976278525526040)) (node (node (lf 88859811120685952352403462) (lf 1103489670241091596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1744981) (lf 999883785980084250) (lf 1744981) (lf 1744981)) (lf 3227941) (lf 819754092120686644))) (node (node (node (lf 9887797112474035109892) (lf 981884781439172662) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1581239) (lf 16441983012) (lf 1581239) (lf 1581239)) (lf 1876069) (lf 864791188308672523)) (node (node (lf 117108525670533) (lf 918844282260521032) (lf 117108525670533) (lf 117108525670533)) (node (lf 125907840311491) (lf 1103492972534120516) (lf 125907840311491) (lf 125907840311491)) (lf 1080995317645164718) (lf 819738698957897752)) (node (node (lf 2214846491) (lf 9150666049822886068324) (lf 2214846491) (lf 2214846491)) (node (lf 1062963875027648652) (lf 7010456379322219577356) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17249018097) (lf 9150485866255372320796)) (node (node (lf 26941055082509) (lf 1103489670777962516) (lf 26941055082509) (lf 26941055082509)) (node (lf 2023575) (lf 111056580591652) (lf 2023575) (lf 2023575)) (lf 3309873) (lf 9150449850652492824628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150566944242804670516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449600047) (lf 1130514567211335702) (lf 7449600047) (lf 7449600047)) (node (lf 51683154083866) (lf 7674728344649111994430) (lf 51683154083866) (lf 51683154083866)) (lf 774702701744422923)) (node (node (lf 1302673) (lf 109958276907066) (lf 1302673) (lf 1302673)) (node (lf 34088820228122) (lf 138001460477990) (lf 34088820228122) (lf 34088820228122)) (lf 16712081639) (lf 105560230330379)) (node (node (lf 819742003801809042) (lf 8043735291414593568844) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 44535120437257) (lf 1130534363252768862) (lf 44535120437257) (lf 44535120437257)) (lf 2007219) (lf 8043645190834743672856)) (node (node (lf 53330676293661) (lf 16844718088) (lf 53330676293661) (lf 53330676293661)) (node (lf 53331750395977) (lf 6272586620770541846548) (lf 53331750395977) (lf 53331750395977)) (lf 3293449) (lf 900814488306401324))) (node (node (node (lf 4630585349) (lf 1008906378532044854) (lf 4630585349) (lf 4630585349)) (node (lf 3557187603) (lf 1130507970409906202) (lf 3557187603) (lf 3557187603)) (lf 15101321423) (lf 1035913683047514123)) (node (node (lf 5570207763) (lf 1117019159478976570) (lf 5570207763) (lf 5570207763)) (node (lf 105015575691422) (lf 1130514568553513002) (lf 105015575691422) (lf 105015575691422)) (lf 58830516477995) (lf 1035953265466703883)) (node (node (lf 50031738740763) (lf 1008922871877861460) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410416455883) (lf 5905874952) (lf 120410416455883) (lf 120410416455883)) (lf 8121147447) (lf 8043735262827291246616)) (node (node (lf 12013887651) (lf 1130484879725854732) (lf 12013887651) (lf 12013887651)) (node (lf 8855446076609906933904) (lf 999881586956828694) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3277079) (lf 8486457131592242069548))) (node (node (node (lf 1188989885655097350) (lf 8043699250522946633782) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1499191) (lf 16844718112) (lf 1499191) (lf 1499191)) (lf 140752589668560) (lf 98959939239947)) (node (node (lf 46732801187861) (lf 981890278997311552) (lf 46732801187861) (lf 46732801187861)) (node (lf 1859779) (lf 134705073340464) (lf 1859779) (lf 1859779)) (lf 62129856929839) (lf 8264916047727113371672)) (node (node (lf 18143888187405) (lf 8855473103149164445786) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912724082829) (lf 666609713886167052) (lf 114912724082829) (lf 114912724082829)) (lf 2105589) (lf 810733701947621404)) (node (node (lf 58827831894059) (lf 137998105247756) (lf 58827831894059) (lf 58827831894059)) (node (lf 48384216547348) (lf 8781587012478017601562) (lf 48384216547348) (lf 48384216547348)) (lf 3227943) (lf 9150404814656219037748))) (node (node (node (lf 95118293049477) (lf 9150593966940080570422) (lf 95118293049477) (lf 95118293049477)) (node (lf 2039991) (lf 16844718116) (lf 2039991) (lf 2039991)) (lf 6778552356) (lf 1116992771199516683)) (node (node (lf 7822122132367603810436) (lf 8412670170690432434248) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 112713432342661) (lf 1103503967650562116) (lf 112713432342661) (lf 112713432342661)) (lf 7584202832) (lf 8412535036313332006936)) (node (node (lf 2080595991) (lf 134699569741832) (lf 2080595991) (lf 2080595991)) (node (lf 7449747535) (lf 76971719819276) (lf 7449747535) (lf 7449747535)) (lf 17248952513) (lf 8486484144393913319452)) (node (node (lf 130303739125901) (lf 1103503964429336596) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287332377) (lf 1071961172301299750) (lf 53332287332377) (lf 53332287332377)) (lf 3162443) (lf 8412616116499787612212)))) (node (node (node (node (lf 1597573) (lf 8855446060660679245876) (lf 1597573) (lf 1597573)) (node (lf 130854635823274) (lf 137998776336406) (lf 130854635823274) (lf 130854635823274)) (node (lf 120410684874907) (lf 936853182003937342) (lf 120410684874907) (lf 120410684874907)) (lf 864774695634010123)) (node (node (lf 1433739) (lf 1026937269984591930) (lf 1433739) (lf 1433739)) (node (lf 4362592315) (lf 134704133701670) (lf 4362592315) (lf 4362592315)) (lf 1892553) (lf 1035940071326973963)) (node (node (lf 48929945346069) (lf 8855419052257054507084) (lf 48929945346069) (lf 48929945346069)) (node (lf 14027399365) (lf 81369766199304) (lf 14027399365) (lf 14027399365)) (lf 2056419) (lf 9150449835259330035736)) (node (node (lf 10625756967207516225564) (lf 138001863180296) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12396644407632502292552) (lf 855765297221861396) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3244301) (lf 7379562415175108132908))) (node (node (node (lf 4630683653) (lf 7822284278442500816950) (lf 4630683653) (lf 4630683653)) (node (lf 12148170915) (lf 1103496268250480666) (lf 12148170915) (lf 12148170915)) (lf 1843297) (lf 810742500255236140)) (node (node (lf 12013707411) (lf 7527172407557188288576) (lf 12013707411) (lf 12013707411)) (node (lf 4362584096) (lf 138000118513706) (lf 4362584096) (lf 4362584096)) (lf 58830449360938) (lf 126450951569419)) (node (node (lf 85232590957989897410068490) (lf 8855464092651374805076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 981897982156300426) (lf 5905973256) (lf 981897982156300426) (lf 981897982156300426)) (lf 2040055) (lf 9150539907251877609496)) (node (node (lf 10773348927599370608674) (lf 137998104789004) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1745107) (lf 82469278056470) (lf 1745107) (lf 1745107)) (lf 3244315) (lf 981879283881033772))) (node (node (node (lf 614411) (lf 8265096208204882935862) (lf 614411) (lf 614411)) (node (lf 531458844581576742) (lf 138002265882656) (lf 531458844581576742) (lf 531458844581576742)) (lf 7181475939) (lf 1035926877187244043)) (node (node (lf 117108257235091) (lf 8855464081656258527296) (lf 117108257235091) (lf 117108257235091)) (node (lf 55530505150531) (lf 1130511271360757822) (lf 55530505150531) (lf 55530505150531)) (lf 7449960527) (lf 7084360455804573614104)) (node (node (lf 15944663597068) (lf 9150666044325327929434) (lf 15944663597068) (lf 15944663597068)) (node (lf 130306155323589) (lf 7674512144379207122956) (lf 130306155323589) (lf 130306155323589)) (lf 7986864223) (lf 8043600157037493141532)) (node (node (lf 783720904639398026) (lf 137998641659924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 134154714497220) (lf 936853181466918944) (lf 134154714497220) (lf 134154714497220)) (lf 3195179) (lf 1008905279020417076))) (node (node (node (lf 6346382602072256233604) (lf 9150620988537844842550) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2039989) (lf 138002265882660) (lf 2039989) (lf 2039989)) (lf 61029808365607) (lf 125351036928011)) (node (node (lf 7822230220957885309060) (lf 8412697192288196706376) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 125908377182341) (lf 134703731114058) (lf 125908377182341) (lf 125908377182341)) (lf 16175194321) (lf 864774695634288664)) (node (node (lf 6375596055) (lf 134700240912392) (lf 6375596055) (lf 6375596055)) (node (lf 14027448523) (lf 8191120057635816423436) (lf 14027448523) (lf 14027448523)) (lf 3187075) (lf 9150611967044938924060)) (node (node (lf 129753983303820) (lf 1130488178931875862) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526963769417) (lf 8191210146121038413866) (lf 66526963769417) (lf 66526963769417)) (lf 3244369) (lf 9150485879449511854132))))) (node (node (node (node (node (lf 548869) (lf 8265096207105371308084) (lf 548869) (lf 548869)) (node (lf 4228259887) (lf 134700241043478) (lf 4228259887) (lf 4228259887)) (node (lf 12691900407449987383320) (lf 909831583300042800) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3318163)) (node (node (lf 253963) (lf 954868679756480570) (lf 253963) (lf 253963)) (node (lf 2039961) (lf 134706147213348) (lf 2039961) (lf 2039961)) (lf 2023655) (lf 136347495383051)) (node (node (lf 10256632912558071889926) (lf 9150593976835685220424) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8412670172895966150788) (lf 1103503968455868496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 811091) (lf 1026904284635545624)) (node (node (lf 12819095703) (lf 16844587016) (lf 12819095703) (lf 12819095703)) (node (lf 14966972619) (lf 909804096448970764) (lf 14966972619) (lf 14966972619)) (lf 3285391) (lf 8264952087519248678956))) (node (node (node (lf 1597587) (lf 8855473082258443518004) (lf 1597587) (lf 1597587)) (node (lf 11216124835161333678124) (lf 134700509429786) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1826911) (lf 909834882774548548) (lf 1826911) (lf 1826911)) (lf 85771235573788)) (node (node (lf 927837191354318986) (lf 119853881704506) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4228341815) (lf 138003608223782) (lf 4228341815) (lf 4228341815)) (lf 1876169) (lf 1035947767908483083)) (node (node (lf 48930482233365) (lf 1117004865827848268) (lf 48930482233365) (lf 48930482233365)) (node (lf 58829979623499) (lf 82469277843464) (lf 58829979623499) (lf 58829979623499)) (lf 9224480056518695862450) (lf 8486403077401597247512)) (node (node (lf 2885984291) (lf 16442392584) (lf 2885984291) (lf 2885984291)) (node (lf 132506252353741) (lf 8191120062033862934548) (lf 132506252353741) (lf 132506252353741)) (lf 3244303) (lf 7822320301741961707564))) (node (node (node (lf 107762072780933) (lf 9150449851752004452406) (lf 107762072780933) (lf 107762072780933)) (node (lf 1482805) (lf 16441966624) (lf 1482805) (lf 1482805)) (lf 53332622901328) (lf 981879282806915079)) (node (node (lf 14161240211) (lf 8855355995265201438784) (lf 14161240211) (lf 14161240211)) (node (lf 5570650179) (lf 138001460478000) (lf 5570650179) (lf 5570650179)) (lf 15906676909) (lf 136348770959466)) (node (node (lf 981871590655615114) (lf 1080980466318524500) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 44535388872717) (lf 130849266401288) (lf 44535388872717) (lf 44535388872717)) (lf 8121139288) (lf 8855464059666025971736)) (node (node (lf 10846928735012479320070) (lf 134699570036748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728659) (lf 765696601867157530) (lf 1728659) (lf 1728659)) (lf 3277089) (lf 9150620983040286703660))) (node (node (node (lf 1155085) (lf 8265123229802647207990) (lf 1155085) (lf 1155085)) (node (lf 12953510069) (lf 138003608223776) (lf 12953510069) (lf 12953510069)) (lf 15369789603) (lf 1116991672963498036)) (node (node (lf 117108257235077) (lf 1080969471202246720) (lf 117108257235077) (lf 117108257235077)) (node (lf 55531042021381) (lf 138001460691006) (lf 55531042021381) (lf 55531042021381)) (lf 131957436235950) (lf 810731502924365848)) (node (node (lf 86321998758028) (lf 9150666047623862812768) (lf 86321998758028) (lf 86321998758028)) (node (lf 936861435992506508) (lf 7453160222693544607756) (lf 936861435992506508) (lf 936861435992506508)) (lf 7919747134) (lf 8043645193033766928412)) (node (node (lf 26941055131685) (lf 134700106907668) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728663) (lf 882809985133166628) (lf 1728663) (lf 1728663)) (lf 3211569) (lf 8486367063997741006900)))) (node (node (node (node (lf 286739) (lf 8486484157588052852788) (lf 286739) (lf 286739)) (node (lf 7449468971) (lf 137998776008726) (lf 7449468971) (lf 7449468971)) (node (lf 52232909840411) (lf 111056580591664) (lf 52232909840411) (lf 52232909840411)) (lf 3187075)) (node (node (lf 647215) (lf 1116998268757737530) (lf 647215) (lf 647215)) (node (lf 32439015923739) (lf 16442064934) (lf 32439015923739) (lf 32439015923739)) (lf 16711999717) (lf 1008911876090232843)) (node (node (lf 12282175639) (lf 9150620998433449492552) (lf 12282175639) (lf 12282175639)) (node (lf 126457663258818) (lf 138003608223832) (lf 126457663258818) (lf 126457663258818)) (lf 2023669) (lf 1116976278525132824)) (node (node (lf 53330676293663) (lf 134701583253512) (lf 53330676293663) (lf 53330676293663)) (node (lf 16040845519) (lf 675621310113693716) (lf 16040845519) (lf 16040845519)) (lf 3211529) (lf 8855256905078282829868))) (node (node (node (lf 872488965) (lf 9150666023434607001652) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 137999044362266) (lf 3691421747) (lf 3691421747)) (node (lf 6376087631) (lf 1071967769371279434) (lf 6376087631) (lf 6376087631)) (lf 981870486713761803)) (node (node (lf 1543675923) (lf 1035951066443415610) (lf 1543675923) (lf 1543675923)) (node (lf 105565935550622) (lf 1103486373719425066) (lf 105565935550622) (lf 105565935550622)) (lf 2040009) (lf 1035951066443415563)) (node (node (lf 10268885140) (lf 9150566961834990714964) (lf 10268885140) (lf 10268885140)) (node (lf 99740291179273090748661770) (lf 84668301131784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007221) (lf 7822338305145354944536)) (node (node (lf 6644097059) (lf 134706147213320) (lf 6644097059) (lf 6644097059)) (node (lf 8265082710607389065360) (lf 693636811892932630) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195157) (lf 9150503889449974857772))) (node (node (node (lf 1188963496369373188) (lf 8412616117599299239990) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 3557064724) (lf 134701583253536) (lf 3557064724) (lf 3557064724)) (lf 140752589668560) (lf 94567328989228)) (node (node (lf 29139004497941) (lf 8855392024062220468288) (lf 29139004497941) (lf 29139004497941)) (node (lf 14161584323) (lf 138002668585008) (lf 14161584323) (lf 14161584323)) (lf 62129856929895) (lf 7379472332187444281368)) (node (node (lf 18143888236565) (lf 1026940568922259546) (lf 18143888236565) (lf 18143888236565)) (node (lf 42336164282380) (lf 666609713080860684) (lf 42336164282380) (lf 42336164282380)) (lf 2056411) (lf 9150666008041444212760)) (node (node (lf 1400875) (lf 1130514566540247052) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 7674611231267590848538) (lf 46734814781461) (lf 46734814781461)) (lf 3309861) (lf 7084369478396991160372))) (node (node (node (lf 9887797121270128132100) (lf 8855419040162426601526) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953510041) (lf 16844636196) (lf 12953510041) (lf 12953510041)) (lf 6778798148) (lf 864791193341919286)) (node (node (lf 117110136348821) (lf 9150503904843137646664) (lf 117110136348821) (lf 117110136348821)) (node (lf 125908377182403) (lf 1103496271069052996) (lf 125908377182403) (lf 125908377182403)) (lf 131407076245678) (lf 7084369463003828371480)) (node (node (lf 2214846487) (lf 1117019159479009382) (lf 2214846487) (lf 2214846487)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (lf 17249018081) (lf 8043735265026314502172)) (node (node (lf 26391299309604) (lf 1130514567077117972) (lf 26391299309604) (lf 26391299309604)) (node (lf 135254830104726) (lf 5905973286) (lf 135254830104726) (lf 135254830104726)) (lf 3244351) (lf 7527172400960118521908)))) (node (node (node (node (lf 1138821) (lf 8412724202890844700724) (lf 1138821) (lf 1138821)) (node (lf 12819226795) (lf 1103496267982045206) (lf 12819226795) (lf 12819226795)) (node (lf 51683154018330) (lf 882809986475393086) (lf 51683154018330) (lf 51683154018330)) (lf 774702708119928856)) (node (node (lf 1433745) (lf 1117002666804314170) (lf 1433745) (lf 1433745)) (node (lf 32438948806682) (lf 134703328296998) (lf 32438948806682) (lf 32438948806682)) (lf 16175128777) (lf 1080969471201902603)) (node (node (lf 1253401) (lf 9150539935839179931724) (lf 1253401) (lf 1253401)) (node (lf 48933166948361) (lf 666609712007053320) (lf 48933166948361) (lf 48933166948361)) (lf 2056439) (lf 8412580072309605793816)) (node (node (lf 53330676293657) (lf 134702925594632) (lf 53330676293657) (lf 53330676293657)) (node (lf 62127843418185) (lf 693635709696950292) (lf 62127843418185) (lf 62127843418185)) (lf 3326217) (lf 981879282807029804))) (node (node (node (lf 1409392645) (lf 1026920777309962294) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 1103489671180615706) (lf 3959873587) (lf 3959873587)) (lf 15101321375) (lf 85771235967004)) (node (node (lf 1812127763) (lf 131948912394298) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 1103496269324222506) (lf 1581121) (lf 1581121)) (lf 60480320979018) (lf 125351439925259)) (node (node (lf 50031738707987) (lf 8855446078252865290324) (lf 50031738707987) (lf 50031738707987)) (node (lf 120410282221763) (lf 93461709930504) (lf 120410282221763) (lf 120410282221763)) (lf 974951) (lf 8265096191712208519192)) (node (node (lf 15235113123) (lf 1103466580496564236) (lf 15235113123) (lf 15235113123)) (node (lf 8855446076609772716176) (lf 1071939182068498454) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3293463) (lf 9150539918246993887276))) (node (node (node (lf 106507) (lf 8855355989767643299894) (lf 106507) (lf 106507)) (node (lf 34638307680295) (lf 138001460477984) (lf 34638307680295) (lf 34638307680295)) (lf 17181712592) (lf 98965375107124)) (node (node (lf 83417800140907063963435012) (lf 8855419045659984740416) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15235375299) (lf 138003608223792) (lf 15235375299) (lf 15235375299)) (lf 7584211047) (lf 8486276976612030644248)) (node (node (lf 144131132739452940) (lf 9150621008329054142554) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 130305886871749) (lf 7010429357724455305228) (lf 130305886871749) (lf 130305886871749)) (lf 2105581) (lf 9150395794262824747036)) (node (node (lf 90067113590792198824411146) (lf 1103503963892465676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734747664404) (lf 855777391849848864) (lf 46734747664404) (lf 46734747664404)) (lf 3260711) (lf 864790088797077556))) (node (node (node (lf 112710479093893) (lf 8486529194683838267446) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711606425) (lf 134702925594660) (lf 16711606425) (lf 16711606425)) (lf 15906676933) (lf 1116992772475125814)) (node (node (lf 7822230220957885309074) (lf 954873079279550536) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 125908377215173) (lf 1103512763743715396) (lf 125908377215173) (lf 125908377215173)) (lf 7584202800) (lf 8486322012608304431128)) (node (node (lf 4228112411) (lf 137998104625160) (lf 4228112411) (lf 4228112411)) (node (lf 6375989323) (lf 909804095509151756) (lf 6375989323) (lf 6375989323)) (lf 17248821441) (lf 981870487788011548)) (node (node (lf 11611226252) (lf 1130525562193559572) (lf 11611226252) (lf 11611226252)) (node (lf 66526426865737) (lf 1071971067906097190) (lf 66526426865737) (lf 66526426865737)) (lf 3195211) (lf 8486403092794760036404)))) (node (node (node (node (lf 1204363) (lf 9150593965840568942644) (lf 1204363) (lf 1204363)) (node (lf 35737416622125) (lf 1103503964563554326) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126021967331868874) (lf 8191291221909447508030) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1035911484024225803)) (node (node (lf 1695883) (lf 1117009263874179130) (lf 1695883) (lf 1695883)) (node (lf 35738356211743) (lf 138002668584998) (lf 35738356211743) (lf 35738356211743)) (lf 16712081637) (lf 112157300195339)) (node (node (lf 18143619768329) (lf 9150566957436944203852) (lf 18143619768329) (lf 18143619768329)) (node (lf 1646789) (lf 693636807732150280) (lf 1646789) (lf 1646789)) (lf 2056403) (lf 7527172385566955733016)) (node (node (lf 10625756967207516225560) (lf 134703730999304) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12396716465226540220488) (lf 81369766297620) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 3260685) (lf 8043645201829859950636))) (node (node (node (lf 4630814725) (lf 8043645207327418089526) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 137999044771866) (lf 12148170899) (lf 12148170899)) (lf 53332690018385) (lf 819749693805658123)) (node (node (lf 14161191059) (lf 7822320312737077985344) (lf 14161191059) (lf 14161191059)) (node (lf 4362469408) (lf 1103503965905731626) (lf 4362469408) (lf 4362469408)) (lf 16175177957) (lf 1080990361923141643)) (node (node (lf 120407194837147) (lf 9150611997831264501844) (lf 120407194837147) (lf 120407194837147)) (node (lf 981897982089117834) (lf 882809985133166600) (lf 981897982089117834) (lf 981897982089117834)) (lf 2023655) (lf 8855419023669752184856)) (node (node (lf 10773348923200854310916) (lf 134699569938444) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698586323) (lf 855766398478565398) (lf 14698586323) (lf 14698586323)) (lf 3277083) (lf 8855419034664868462636))) (node (node (node (lf 1155211) (lf 8412670160794827784246) (lf 1155211) (lf 1155211)) (node (lf 531458844581576726) (lf 134704133701664) (lf 531458844581576726) (lf 531458844581576726)) (lf 6778806339) (lf 98963160465419)) (node (node (lf 99516339626131) (lf 9150611986836148224064) (lf 99516339626131) (lf 99516339626131)) (node (lf 46734412161093) (lf 1130514569895690302) (lf 46734412161093) (lf 46734412161093)) (lf 7449960495) (lf 7379508360984463310872)) (node (node (lf 17594132365324) (lf 8855464099248444571744) (lf 17594132365324) (lf 17594132365324)) (node (lf 114912724033677) (lf 666609716570521612) (lf 114912724033677) (lf 114912724033677)) (lf 7986864191) (lf 9150404801462079504412)) (node (node (lf 95669055742090) (lf 134700106809364) (lf 95669055742090) (lf 95669055742090)) (node (lf 134154714497172) (lf 104459510726688) (lf 134154714497172) (lf 134154714497172)) (lf 3244331) (lf 1116991671687921716))) (node (node (node (lf 7526974222789667537028) (lf 1080963973644107830) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711590041) (lf 134704133701668) (lf 16711590041) (lf 16711590041)) (lf 65428391780391) (lf 7114014731)) (node (node (lf 1237015) (lf 981894677043822664) (lf 1237015) (lf 1237015)) (node (lf 8412670172896167502018) (lf 138002265997386) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1153054011731837136) (lf 900803493190123544)) (node (node (lf 6375858207) (lf 137998775795720) (lf 6375858207) (lf 6375858207)) (node (lf 1712335) (lf 7231979437793722482700) (lf 1712335) (lf 1712335)) (lf 3195139) (lf 9150620974244193681436)) (node (node (lf 15839109260) (lf 134700240994326) (lf 15839109260) (lf 15839109260)) (node (lf 53332287234073) (lf 8781505956480817807402) (lf 53332287234073) (lf 53332287234073)) (lf 3342673) (lf 8265060178308352278580))))) (node (node (node (node (node (lf 155659) (lf 8486457135990288580660) (lf 155659) (lf 155659)) (node (lf 7449485359) (lf 137998775926806) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 104459510726704) (lf 1794139) (lf 1794139)) (lf 3342687)) (node (node (lf 647179) (lf 981890277923356730) (lf 647179) (lf 647179)) (node (lf 1116998272919437464) (lf 138004682096676) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 16040911075) (lf 136348770959418)) (node (node (lf 10256632915856673923078) (lf 8486529204579442917448) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8412670172896167501956) (lf 1130525566220091472) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 811059) (lf 1035911484024504344)) (node (node (lf 14966579351) (lf 16441966600) (lf 14966579351) (lf 14966579351)) (node (lf 16040714443) (lf 8191264172823892541452) (lf 16040714443) (lf 16040714443)) (lf 3293443) (lf 8486313016404165951532))) (node (node (node (lf 1597603) (lf 9150620987438333214772) (lf 1597603) (lf 1597603)) (node (lf 1369155862660497452) (lf 137999044313114) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 53332690034767) (lf 936856480538820676) (lf 53332690034767) (lf 53332690034767)) (lf 864776894657298443)) (node (node (lf 14026940557) (lf 1080983764853276730) (lf 14026940557) (lf 14026940557)) (node (lf 96111964126363120197550110) (lf 134706147213350) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16712081609) (lf 119853881704455)) (node (node (lf 48929945329673) (lf 9150666036628746534988) (lf 48929945329673) (lf 48929945329673)) (node (lf 58829979639883) (lf 1071939182068416520) (lf 58829979639883) (lf 58829979639883)) (lf 2040053) (lf 900803495471939608)) (node (node (lf 3422855203) (lf 16845045768) (lf 3422855203) (lf 3422855203)) (node (lf 123709085556881) (lf 909808493555744788) (lf 123709085556881) (lf 123709085556881)) (lf 3260687) (lf 8265042159511796252716))) (node (node (node (lf 73735) (lf 7527172402059630149686) (lf 73735) (lf 73735)) (node (lf 3557179428) (lf 16844619808) (lf 3557179428) (lf 3557179428)) (lf 53332622835744) (lf 981879286095626284)) (node (node (lf 1220629) (lf 9150503900445091135552) (lf 1220629) (lf 1220629)) (node (lf 6644392003) (lf 134703328297008) (lf 6644392003) (lf 6644392003)) (lf 15906480301) (lf 1117024657037197323)) (node (node (lf 981870491076804746) (lf 1117009263874359380) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 43985633099844) (lf 5534689831825006821388) (lf 43985633099844) (lf 43985633099844)) (lf 991350) (lf 9150611964845915668504)) (node (node (lf 10847144907794593103878) (lf 137998104920076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569923) (lf 84665616826394) (lf 14698569923) (lf 14698569923)) (lf 3178789) (lf 1116987273641803820))) (node (node (node (lf 42334217805837) (lf 8412697182392592056374) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499317) (lf 134706147213344) (lf 1499317) (lf 1499317)) (lf 15504007363) (lf 100059450884107)) (node (node (lf 117110136316053) (lf 1116998268758081600) (lf 117110136316053) (lf 117110136316053)) (node (lf 97926090784102505085681668) (lf 1130525565012131902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1080995317645164718) (lf 8855247886883911794712)) (node (node (lf 10537304204) (lf 9150621013826612281444) (lf 10537304204) (lf 10537304204)) (node (lf 1062963875027697804) (lf 693631310576697356) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7919616062) (lf 9150449837458353291292)) (node (node (lf 26941055131661) (lf 137998641790996) (lf 26941055131661) (lf 26941055131661)) (node (lf 2023647) (lf 104459510726692) (lf 2023647) (lf 2023647)) (lf 3244337) (lf 864790091615698996)))) (node (node (node (node (lf 548883) (lf 981883681927544884) (lf 548883) (lf 548883)) (node (lf 4228243495) (lf 1130507970141470742) (lf 4228243495) (lf 4228243495)) (node (lf 50033349713947) (lf 114355115524144) (lf 50033349713947) (lf 50033349713947)) (lf 3219847)) (node (node (lf 9961593105864873558022) (lf 1008916274136809530) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 34088820293674) (lf 16844718118) (lf 34088820293674) (lf 34088820293674)) (lf 15504023753) (lf 1026926274868150283)) (node (node (lf 12282159251) (lf 1117002666804592712) (lf 12282159251) (lf 12282159251)) (node (lf 1646665) (lf 134706147213400) (lf 1646665) (lf 1646665)) (lf 2056437) (lf 7379562404179991855128)) (node (node (lf 35736342732825) (lf 138000118136840) (lf 35736342732825) (lf 35736342732825)) (node (lf 1712209) (lf 6272568606372032331796) (lf 1712209) (lf 1712209)) (lf 3227913) (lf 9150404810258172526636))) (node (node (node (lf 1409359877) (lf 954863182198292534) (lf 1409359877) (lf 1409359877)) (node (lf 3959857203) (lf 1130496975293464602) (lf 3959857203) (lf 3959857203)) (lf 12913153249393756454942) (lf 981870490002604060)) (node (node (lf 1812111379) (lf 1117015860944044090) (lf 1812111379) (lf 1812111379)) (node (lf 105565935485086) (lf 1130507971483648042) (lf 105565935485086) (lf 105565935485086)) (lf 1117024664420122824) (lf 123152416636939)) (node (node (lf 1269787) (lf 8412724220483030745172) (lf 1269787) (lf 1269787)) (node (lf 99740291233317385788735498) (lf 5905842184) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 991351) (lf 8412634115505134338072)) (node (node (lf 3422904355) (lf 138004682096648) (lf 3422904355) (lf 3422904355)) (node (lf 8855378520966094717072) (lf 765694402843901974) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3162391) (lf 8265096202707324796972))) (node (node (node (lf 9740205143286557491204) (lf 8855337975369133785142) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170901) (lf 138000118136864) (lf 12148170901) (lf 12148170901)) (lf 15101313232) (lf 1080958476085461003)) (node (node (lf 46731190542357) (lf 9150539929242110165056) (lf 46731190542357) (lf 46731190542357)) (node (lf 15235326147) (lf 16442392624) (lf 15235326147) (lf 15235326147)) (lf 7584211051) (lf 7822194189957278826520)) (node (node (lf 18143888236557) (lf 8855464095949909688410) (lf 18143888236557) (lf 18143888236557)) (node (lf 43985633050636) (lf 666609713215078412) (lf 43985633050636) (lf 43985633050636)) (lf 2105595) (lf 9150359765465805717532)) (node (node (lf 32438747504683) (lf 1103496267310956556) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 8191120065332397817882) (lf 48933972254741) (lf 48933972254741)) (lf 3162407) (lf 8043600170231632674868))) (node (node (node (lf 95118293082253) (lf 9150566945342316298294) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711688375) (lf 138000118136868) (lf 16711688375) (lf 16711688375)) (lf 6778798116) (lf 981884783653765174)) (node (node (lf 117110136283269) (lf 8043735289215570313288) (lf 117110136283269) (lf 117110136283269)) (node (lf 117111747322053) (lf 134703328460868) (lf 117111747322053) (lf 117111747322053)) (lf 1974385) (lf 7822239225953552613400)) (node (node (lf 4228128799) (lf 9150666050922397696102) (lf 4228128799) (lf 4228128799)) (node (lf 5436465227) (lf 765688905285763084) (lf 5436465227) (lf 5436465227)) (lf 17249018049) (lf 9150539909450900865052)) (node (node (lf 26391299309580) (lf 1103496267847827476) (lf 26391299309580) (lf 26391299309580)) (node (lf 53332287332425) (lf 882809985133166630) (lf 53332287332425) (lf 53332287332425)) (lf 3350935) (lf 7822320306140008218676)))) (node (node (node (node (lf 1204357) (lf 8486511179185817124916) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 1130517865746268182) (lf 16040452267) (lf 16040452267)) (node (lf 50033282596890) (lf 8781532989073698357310) (lf 50033282596890) (lf 50033282596890)) (lf 83566776221707)) (node (node (lf 1695889) (lf 1117004865827602490) (lf 1695889) (lf 1695889)) (node (lf 1564735) (lf 138001863180326) (lf 1564735) (lf 1564735)) (lf 1974503) (lf 1035937872303685643)) (node (node (lf 18143619768341) (lf 8265123241897275113548) (lf 18143619768341) (lf 18143619768341)) (node (lf 48933703852041) (lf 675621309442588680) (lf 48933703852041) (lf 48933703852041)) (lf 2023651) (lf 8486367048604578218008)) (node (node (lf 10625612834976808796184) (lf 138001460477960) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 62128917192781) (lf 7010456383720266088468) (lf 62128917192781) (lf 62128917192781)) (lf 3178765) (lf 94565114003500))) (node (node (node (lf 2483134469) (lf 100062672142390) (lf 2483134469) (lf 2483134469)) (node (lf 3959840787) (lf 1103492969715548186) (lf 3959840787) (lf 3959840787)) (lf 14967070927) (lf 1116978478823964700)) (node (node (lf 10134659219) (lf 136347495776314) (lf 10134659219) (lf 10134659219)) (node (lf 35738356162593) (lf 1130517867088445482) (lf 35738356162593) (lf 35738356162593)) (lf 60480320978986) (lf 1080989262411497483)) (node (node (lf 85231410240267290920763402) (lf 9150593983432754987092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8043708269824413548682) (lf 107756703318024) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974903) (lf 8412670144302153367576)) (node (node (lf 55528894341157) (lf 1130488178260787212) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728595) (lf 82469277958166) (lf 1728595) (lf 1728595)) (lf 3162395) (lf 8265123224305089069100))) (node (node (node (lf 221195) (lf 9150503894947532996662) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 134703328296992) (lf 34638307581975) (lf 34638307581975)) (lf 1859683) (lf 864790088797028363)) (node (node (lf 83418980732527781374738436) (lf 9150566950839874437184) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1613893) (lf 134706147213360) (lf 1613893) (lf 1613893)) (lf 7449960551) (lf 9150359763266782461976)) (node (node (lf 17594132414484) (lf 1080983764853407834) (lf 17594132414484) (lf 17594132414484)) (node (lf 112713566560397) (lf 7231790286609372577804) (lf 112713566560397) (lf 112713566560397)) (lf 2007277) (lf 819740897981153308)) (node (node (lf 90068884478223274941366282) (lf 1130534357749841932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48384216432660) (lf 93464394285088) (lf 48384216432660) (lf 48384216432660)) (lf 3309863) (lf 900818886352912436))) (node (node (node (lf 112711552835717) (lf 8855464076158700388406) (lf 112711552835717) (lf 112711552835717)) (node (lf 1581237) (lf 138001460477988) (lf 1581237) (lf 1581237)) (lf 1099008066820260036) (lf 105557411708939)) (node (node (lf 7822230218758660702340) (lf 8855392028460266979400) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 125908377247941) (lf 1130534361507938372) (lf 125908377247941) (lf 125908377247941)) (lf 62129789599792) (lf 8855256894083166552088)) (node (node (lf 6375596059) (lf 134700106678280) (lf 6375596059) (lf 6375596059)) (node (lf 7449731147) (lf 7010528436916257636364) (lf 7449731147) (lf 7449731147)) (lf 1157561459784024256) (lf 8855419025868775440412)) (node (node (lf 15839109290) (lf 1103512760522489876) (lf 15839109290) (lf 15839109290)) (node (lf 48933972287513) (lf 7674701312056231444522) (lf 48933972287513) (lf 48933972287513)) (lf 3244363) (lf 900818888634728500)))) (node (node (node (node (lf 1335435) (lf 1026919678201331764) (lf 1335435) (lf 1335435)) (node (lf 62126769446959) (lf 1130525562327777302) (lf 62126769446959) (lf 62126769446959)) (node (lf 1126021967331868826) (lf 8781587032269226901566) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 83572212711448)) (node (node (lf 1433759) (lf 1008926169741606970) (lf 1433759) (lf 1433759)) (node (lf 4362592311) (lf 16442392614) (lf 4362592311) (lf 4362592311)) (lf 1974501) (lf 1080976068271767563)) (node (node (lf 48930482233367) (lf 9150593979034708475980) (lf 48930482233367) (lf 48930482233367)) (node (lf 1712329) (lf 82465519747080) (lf 1712329) (lf 1712329)) (lf 2056371) (lf 7822320290746845429784)) (node (node (lf 10625756967207516209176) (lf 138002265882632) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12396716473473078771788) (lf 909808493555646484) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 3326221) (lf 864785693569187884))) (node (node (node (lf 10000375941) (lf 8412580088802280210486) (lf 10000375941) (lf 10000375941)) (node (lf 12282388643) (lf 1103503964831989786) (lf 12282388643) (lf 12282388643)) (lf 53332690018337) (lf 819749699509993516)) (node (node (lf 10403111059) (lf 8265042170506912530496) (lf 10403111059) (lf 10403111059)) (node (lf 17181450430) (lf 1130525563669954602) (lf 17181450430) (lf 17181450430)) (lf 16175177933) (lf 1117019159478976523)) (node (node (lf 120407060603027) (lf 1035944469642133588) (lf 120407060603027) (lf 120407060603027)) (node (lf 1679437) (lf 104459510726664) (lf 1679437) (lf 1679437)) (lf 16577781943) (lf 9150566928849641881624)) (node (node (lf 10773348927598900822020) (lf 134699569954828) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295916739) (lf 8781532967083465801750) (lf 14295916739) (lf 14295916739)) (lf 3178785) (lf 9150566939844758159404))) (node (node (node (lf 1269899) (lf 8486457137089800208438) (lf 1269899) (lf 1269899)) (node (lf 531454995955236886) (lf 16442392608) (lf 531454995955236886) (lf 531454995955236886)) (lf 7181492323) (lf 1080962874132037643)) (node (node (lf 117108525670547) (lf 1035933474525855808) (lf 117108525670547) (lf 117108525670547)) (node (lf 55530505183301) (lf 1103496270666399806) (lf 55530505183301) (lf 55530505183301)) (lf 7449927759) (lf 7822230218754297856024)) (node (node (lf 86322065875085) (lf 9150612004428334268512) (lf 86322065875085) (lf 86322065875085)) (node (lf 130306155323533) (lf 8191020978444014092300) (lf 130306155323533) (lf 130306155323533)) (lf 7986733119) (lf 864776894657544220)) (node (node (lf 94569476931722) (lf 134700106825748) (lf 94569476931722) (lf 94569476931722)) (node (lf 1098995421161226388) (lf 999903577189629984) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260715) (lf 7379562419573154644020))) (node (node (node (lf 7527046280383705464964) (lf 1116992771199942710) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1581209) (lf 16442392612) (lf 1581209) (lf 1581209)) (lf 64878568857698) (lf 9329000506)) (node (node (lf 30238650327059) (lf 9150566955237920948296) (lf 30238650327059) (lf 30238650327059)) (node (lf 7822338331541218279556) (lf 1130525565817438282) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 974947) (lf 918817891968040984)) (node (node (lf 10671579287) (lf 134700509380616) (lf 10671579287) (lf 10671579287)) (node (lf 14966989007) (lf 7453340366678639755276) (lf 14966989007) (lf 14966989007)) (lf 3219847) (lf 1116978477548781596)) (node (node (lf 1433647) (lf 137998775877654) (lf 1433647) (lf 1433647)) (node (lf 66526963769369) (lf 882798991359115306) (lf 66526963769369) (lf 66526963769369)) (lf 3227993) (lf 918833287144243252))))))
set_option maxRecDepth 524288 in
private def p22076 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xddc00884d7065d1a9e0c28cd901220b04103854d18be0fa43538c9515162afc5178ab306f2016c02583e9157e05dc3dd808f1926169415a85810556174c12981c88f7706141f48abf081a05dc02d804b011e078c02d804b0b4616942bf85810b7217d42e981c9038e094c006801118fa0acc09c832b0136052c19f80670102270a353c18507d2336404882c1040e1a9c66b84b119c628b43dd8aa499c7016402581a9138e33860eb85d10c1e176a3ddc091058206143538cd7096207342a8854d081a07dc3dd4cd780b206141f4854d18be336451c8a9915fe05dc0d4837919891a9e02c83e90a9a317c66c820703ca1a9c51c8a9915fe05dc02589c706f2328a664ccc90ba51a9e2a684b1150633840258cd70d4d33861bb8a8300b233842c085d3138e29b2670c5a5011e05dc0b88a2699b7012c4e34cd7881a28b2659c1eb044d16161bd8584992b061410a8cb694a706840f049c78352071a2c2c05d0a9a32ca160c09119be2a3c10882c102d206140c08a3100ae335a160c58500ba2a3c0488ce119c62aac65f80a30582271c64a42c18352337c108804b0a9a33645188a53038e11e462f8cdb1592023c25885a30afe17d41f48ad5081a0cbc26a82c112ae3396255830c94a7337c108804b0ba616042d28a53011d338e10a8cbe99c3015c02c8a31155631d410a8cbd8046078264accdf0422335a4e3c05d14a516160488cdf151e08440258c8b138e327c02a8aab0b0a338465e808f0566026c529ca5302d605b45188c95141933860d48055042215342d1857f0bb6317c56484b103ae07a45394585951e322c64f8aab0352271c0488cdf0422012c12981c50ba616042d28585197b01540b4808e8b0b2a3c6458c9f155606a4108804b04a607142ea85850b66174c2c085a5138e015466f8cbd011d337e2a6837719bb317c5644cbd997a336e66c8a3102d6294a66cc05f192932f60b48253151e012c5068cbd18ea02ac05c89e7020a046c5684cd794a629cc4c98c8d1419335662f8a3899a70134000810099a301a41118ccf8b32333630785e49997018c1bd80a48bd717ac04748e58c1616c2470c8e509ae2382664c60b0b4917ae2d38c59020116262c485ea998f015c02c8a2e997b28c40b98a0c995f18342d74c9d809232ba646c049006204742dec04d011e32342c541d38c1216f2048cc9d15b22a1c55481a3197a01740e981e30aa207dc10a81e1004632245218057198a085465e805d01220db464080a503122c4a662c2030096023c64985a5056a160415585d304a60712322c6450b9d330e0b98100998318342e74cbf856609ac1574cbd9916074a64dc60f0b71322e2a881fc8123074c2a881fd03a6024c04a82af15b20ad404b809103c6153403880a706762c2453489af1602326c023805b1552080c6454cbb8b7e066265cc54d1963017c0a241d395b2327c56181d303ca2a1a657c0b5195b023c2d28ca18b0216c40814c89830231d2641c0b7022531ee2d986090ba9191e080804d0b5e1916306858a8b5b183c2d641d3990619140e982ab04c2320c32281d3193a327c63d8ac28c8b15343238645193a327c5618093031206140c08b131446290c05a8c8918fd074e15a8c9f1586153464187950f76074c3238645193a01646508cb0994b0cfc1954ca1812a028c6574c7b98f6288a641cc9f19062b0a64fc061193d320e65082b5195a329464e8059196e025404d80a303fe2aa456c804b190532de13082b2996b16940474cb386a60cea650cca1195b329464e8a2319660abc10a8ac318f732b405580b518f532ce5118049194a327415a8cb3012a026c05181ff042a2b645618059190532ce6528cb09897018c6254cb184d60aca657cad91907320c5344cad80920aac157825303fe04245548cab8b6a06a40e28ca98b12175a653c45b096932962a6818903022c4c521840d18fd328e2eb808f0b1216a2650c261055532562a68c94993f08540ee4c9d94d2326e0b4854d02d605b45218a231933017c64a4c978352071264ac0bf0291324e1118c91811e323e2f18c8d8c1a1682645c54d0446178c2bd85a1011e0dbc63f4c838a9a088c2f185e90af616142d085c5011e320458984390876066c0a58c83028a290a644ca4314d2320c64080570a9a10343dd879503a6321e09c8c858b7215fc2d1808e9907052c0a6814f13f2275c03dc03f00f532062a6837518ff317c5804c7d812602541594c7b98ea290a63cc5350ac931de1c7836298eb1534639c05f029131c628e8515055b0c341c483ec85570ab404f82aa85df14ac17783da98df14c42a24c6d8262055a635c52f0acd319629383bb18c931a629b856698cf065415d4c6581da0f721dac52b0776038c1ee43ab8756025c1da4c638a6e0a7c12d4c6185a20cda62fc06307060b4419e4c5d8b9e18342f14c5b8a7a0c3262cc6090b65315e1c18c55861a314e2408c51890a1492627c09d0051313629e83830619312e1c2833c98930e3405245178a2e14841f6439f86de0e7a301c60d0c05311e1bf83b2988b18342fc433780c60e0c19b444b88961562621c99f081a26aa620c5750ab130fe1f6853d187b0df418d8c3b85920c3261cc51d0a22156261bc325082130d6263855898670c9420b44d38a5e151a268c4d109a6023a618c22109f130be11a8299051d247e1ca8399123d) (q (ReplayFast.packedGroup 6 0x287c2b08a22945328a44ff812912f928a6090811f1309286e50d8a61023a269a47ec5a9011d19365198cd9141d086e08b8248839f08bc12441458a9a073c67c864d11fa33645148ac5141e012452a816d028a027c050818315ce086c55781e1004e2a4c19e8a7704062b7402d837519cd086e100821b15d213b423c8ce31525086e1bc8ccc828b33645148a0f14aa05b40248ac50c9a15340a481450046009405c81671a2a2abc10d8cff15d233341b68377067a2b72666c20100b2023c2d1860f0bb6075c0d48a9284372b14557820100b2028c10d8a9319c606a423c81d709c6176c2778ccc9a2b3364507816d0a9a346c0f08079014607fc10b8a7706762ba456e805b06ee339e646899699c307845574a2999b2153c6708d151451338628f8515198f098c33f48fd99f228cc47e8cc70cff0ad4421867e998f153c67c8a3311fa28a615f89b691fb23f45188cf9146608140e7851f0a2a094c51682631452085c521879f8ac20fa452047978f2e0a6c3cf4a29809628bc66381a919c2325a4dbc843111523f667c854f057e23f2326c55100c201740fc864c91fb289c67c8a2d009628c45198205039e05bc15b888b0d26088c64982a50bce0db430585d3039233d426f8a4290870a9414d88428cff0a7c41b41cf839e147c28a8ce70cfe336447e8ac5145226dc4454a298a9e0afa47ec54f1a4a336428f851511fa26de14f8263106d23f60f18d1b155e22d60f28a768cff28c40e78ce7146619fc0f1854d0a9e23f404a809f014628a40f281eb145e26dc0ef82170032290c03f8561148210e469188b50442349615f888a9a47153c2a883a509f917960ec85dd0bb6182c30785d30bca325c4e3829f08f2343e11484ef09c523f60e7867f03c6077447e8a2e99cf34446878ce7196e1c2451389fb023a2602690c6a715b9347e56e837715d1346e02f8d1a9a3b06041594d1b83be0774011809f18e9344e0d081de839f073c68d8295046a08bc14d8d130fce099c4214d1b9a3628a40f28a309a370a9414b829b19b2153c68a82bf1085345628f851504c5073e1488293046e08d411781cf1a2a265c68789809a2b34545198a5519b2283c08e8d1a99b305fc66c4d1b9a32011c026858b0c1a173c64b8a929a2f017c2a68d169a33017c2a6802d005e27244f48d178172057c0a34d15808e01646888d0f1a260abc0b48185031227ec5208a27023a04042d986090b4e023c287c3750a1d344e13582770fa1344610c82249a1f0604686c225043232fa685c2351a130a941484d07843234161c084fb09d1340e11782909a0328bc2588a389887310c4c04cff871633d267ec20104062a2a537c37514dd32de0c28cb699f702e4644407b8126026403d4cf9844a33de10c8cbf014233d6276849709d133ce0c28261022533c611782468bb318342ec4cef8a9a33ae62f8ab299af00b40354c9f8c16174a64ac11902012a5e2e1858f8c16163a470c04b192916062588a988aff04740cb457b8a9a0ddc53742c1809233aa112c22511c22a5a112c04b0afe238411280910582081c2a68c5f142629ec4cf81a30062327c2c08227099a071c2e7857b0b16335a2c0c04b0bce16042c78cd7809a331608e8a5a993f078c0f28c9f1565322e165836a8aff0b044708c8b0afe02443538ab31532018410a81dd03c20abc0f181a102d206240c08aff14720de402b8cc499172384112854d0afe322c5098a0900c6335a645c57f11c20b0404886a71915335e10a81e1004e0cf41358c9181420aca645cab31532018410a81dd03c2078c01181a114b63224135816d14720acc02b8189198a0de457f457f91c215342bf8a6f98be2a622bfc2c100b2238404882070a9a15fc0f28c5f14f5291e26988e691c3024453784b119ae32441bb805b0582081c645816d0afe079452348df91be1354470457f8352012c2bf4ce784fe09c41554c8b8096081c04785a10b4a15ec2c085e30ba6271c6738c9694df335c048837700b60b041038c8b193e293c4c7816d191a29ba675c08f0b4a16042d8810899d313541134c8b8aa207dc645805d03c6335c648809106ee016c160821503c2008c0d08c89198a05b40b98a2699af3244048837700b608941608cd71412018410a81dd03c2078c01181a113fe32244fd816b1989335e02d8207096206a450181e519c6075c26a85db199b33341134c95805e0132648ca4b01220b041128a0706ee016c103816d131632345364225992a089254bc6a71531166630785988f77324411346a78a9a317a112c091044a1eec160854d18be335c0f28a7a8aff075c2ec85db0af615fc2f185d1192e094c15582b50445143e2a68cd4844b1eec0c28cd9198e1a9c16080910962143c516822511fb079451442258352012c112450f81221eec3538ceb0962143c1f48aa48a1f11e42a8854f0a9a1474287840d09aa255c27e849f0956253447e8c3d152e0b846744ceb81221a9c14b847d19d6159a676c3e9160d089610381d70bb2176c2bd857f0bc6174464b825305560ad426a822499d71a9c048847d0f7612c42a6840d09aa255c254854712b133a61ed89288f77061466c8cc70d4e024416082070a9a2a2c517804b18be0fa45598abf06ee05dc206808f0b42168c2d2857b0afe16042f185f50ba61eec0e28ce784a60aac15a84d504511eee2a68c5f1566) (ReplayFast.packedGroup 6 0x3404521432989620cba0d8c4411889003e105828b001e004409d832903b106be0d881af0a15165e08e8ce68ab7168404742c7991e08a2151c0a1013e33d203ec0a1013e33d4163818500fa0a36146821104262a4a146caa9041e2ba203ec07d137605a4023828d148629a45898c8100ae023c2d0860d0b162a1c080812916210a36163818500fa26ec2a6828d154a2b9c52082a3157e0a2c2ad837714dd156e1518abf035226ec520805702d2011c2a6808f0b46183c2ed81d9096229ba151c9bb1482015c0b480a1013e0264023854d03c2009c0d0833d15062bfc01883770ab50a361638185051a16a415185cf030a15842cb45cf86f205a40238057011e168430685e3030a0b142b0809f01322abc56281dd03c633a22d4c2c7030a26ec2b08a32851b153c1638185057e0de44dd816900b20a345168a33144e28c40d482b711bd156e04782a7858a168423c860d0b16334a146c37902d2011c02b808f0b46183c2fa82c7030a153462f805706f215342b08add081a12c4452832f051a156c15344d984b2095612a850a89a312c445242c780fa29da162cca3038d0a9e16282c70a1501f603e81870312283c4ff82a7056e2832153c07d030e281c2688189141e083c28f851504c6011c15381c7141a13444dd89fb00ae283c0b480470a9e0afc4db8c5d1446136446f44d1813e02640d081a903c22822153c04700fa061c0c48a0f137627ec50382a700ae083c28f851504c605a4050809f0a9e175c2e786050c1a16a42f18d33057e08a44db84ef09a213a451142a7841e05a404f809913b6173c2e9860d0c16178c2f682a7051628240ee81e304462832650c54d06ee34ea46fc211008e023c2d085a50c1a182c2f185d30452071c27784cd08f2237a62ec2030142027c27684e908f213bc0e38c5d0451292e265822480fb01f45258ca103122952669c30d061e0142525ca4b00fa26ec5138257041e02d40b48047021216cc30485d519a5328607e8a778a2a14741f64a4b80fa292a4e0c29f1a7917a62a6883d054a221a151c561152501f603e80a1013e33d41124101808e350203ec16900fa040469a8ac502d201f4080811d041e191a080c07d1376040408e8a2d152602d453b8ce70bd2270203ec9bb0202047403e8a2d152629dc4e082a30bd3052c0a689e100f6078c0238a8f14da08140188223009a16ee2c785e6854726ec5168101023a05a404f8099008e065c2dd85c505460a2c3048a8b0bd207740f18223151d29de4dd8a2d00ae040408e8169013e0264023814f032e16ec2e2828b0c122a2c2ce81dd03c600b403445bb816a015c2dd407d937604740b4804704ae28cc05a807d14e7052c650819680fb095c03e4101856a040412982ab14e6095c6a3807d80fa335c0188a7699af26ec51980b5023a05a4023804f0b1618342d781028b2f027c04c81a10352338203ec30f0b2e2b8403e8adb13930c545724597862e2b9203ec9bb146602d402b811d02d202840498047020616bc30685970b7e01f40cc843b075a0cfc1ae8cd7139101f60498099029a053c4f489c9007e0d7403e4d479376094c1558257146602d408e8169008e052c6a38199194332842e14d479376058c12982ab04ae28cc05a811d02d2011c08185af0c1a162c6a28ae5061e10ec050809308862b8418a83ad06ba2b6a6a2c11d1a87011c0294a73856a040412982ab053e2a4a2ddc137194216ea080c11d137605a40238a73145a04042d7860d0b1629b46a0c031009934d608e82030c8d29ce023811d02d234d408085af0c1a162c08e8169008e191c0268203006229ca69ac11d137605a43238203146133ae2a6805900b633aa68cc0470b7929861058201158926ee4dd818314c22a92537cc5f15fd29864dd818102d2028404f8099008e15345498a4b14de29845458d1b03c2078c013833d1532016c54782b7040a324a530c9bb1a2a29bc5308a4b023a06045498169008e016410585bc9a2b00b401789c11a2e2782537c54d14dd333615b822894c333644dd8a0694a711041d049db813e026464b81c514a628224ddccd9030226ec507820f13fe34d428f851504c6011c2a782bf141a0adc3358a60937734d40c18cd902d2011c68c820f0c8e333408e89db14ca345c4dd805519a6175c3028d1499a7027c04c8c97038a294c5274647808e334c30285d7038a0034001864699a7011c2c985b519a534fe1bc8c80999333240e44d199a6a06040b480471a32295408e804d0b1618342d781069a7b153414d88309a77317c52d4d39808e04740834d359a6a060466c80470a9e27fc507820f057e34cc15b8a611a6f0a9433b4a6199b227fc0c08a0f056e060c50f8d3702d2027c04785a10c1a178c11484ef14c134de2a6837518be284a69ac181008e095c68c8a55023a01342c5860d0b4216bc69a8203158934d60c08a55023a05a40238d3513d202b40814d358302060c5738169008e345c4e48055011e34861ba8d209a672b1412b8a0c8bc318142f04d3194860a2c56145f18c1617c2697c0b719e5311604783a1188a1682696caab05162b12666c119199934ae54b8196943728a450d4d298b1e166a080c0b50201349e02c81d49a4731d405c81669a2b16a404783750d4e296a673c04702da065c08088e50b85333609189fe8b3f17f42f7859e94c33364050818309d2))) (q (ReplayFast.packedGroup 6 0x317c1c5825515922aac6968a8f0b9e06a445284d90966228c568c53508fd2aee2788a829543158456a4a8780ae011c04785a50c16174c2d1860f0b72168430685e30b1604cc5458aaf0356014423c80010006138c09d81c509de0a64114495795ba12c44ab4a5b8266015c0238a5a950715344ab84d712a529ee2b084d18a9a2afc5898c5f0516134457f4a5b827600040284a4b82ea05dc5734a299992023a50bc209192d26ee1be8ae0936f183c2fa467f88aa10e219dc0630675177e2a6837106de29ba0d5c047011e1684306858b00a2000c16241338266292c09984cb035615344db8c5f1a3d04ce0d582a702660a9c1cfc21900fa32fa099c13303560e7c2a6807d087210ec02b8a93158a2b9452a8c5f07d2095467e8a2902d62b745078aaf0cfe0c9c05a81a90aba16bc2d9860d0c1216fc2ef8199026207624dbc28d0cff04cc0d58057008e0fa45078ae5016a05cc0908cac8bf3086467a45978a9a0cf6031833c873f0e2409941ab8a9a317c0d541af86260e6a0d5c1ab02ea04cc0d783e914262bf40908a130416177454c41af826606ac0d7828b064e0a5c28f85150a9e0fa4131867f1a49014e0298a97033906be0d5820b02ea04cc02b8047011e168c2d2860f0c16176c2d8839f035e0fa450980b5198a040a1cfc1ab0416015c0ba8047011e169430585b1026606b41cf820d07d2284a207c047081e02d4081812116210e7e2a6813300fa0e2421c843b0356082c02b8175008e023c2d2860b0ba616c42d1860f0bb6168430685f905160a5c212854f035a06a40ec8325041a103c26c84e309de0e7c2bd83a5057e220c14f8c968af733b450b44d9808e29da207c3e9144508360ba8057041906be145820b00ae06ba0d5c54d18be05d409985ed0b2e06ac1bb83e9136e15ec12b8a5b1a6a2b220d5c5970426015c0ba8047011e169430585b1026611ec0d681ab07d2083450941ab826605d41098057008e023c2d2860b0b6206b420781aa835b011c1f48a07016a040c0908aa0835701841098047011e169430585b10b4218342f182970a3e14541f48263106e13640ef81e30446089c33f84cd058a06ac0d644d98b4a182c2e985a10c1a162c02380270342071c0e2847904ae31c4501830f09b120de0238d3315a22834090810688f7084c02b817515160fa423d4597826617b414b851f0a2a2c0455489bb064e0fa41318a230cfe02d412b8a69106e04c42cb49bb95520a5c146817500ae0fa41068a228bdb0e340ba85cf07d209545458abb1412179609085dd84ae191a2e7c205041e2a3a23ec38d02ea015c1f48255151611ee1068a0884ab085c67a420d816a095c16041338a9a317c1068aff04aa2b9c099822484ab04cc1068b1306ee015c0ba80470426023c2d1860f0bb62a9412a8abf09620a2c0d481d884ab0834552813316260ddc02b8175008e084c2078ad504aa13bc2788b0708f60254051831f075e0cfc1bb808f0b46183c2fa84cf09aa0cb400882c488f701f41be813484ab0184109808f0b4a182c2e987bb03c6077c0d082c5038a11f423d825489b300c402842a781222ba2106c54d18be083212cc02d00d90836206820d0bca103409985ce835b023c2d2860b0ba60b140e481ad04b2142a106c133081a2c0469f817700ae011c1538ab3041a023c2d2860b0ba61772153c133081a2c0469f817700ae136415345e59a222b722eec20d00fa2a642b08add0566094c2ee42a7808e01840f08a99004e06841088a7b011e00c415345dd808e325a2e7c5611601136604e8133081a2c0469f817700ae01f402381e11532008c0d0821114f6023c01885a10b4a1834305858b0ba601340e2811504a6044c15989bb04ae2b72099c54d18be04ca205c58f0bb904ce205813300ae011c57f84d90702173c0ff8219042e2b545528ae7157e06a40ba85ed064e17922f6c381085b011c21682c48b9f341426cc40b15fe103c0998057008e2c1c1b78cff03fe086410b8aa515ce2afc0d48175011e168c2d2860f0c16176c2e981d9192e12cc26c442d88f213ec271440b881633fc206817700ae153462f821703fe028c0238ab3153213ec0d484e308f210b4162440b99fe08642f68cff03fe102c20681770266015c2a685cf18be011c57c8a9906e206a404782c50b461694307860b0bb6174c0ec81c508be13622e7ccff042e103467741358aa2018462281dc826704cc09881351506173c63f8219150e2b9a63fca1f00fa2a1c57382b3055e094c15a859714c9317627782288b9f173c62e82190bd9317662e838719e931762e7840d150604d4098807d13762b7410c82b3055e094c15a859714b52a0e0998c7f150e2a0c5734a8780ae01f42a8828b157e018410b81dd150e07845528aff0342083c6408c5d160d3206023836f058a11e41c584ec98ff173c2f68a83843232da2e7c40d0266015c03e85510516173c030821703ba07840d08a87150631761be8c45814a029c0fe4a8780c2085c0f080270a9a0e1c19e4a83808e2be454c838b06e2083c2768a7788f20b12513ca2315d202d4145813a93b7283c509800f065116ae2d5808e835f12c420781af03b126ee50f840d142526de51183771425237e2a68c7e8bdb15345738c5f081a2b722e7ccef081a2afa2d4c08f0b4218342c580508abb011c08e8102835f15740d7432f828a) (q (ReplayFast.packedGroup 6 0xb140e481a304ae280a197c047141a279c2bd8a8e8343153402f807d029202e40558cd90bbe17aa09ac00f14860cbc5188a39145a016c1bb81a102f204d41f489fa834301840078145008e023c2d2860b0ba6143c4fd82571452071426681a109a1143e007879e84ab0adc0cb41ad8716095466c81ad09b305e40b789fe835b0e2c12a805f19b201f42a68149017233d410b80ab0b9e011c26c8a8b140e278454c80590232040c2d986090b4e06b404744d98716153403e825500be052401284d919ca138a26cc38b0a9a01f412a805f19b2052405c8cf5042e02ac2e7804708f2143c4e380590352175c26c86050b6a06b45098257021106b628f851504c6003c0a2854f064e06b2287c9e30bea282212ac5cf001e28e4516825507d227ec51e81790bc909560078255145e06a402d8a31026a290428789568813102428545f99532284c4f685f584ae046432345ed863a0c322f5c04714462b0c554817904ae32ac2d145df8a9a017c03e8149017202ac66c800f028a011c02d837709622a2c4f185df141117a62d3808e865f003c19745df84ae04642f545a3808e288c4fc8aa90af7095c64a440f82320132194c05f197a052209ac17902fa287c66c8a40801f003c1128135001e0db42fc4133856e221a007c00f065204d4045808d008e04cc6908a9315ce29541f48a0f143602d42ae85af0b661834304858b0baa01344e3803308f2103a099c1330a3e14542a785a30af5176e23d85b987d2098a2bdc57b0a9a04cc194828b0b7201f455285db106211ec12b8a1f04fe1c0c08980b7161a049c4fa45db851604cc2a6826b110e0adc532457b86520a2c099854d026a10ac44f84250a9e1142007c329026a003c099854d0a3e1454570828b153a317c57c83750af633b412b8263106116e656281350266147c28a854f11460dd456a85a387d20afc131847b938217a2194c1350266153428f85150a9e0ca469f842d054e0ddc23d82bf1942317c1f4826315ba160615b85e888f7153453742a78a9a153c15382bf14d22c4415b81290bd209c4389442d99be2b62194c13503aa2abc67783750bda2afa0eac36d04a904d609a8225073e04d20d6c9c1057e17a209ac00f116a177c0998057008e15340ea828d011e16842d185a50c1a183c305858b0bc616e42fa85d3026a06b45708a93054e317c56e89c7065211e4161840f987a2b6a0d6c133051a153414588a50d4e06b42c08aa8835b22d402b8133051604ec00080ab00fa011c64b89c7009a094c46f81150226289a09ac00f116a015c02381d5051a023c2d0860d0b16177c099807d0a9a06b457089bb15262abc62f813515ba02542078c3d15b600cc4e48050881f018404785a30c1e17d423c82c5063e068400881df0656078c19f87bb09de0eba0d6c8b500ae011c0ea828d011e169430585b1081e2aa40d6842c881f003c45a8057008e0754146808f0b4218342f185df026620dc23d80610bb611e420788df8a9a135c26a89d71149103e2ef8057008e023c2d0860d0b16237c2078c3d00a22bdc18a8b1088f707540998ac308f629ea41bc54f0aa22adc27e8b090bb611e426a8a828bb7018404785a10c1a178c51482c504a606844e081df03c6088a268c1df03c61eea216c5611549075645a805707161344530883703aa2a4c0d4842c83ab015c023808f0b46183c2ed85b90716177c099828b027600340ea81e514da255e023808f0b4a182c2e985a10c1a178c64b84d9053e343a41bc00f116a015c02384d114c2023c2d2860b0ba6168430685e30716177c0998a9d15c206a464b84d904a6138c4e08c5c89a30e2c2688255155d134626888b50716177c102825519de2a2c543830f09f6015c023808f0b46183c2fa838b026613a4271809509b20ebc0088ca489a3177c0078a9d156e2b841078061042e07840ee81750342078c26845df8bbe08942ef800f1a0e2b322efc057008e2b140ba8ac915b2084c04785a50c1616c45628ad902ea20dc547400f8266153428f8515001e0db41b9836f0bbe237c2fc8c5f07d22b7454c85ed04c6284c14582571061228e2a68cdc801f228c11288b511460a34525838f0a9e154427e813300ae011c00782a71526255c2788abb00c211e43dd82c503c6344a007c8a3051a015c023808f0b4218342f18a4b071e153c2a884fd0266153400784f1114e275e14d8228801f003c03088a3051a015c023808f0b4218342c58a4b11be2aa42078051062e2c42207c057008e023c2d1860f0bea16e4099802b000a0004001802d065604e426889d7067e052c0f18082801f228c1468057008e023c2d2860b0b62168c30785f50bb616e42a6813318be003c0d6840f08f60fa410689da92af15341538aaf09e2317c4ab44d180ae011c04785a50c16174c0998c93038a094c4e0400f80ae011c04785a30c1e17d42ed85b90b4218342c5838f0a9e154445184fd026604bc2a684d10ac2237c5618d31001e296c45383950655292e4518057008e2b1456c81750426023c54785a50c1616c441bcaa107d220da451ccf7114622d60ba817314960fa450748a395920e2c02b804711462a4c12a8203155e06a426c84e309de22d43dd48a3899604cc2a68ab10516229424188a308be2b42558cac9040a0e2c12a8a8709060c3c189830d05922ac2564c4cb0266015c2a68ac502ea) (ReplayFast.packedGroup 6 0xd5c16582fe941b134c25186be9413128c3594a07845a091a4c5c4d30d7e15b44f086a10a4e016c02b88e10d4a15344c585589407210c19a83330619262e34b89e10d42016c02a898b0d360b741a649ff877a0f724fdc2d706990a4e14d82929337015402c899a93f301e40b349f5898612f434d897d0d7927b61f8854493d315d422649e78ae215624f1c22d053e09724f0c3bb07b912e626784b893b727041e086a493af0b5c1ed49c98a8204341f649c7885210524d1c05700b60edc1de89a29383015c02d88e09377085415743638a520d8a4d7c5730ab111962328463005126ae1de841c934f0f0420f49a3882e1a924cfc0ed04a1266e11081ee932f034c0ad49938a5615624c7c22f0529262e26189858d762604359497d80b601544be498180b601644ba497d872e0d2a0acc05700aa064c0ac497980b6016425e86b30d7625d622d84ba92af03b41ee48e18772105a46fc2151a3922d619d8c8b067910de21b88a587821072451c17f017e05021b4c4c706d1227e0bf888b8256044a441c2b702de0c9a421c3c108621072244c03100a1121e24384890a4920de1be830c90630eec1ed479f8346040432281c48f2f0dc42ad4791825603c23afc187022517d610481a900b2012c65a8c9f0be91d5e22c84708d4f00b4026460f8312183a33fc3bb05dd19360cc806b0b321702275c38d09d5183e10c8c488c1b2a5c0cc460b985a0de46154609868a01aa303c443033118161be83ac8c0308bc14745ff862e350a2fec235052117e62ad8cba89d7086427545f5838a17ce12982a88b9b17346a145ef8b1e01422f5c52d0a4e0a1a2f2c1851905177e10c82ae8bb70b2418e83028baf0ad415445d38b1e0132205c2c906050b3e2058050859b0b3c16685248b9f086415845cd8b1632bc08145c5806e07ac2e245cb85be17261ca83468213175462c810888ef047423b4053808e014a2e2c05519a10b1602582c48b73012c51445b782da32322dacc4d07d916ce1688c568b630dc452945af840a3332106c20f041915760b6855c8b4f05b469a425980aa09622d2c20919c501460238050809b011c026404f808e013a0e2c04b038901b602a806c83af01640eb413980ae04e209dc057027501a602a8068865b016c19641cb8096072a0e4c04b03910426024810882070124081410580920412083c049020d0cae02d832a80d7015403545a3872e0d1a0ecc05903b1168630585fe8b0f182c2e5455b8c1a156a259c60d0965160e30685f28b0317bc303457d8bde17f22bdc6050b9915e630486008abf18242e244d18c1e1342287c60f0b91004e2c3801289b3160c00944d18afa004a259c57900250c9e023832688fb012c50b4477816a0124661413782d604da041c05d010501fe02e807e84a314b4128433980c60ce20f0c06103c1076e03081da83bb01840ee41df80c2077a1eec52b07b9107e2a6841e8843153421044238a9a108a20ec54d0839020602e8080885b14a423b43e18a560f821edc52b07b50f7e29583de8287017c0a1414180be05020a3c05f028d103e0958d2e801f003c4d34409801e266a1cfc00f13150e06007897c86c7130c2ac432f82520662193cd2b009904de02b80af029a04da029c443062e014a163c4c703ed0a9e2ba8c348547131c1b1428d88720f0421141458c1a16da099c05503d600dc034407d8266068402d812f028a3364007851f0a2a153c4cb899312fa08140248179057e261403e82b71a36078c1318c93064e160203ec05b19b2003c4c9897d130a01240bc82b700fa25e40568117051a060c4d5837519590a360078cd912fa01245398cb880fb003c4c789930a9a154468b80b912ea07e463a81e70f2e1e740c18791096601f44d541338266071e0078980826704cc0a4c00f132d023e04784f1058d04ce007899f0266071c0a44289801e26120e3c5cf001e262c0e38377001e0cba0e3c00f135d0526099814882eb012c0e341338266018410b81dd03c607542e7817500ae06b4007898b130a012c15b8c92835b003c4c94133854604cc0d0c00f133d04ce007898b0a9e0afc0d083810b9e05d402b854d009604cc21c81ad051606a41468289073e0a9c10683e913fd0e7e0258381056e222c192832711060e9453b84e2865f08341f4897c851b068402581330b9e153c15f81ad05160a2414682a78a3e1454193888b07d2331a146c20d07d228320d6c54d070210e421d854f057e173c5558a4f056e0a240d6888b064e11f2144c51f0a2a176a0d6c17500ae147c28a81310336171430485a7011e0c9c2dc88428267153c15f800f0a9a263c4c9898518860a2c09941a1801e263c145854d0a9e06841c6867e8343153c229800f0a9a310c4d589a3130a110444f4149801e26bc2b089aa826b1d5c14f875e80fb157c1448408801f003c112839f001f04d4549800f026a193403e816d14a901f609a800f0c9a28cc2a6805f00fa052405c89e9023223842c5860d0b5e02ac0238102826b153462f81ad051a04d466c84d9035a0a3409a854d00be01f40a480b919b217e40d6828d026a003c0a281a1065e10b41bb8327054d0cbe68d805b0a9a017c03e8149017202ac66c8047011e16842d2860d0c16162c2d885a3065e134468a8a07081e2782268c05b008e023c2d2860b0ba6168430685e303c6003c0a28227099a)))) (q (q (ReplayFast.packedGroup 6 0x1a442c5800100992a2e0d482c4950f06dc1264a838412336a53dc27f01e129de0f48b3494e718340804a6f8a060922536c20f0bb929a65a5816d168d299601685bc94c304745c84a5b8a5e158a2fbc1a30bed29560b98c9c88eb11d41804a53898a15620e1c1010b16070c2ad4a4f8a6a13542b141098212072a525c29f18d117de10182c48be3068c10881748bdf0e6c195c5ef0bf50b9e1b7834106560b9c2f885f69487313c1864a4187160c3221bc207196904ee206813a85ab0f0c16a8524883310646304333866610da51ec079098e0d9a51cc0b918e528ce0c782ba946301bc0b14a2f877615042924a2d85c228a622d846c944715041f6409181220864272407f82c6058401f807e943f11642364a0d899a117c25a41f9898e01e40fc4679853e0aea334c53908be142a321c2350c7f0a940da463b872a13ca312c39909e5187e1cb84448c330b8c2364615897a1562154c61f0c320aa431f82770c7609fc30a82350c4a190c32ac0d104911896509862513c118be116862e8c6b08b41244625803a005413f827701e1187e30f86198cd209fc13b86190caa08b450986250c5f0334124461f942609fc13b825d0c3e18bc0e886348ceb06dc678462f8c22007400a80f100c218bc5cc8b8f023e2e8a317c61100c218bc5d7811b17ad18be08b81251771187e00e827f002a09dc078825d00ba017c33a81d10c5e19e45068b6316ce045c30f462f84fe09dc50f801d002a03c433a81d10c5d28360f38153178d19e602e805f1692079c5ca467580c2283433a814f02a22e6233aca0d00ba01845a8814d16dd026604d809900c60acc03e462f8c5e18d2336c3f30c6f0ee41e9462188b6074419284ba8553017403081f484bb288c336825d1426007404c811301360aa431082850c6d188609586208cdb19e4336867901320074089825d05060a9433a4a0d80ba018402f8b69178a054c5c9466d854a0a6c3364a0988c21492445c5330a8d1aae0e884b68cdf08d40da462f82621aaa314c45b08dd097604c8a1f142619e404d888b04ba18bc1598a1f0cde0a94310c05d0c4228245cd815116e1188602e805f1419097604c888b142619e404d805d00be288c154825d0c4219b4098829b1419097615280fd0c5214cc11a825c941b28345e44a27846a04c46844a238132007413f81128c5308d4098829084bb18a414c825c9117007404c888a943f018c02f8a1b8782108a12ccd2904b1285e29685589427017402f81629407017402f816489f30e3c27c46798cf2280c343467994261954334822d003a026408980fd0a6609fc33c825c9427007404c8279022528365cb815316d528260a6814f16a919e633c829f0cd1280e00e8099050a044a0dac1d1051d06ce0d981b50a4927ee02c820111f917b616485ec93eb269c19e49db80b60dd42ad49a3841e05f465a4913879e0d044894985834606e24bcc121020d255e0c0814085a70f0c1f382d30a491afe1dd89568d7b116c238434386860d045ab46bb84420ae2359cb5d02422d1a356c1e51a4d1a96258832c8d4334a4034469b80c208540524697815a02d45a44691809232b232dc1a503d2349a324c4670a7e14920ebc201034a07940eb463389e208a2183c383060d18760c0821505510ec60e884cf17f90bbe22c846e81f702e40a040f581f6005c07a427d899e15920f7c1ef04fa1a9402b805b00aa238435089a305de0f6c4fd869a86b30ef41ed427d8a9a016c02c86bb04fa12e435e427d89a61afc293856b12f215620f9c0a7076107be26986bf04fa15b435681ef0d4207cc34b83ef13821a942b586bd0732276c2b7869100aa11242228193084a18cc20f841d02be2e2c1bd830785a20c3213ec3070d5a09f432481f3018e1a5c26986bf0a4e07bc35089c10d4a15342ac84c506b20b8435941ef83de20c2183c30704fa1922183c1ef09a61afc2938a030d6613142ac89f50a3a0f6c350427d8d2e07bc0f980c7141a1acc183827d0d410c1e4d183da84fb134c35f82e107ae0d241fb865b04fa18720f7c30703de1a8417b89849407260435d41ef860e07bc32484c705ae07cc063869713ea0d6435649f589a61afc293856d13821a944e9c54d0ab107be34b81f3018e0b5c18381ef0d420d6435683d50772280c352498b8ad615621acc3ef07ad07be17b86b30692196c26986bf00aa01640f782770d2212a411086bc8693015402c81f1836e07c2183c69b05ae016c02a834c83e727844c586ad069207cc1ac89f5098e0bf617e801b060d0d660f9869713c21a844c586ad07de134c35f852700aa0d6417f89d30ab215ac35e839917160d441d5435983e61a5c4f086a113161ab41f784d30d7e149c02d8afd1426156434d856b07260eac61441f38d2e278435084d30d7e07cc1708a0883e71a5c4f086a113161ab41a483ef09a61afc293805b00aa01645788c2517062ffc0f985590ad61af41cc8c2706a60eaa1a4c69713c21a844c586ad07de134c35f852700b601543248a0d0d660b8450b8af1184a2e0c1a485590ade15ac34886bd04420e6427c434980b601541ac869b07260d2250bca0d0d661a5c4f086a113161ab432483ef09a61afc50b81b704f6196a50bc05b00aa2dcc5f5804106ae0c1a509c4d30d7e149c02d805515fa2e142ac835d0ad630a41cc86bc941f029c03f42ff8082) (q (ReplayFast.packedGroup 6 0x14fe29f8cc70a4924de69689369a6b0b2411e4d33812a024c1574d318fba07444154d2f8f4e0fc43d2423d847608f40144cc7847e331a670c7ab0f820fbc3da4cc7848200a2390c7210e3e0ffc478472187f20fc43904a9d8ac615a429a88b30536238a547c04b151d24de44682a5108922fe54e8cc719c224da442c29b0acd201640288628fe31fc446188cf07de23623f8c7f107ea0fc445f483b910a0a9441d4d2d853e0a6c41c4d2b85360a3a694c0bb017a14923eac29b1669107e1c98d2887930f2420f47cd8f9a0a943ea4d2985ba0fbc61348b58ae20e9422a433186ce22d41988c4a8d9b34a41fa83f90d9934a63d284010d9d349e2b38d25884a1142690c2d710610ac604a80930561347e1a085ee9a1f0b8c6874d1d8f9206dc4164d178aea115268ac425082d0b4e29282d3090220da689c29f0d75343e17088ec89eb133427a43a7874e0e8c0524d0988be12da683c3dd192a21e2682c53d0a4a151623385448c530ba41ef459f8b3e0e6a27ac62909ea07946744d0180ea059a67fc4250acd1af619286bc99fb0e5c224492987e603441e948ef9252133c31284ad11dd33de068824c99eb088415e4cef899e33a2537ca6f0acd33b60db846f848e141c2374ce988b612da673c3b50dc93396068863488730e2421c4ce3807e03da670c3fd11f11b460ca86d098ef0c8c63b4c8b9916249266fc04102c933761c98c5699b7133c5cd4cd78442133c27a4cd5870a0ce2669c39719850af60ca82bc99a304bc0638160999b03443954c33877230ca54eca9d198d33261f883f507f21c8254ec3f307ee2412402c87307de21423f8ccc911911fbe3f787fb103a0fbc40547ef8fe22a741fd87ee8fe31fc41fa880499930fec45e485b90b60fd44254cc78e821cac1f7873a983b117c26684b697bf14dc2b14bdb97b630742218bde97b710fc21e8bda98432f7460d84411841331616583388a5f10042974c5787fa315a661c4cf09e532fe26a84f2997b134c4a54cbb89a624da65cc4d312b513fe26784b509fe159265bc22109e932c61658336995b10a42b34471836e11c2655c86f194b31343df4ca38a7e11a42924ca18c6a21ca647c2f71061275e22d83bb13ad11c61258c8f08e1327616f8a28992f010c1804c95818e18d24ebc9d708d9323e16b80c707bd323614f82b899170b741f78ac499030b8c1e84c7f8752113a63dc2e307a931c625587f698bb134c3b74c57832a1122627c1b70c5131360db8a068d7b0b8c4ba834d03d21af2504c53d14113126033834c988b116c30c4c4386f60e1c27e4c2d86f60ce2284c0d307ab14241ea4c2b85a20e0c19c4c298aea1142612c19108912ffe05c80f097d714ac4e94b93804600940f080a30679027e04f80a117252f5e06381ce979304bc4c74bc7804a006c07b4bb9845a092a5d7c5270ada15625d1c3c300512e6e29b829f0ac92c4e2b88b129733134c3bf4b9789a622da5cac0d3039d2e4e0f080270679240e1f883f512052e460bf8b8f817e050a5c5c29f0fa10b5616a833c928b0ee41ea493f928a135449f4941899e135c4a04b8592c610a44ac4b8381a618d25b9c42918d1262e293898a96e315c42294b6f8302058a1b5c29b11610bce179836a96cf141c1244b638f02034c4a44b3589aa31e2589c3a508a52c460698248961b034c1264b0987de0fc44844b0787de0fc44874aff89a620aa555c2a51a052aa6554843d0886298a1e9c3d30a1314241244aa994be11045854a9d87de0fc43fd4a2f87e20fcc37449a38a6a2a72173c2c305cd261616f8a1e913f012c4d1406d806e01b235ac04b155104ee0bb813a8d3f14ac517465980622612325c0351555173e0c485ce899302fc44f434b80ae153402d8cd4828f15340a380251962028419e818100f90d2632c834b0c960d2419f869f099219641a58aff0c951a7e34f864b80aa0164360864b097a07c435a4b0180ae01644c74aff80b6016424b81ef15fb117c25d44c98992016c02c84bb08be12440f7469f898a130434ec9810d6d192e36084c10c950d2e32c865d00b60d242aa805512fa0d2c357838f08a9105e1c7844c876f015c02d83b7077a105c351434980b601641a484bd09861a6634e84b90d3d0d261a48699097e1adc32e86b486930d2457f84c715f92bfe4c0864a95fb260434e465d80b6016425c465995fa197c25e865d1302196257ec65d15fa07bc4c084910cb12bf632e805b14192be605b8017004a27841814a6d823a29b257bc123005e220a578c38709cf085c2734ae9831210e235ec2e30d791a8601686a095cf0c5c22183a0820f31ec0834ae5877a107a07dc18301f5151623480288a5f14bc2a24ae189062902350c6a100990316062841b18e52b7605f8cf289cb00bc02644e389c6028c2724adb8a1e174256cc5310a8d142e116850a95ab14f4257464d806a1932568c0c713c12b360b686909593094c30e4ac587720f4255fc16d02052aee4f383ae956f02b4081458783d6068c10185c5156e0ad42cd8587193e26140e2824504a60a1a55bc1eb00d12ac60bc8a6c955f05b4193460d82da18322e9c5d30b852aae0a9806a955301640d484d08c9b054c3264aa584ae169a306c11d0c1a0132036c1eb00d916ae2d58581085d2a860d181c4953b135423f4a9989aa0a7c63c4a9383261122547c2030ab6) (ReplayFast.packedGroup 6 0x13e29685270dd2126c01dcad90dc500ae13f811500761fc42f7802b015a0844201804f0b16330413885290a4e14ac257814f079e23e44458848829f11e454a8a790906053c6104403862a0c5c57642118bde00ec05687f1022a14a42938211062a12bc2418479152a2bd453c85f10c8a1392108c11500761fc42f7802b009e16442bc858b19820df405685290a4e14ac2ab84af090611e41088a95151a0f3c47b88bd0806088421d89c88423149c295814f02ea07240d18a79079e222c47c414f8422080c56b412d8346042e1018174815b00ac056852b0a520bf41ae80c702ce04b41a8833f022a14441f4810b083a2e3c0a7804d0b1a16442cc855f00d626e419789d4815b14ac29482fd067e045406385530a4e14b43af8041025a11540b383e90fde244c056831714ba273c58281710c9902b647880d30ed100ee2f7803b13320f3c4c387f10a52149c2578479005614ac2ab89891322012c10181a302ea17442cc8a2506222684056897303fa07ac03682df0f6102b61be8553014e0ecc1d78353133a016c16184d1015a17044bd4a258a4e14ac26988f893931e941d983ab00e301c40fe403b930e1fc42f785290a4e12bc23c852b05fa0cfc4c489910406068c0ba85d10b3201b44b980410bb500ae294852b005600bc01d85db133117be08a80c7025a17bc18f8a25063a0fa44e48a5714f22bcc489817114e52896293855308aa031c096852b079e0fa465d8913955228e452e45ef8296031c096830f063a0c7c1f48913067e17bc4518a248bdf298c52b898314ba00ec55485ee944b053451c897f147628fc01785ef86e217ba489c14b0a2230ac20e8b911226053451c897f146e28ec51f8a35005e0dc468f49138a2210742958a6314ae29645128a5d081a244a51cc43f08862c124e4c31d13311fc63f88553139211424f1c553086a11424e4c0c707d204b23f8c0c7095604b42958527021a201407e852d0fde14dc13f89e30fe126d629685270a561fbc2948ce1036e24be49e8b0912bd1dbe1fa876e91cb240458488f28edf0fec497475f8a5214ac20546118a4e14b437483f70ff5174e37481b70e8d17163b780d10ea917061f484508217042c09645bb8e92034441345a18a6e0a942b2459d9a9630ba22ec31318150f9e0b9816b02ee2eca1ecc23104910f2e1e5810085b70eec4f083db00861e42169c3bb13910a764f0804307b507a61528235051d022626784b680170e340444005800a01442ca857d0b261624005837309e218cc09c8ae7053a0aea008c1eb002200142e885990a1e01b40de845d05b611b20cfc1d7099a2a0a0cdc20f0391053e0a78a2502a626d20a7c151029a26e205dc575057d022610c84e880d301a43af814f056a10ec04480bb025204745dd40bb833e2c8a044c089017604a45db4089826617142ce80890abe066a0cfc11f167502ee599811f164102d62958c4080d301a40a782b50876067c01685d280d3053c0348a1304fe1842034c57513c2114422a85a1086210d4164837f18b60ad421d814f033e17042cc85c311ca1d7c1ec852b147201a405580bb157e0e04169406980ca058c1648043005202d40b68068816b0b24021802907020f9c2dd8b2080d3040c00080b500d229ec1f38b2b03d22ca2190c32108a91d7e2ba89e108a201940c380b7008604ac3af8265086203c464c81628b7700dc0998a7700d111d62e9819e832f05b408e8196829f053c4f043cb8b76088a0a7c575029614ac68b83cb029e29ec021855906b60c3c164847494f7051c0e343cb84ee0f2a2d0c3211a2d0f2e2ba89e10086053c15a843b0796168454b82bf081e29ec58e8bad1abe35842c84a7b93c2010c0a58a7a952f052c08a8bff165916864f0804302960ad421d83cb0b4229ee05c8a7a8b4305b407e8043029e2cb454b819d0b8616842014d618af2100a596c14f0296045407880b7165a2a5a3c8c0b70f21357e016804e965b04a408f8b1c952f2cb45d6802d02da047454b819c998b0dec6624d5d80ce1b5a0a0c1830281356e02c805716d1023e103808e9ab3009c0128243059930860d1817497b72f6c610425f8092012c12f4d57898207da55bc8e5156d35561b7839c8da7148c28c83ec87ff0ffc36983f10d9d354e3da87c107e61b5a1ffc3ff07f21eba6a8c1cd0c0116a62b982be83e70d4c0f944d9858600f426c43e787ce0f8c0d94139808e16a2057c0af02d604e2197c43f02e20cba5dbc11d176d065e0cb8a97952e013a6a7c2350532096a6a6cce91a9707340fb4633840e18ca6a4c07906d129562b684508387012c0e14933862600cc02745d58baa1644026800302e9240e02b8a5491eb10c448188f507f624ca64dc10f0559212e64d858c8dd70a6c3754805909620125b7cb6f1375351e02180f69a4707444c74cfb83a20a4a67cc431134d2ec60f282b8973b0a6c14843c999f201f209fc13f079118262ac8d2302c500e601c8608964b05fc05f81129637058c0b3805f191202e467d804300fa0b2c0144337866e118c165842c94c32c945ce8a6116352c965978b2502462ec2597c11702322cba6a0c21503c134c6698878a9913009c011854d18e63224050885b8b2e01f2425c85b07f6212a69fc21909d934f61c4830c9a7714dc4f14d2d85360aea66accd50845310e621833a9097212442583f110a1))) (q (ReplayFast.packedGroup 6 0x32d423c85e10b1e044c5ab82c902ee0c1c520830d16b22d8405184b1011e076415a829b0bea2d520bbcb1516a62d3c1878104822700cc189805080c705dc0318113030f06c45af411387d229a2031c06316b2016c1be801516a62d3c101808d030e26f4089838c830f2d4c5a7820300c62d6402d8b15002a0df40c3847905662d72089c01516a62d3c1018b15008e02fc04682c50b72000c12982570b7a044c5a3421982f205f44894063843211e45b0806316aa00545a98b4f0406001c45f8b4680c70df458a8b4f011a1a6c5a8831f060e11e44d18a8316ae3304019858b00a20c545ae401580c62d6c00a842f16c20ddc5ac8219863e0c1a031c21916be2d4c5a78203162a10641608b5506e60dbc5b08b5900c6183a217c08d002a2d841bb8b5911ea332a00ac21916be2d4c5a78203162a10641608b55002a183a10ccb53169e080c58a841905822d54046837106f20dd45ad8b6116b20864665441987d22d7c1b8837916b605dc5b0439d8bae2d2a195c1a3006201440de828b8af6164a0d5c0310c89044e08a8112820b080c05f808d0b1e327c6a18105022a1acc129811281ff0b241d084f10e6a2d82002cb5700660c5c145832b16b216542be85930b12162c6578317040602341c183070bda2d5c2178b5f07d22d1c1608b55051608a415a800501fe17cc4bc40ff811605cc0d58b48800b00cc2c58cc10b1a0c5c1018047042a08645a88b6100b211f41b9855b000a03fc35a42c1968e05e42ee42b3862a30f45ab4177969e2d4c5a584fb09960e3c046804b04062c545a681a316ba04a43cf810104a6162c2c98cc10b1205d40bb8a6d08f22d5427583cb16be2d4400f8af116b107fe4ab8b4882ef132c10c8a6d16a9040e1648734803f05c44ed4015817e007c00a802109060c7c52140c196962c545a98b4f018202342d38aa504a60acc5aa40c388f21752060c219169e2a945aa40bf969e02fc5a382c103fe040c0618479017e2d1c060825716aa05dc0608253011a0aca0bbc215137a2d42081cb15017e1acc04580c308f202fc5a381ff015605dc081438d96aa1a6c5a840c3817e2d1c06182c182da2d2a145c4ef09e213ac5b041ab80660cac1ce8b59067e1062061c025018602fc58a86b3061a0c3c5a380ab0b99030e05f8b4703fe02ac1b6838907062d7c5ac817b00b61a443598b14818302fc5a381ff015603041b6838907062d7c5ac817b00b60b02060cb15004a030c1868479017e07fc35980c102ef31642ea8b4e818702fc18780c318b2164458a86b31a85041602880030389030e58a80c1817e2d1c05586b3020902fe0ff80ab004a02fc5a48057071a05dc0608b610432085c5aa8b51169e0a2c02583e916be16045ac813b06ea3212060cb4f07d22d7c1bc8b1502ee02fc5a4805703fe0e3405180c3018200944d989b1030e0c3c62a4187835604e423c8033030d05de05f8b4902ee23c21c6c08d071a2d5408782b2871b02fc5a480ab0046180c49981d3090e0e341c3869716bd121e30180c3018226cc4d8848709da180a34bcb5902760a2c34b49338c06030c06080250b2226cc4d8848713f2290234bc1e116a1180e45f8b6083ff2d3c1048b5103fe008c0f04581870e27d2217c30f087a0dc42be858107360cfc6308407036210ba0d7c307162a10f41b8831d16ae24cc0d8858b0b2a180c2be842f035e101c19f8c60836305c45a5419b82e206c2083c257020e066a0c3c5ed16ad061651a8b5c811b2c540468b55030a06045a58b470d2e061c2dfcc590ab9061e0468b55147216440808b4c811b2d4c5128a3f168e2d2c0c38b5f02d20adc046819d087e2d72046ca3f168e05fc5a48057030e2d7c5a7820f009605a42df808d0ab529b627985ae947f28945a78257041e1e7c5a64a39830a1aca51bca6d169502360468b4f02d20284212837516b20b442ee817f13e928d65a58129162928965ae81291695072e1b782c3065904265b0837308f207fc45f8b47169e001e0bc804904ae001c65a82c1193e00340e54007800e002408448f596c202541b9837906ee2d6c5af8b5916ba0c2462f89e10862311c24984db11ea243c4b183ef128d191632280508baf045408e8113168d0f2e10081e50bae0f2a0d8c371036127e61878b4b162a2d740948d42939300340ba420b80b2082c65a41c98c8a07224dec0591515268e1a88cc48b4b07942d2491391e22d1a2eecb470d661772478c3e916bd22fe1f4856116bd1cd618e8ae08e4322fc3908cc908020fec39a436b86d62372444c8f1107e0a9444448f1853e0a6c41a48378242049c0948b8c8fe329f453c834513791da6467876701a61faa1ffc3ff1aa504460888a228ddb258c1f9894686570cac376475f94fe1d0601589dc8ddb0d046aa46eb805625da36ec0410ebd193637586ec8c230eec62845ef898a07f2154c26b05510f1e183883706cd08ce260898a828300941e3842302821072071c0e313f1032611980c90491176e294852b0bb62b1a2e0c55308a9053e3a083970e61013e40582e3100100ae0a7802b079e013c06884d30a4e14a43a38a290e9513961a980a706f60eba027c5290a4e14b402786111042126c50f8826809f14b41fa83f9009e1b72223c4d310150846223856109e5053e01582110a4e14ac0a74211824a049c4c1414f89a61cea056c4591345) (q (ReplayFast.packedGroup 6 0x12d228bcd3d0a2d17161fa83f10f4d013601781230099170e02c8201196916fe291899e8b7b060c1c28c75004a165a2dcc1cf0ec516061dd83db0b020b4a2d3c06d199e32ca2c0c2c91a7915fe1dd89e101b60b241ed4435863a20c2088c435022115ee08f8b168abb2f5c4f04135826a0a6c1528758820b041439980d30dc114161dd8c3f07b513b614b8d0289a313442e280cf019a202a268c73b0d96034c37444cb853e0a6c3e54179853217f2083c179020d121e0c98d2c88fb08bc32a44198782106420e443f89320c1a20cc3c1134e228c2da414d829a34b220bc43108a10f4614d8d0281f703ec22740e5854a31a206dc0db01ca00a21e5c16d1a710cd6295861082830cd40a0439d82da15fa0e5c3410395061e2b9818683e70dec0f940af829a02ba1c6c0551ab50d661dd829c82ff05fc64c435794b62a72029c12900a5046e08d8b2e868708fc651433d809205e447e433380820b2c1ab83008567060434d42af81d6037c2a240e381c62bfa156c44518ee1042071c33301c61ffc1568809061e0abc40c82b30756107c25182fc855b038c1ac82ad06660abc40c87ff10520e5c19e87e715263374673875285b713044c940e38686202425687f7055e0b6c40c833d0fce0d64414839918ae30c437280e30f110d66251881f095a1fdc249882308b20f2c23643438946207c25687f705c20ab417cc3d10a0a11b216dc4a910521d4c19e87e7055e20641568a9307320cca156c2af103214ec17c84a7093a124c3fb881f10460ff41f786e510120eec1da89850ffe0f6c17482db05590be641482af10320be44078429149e0d0a199c4ad0fed0be625682af10321fdc1f78809066620a41cc82f906850cce1ac849d0926085c19985ec867b0e344048417073a1fdc1578819083220a433f87ff072e0c2419e438d882e0abc40c83f107e60e3220bc281082d10be2148444883310641ce8c70883312a420bc5491055104e294861487970b5c170883110110e76157881907f60ff41c6c38d10550e6e07e83ec871b0a0c37242af89a620ac14087e704e61f441578425171631a21c5c4c713250dbe1dc863719a2104a157c2af0ada2bfa1a1c49910450cf665f8822855f2bfc24c841710460abc17cccbf10510b162948a528583130462042b3893a124c40f898510450ac629589e6855f12a457f42a7898a07da12bc25712de135c4b84257899e13544b6403780aa011c53240118346012c0f5803700aa174400885990a1e134409980c90371092e21888431346113a10cc4590c31085e1dd89e107b6082602182c9060107fe0ff8209043210ec1f88ce10936085c3e242198932085c25687a8842f1354279843d149d08260ff87a5095a1ed424d87b309aa32fc21e8a5a83ff10ec18783ef07f60e646708499197e1eca0ecc2e107ad071626b8d08838704745574113870a044a002c377000906c600c802301e506be18f86048353011c10185bc833b074460e40bd817a2e8a0c3c4c117d50616296823d10b614920bec50d0a2a0a9a0bbc39709e505ce17c83de82a3131c0fe411385960cf2084c025003603c2082c1050eda03344014105819e03443a840ff8f921f041cb87ac8187130426383ae818308244de40bf845e06dc69181d103e20544125408f9a220aba046c4c50859022e16b83231a9102161b8817d0ab5018e1ab8cb0802b193414f82a50df500261a98a0f003630b2002c2c30d4900065a7800104062d4a000c015000a02a40318b59169600245a38b15169e00042c58caf19820c7c183847913921572031c009168e0ddc042400196962d3c0048b47162a047400280a901160134031800116ae30f423c85bf0ba9022e00a8253169e022c0048b47162a1acc323408581822d8200acb4f002a00245a38b15017e2d3404785910abe021415a8b4b02da15fc2db814b00ae07fa042cb15011a2d340d18005012a0054047858b19820714129818516a60f2c5a8817500122d1c042861d038605cc5a4408f969a2c5401880090d660132042c009168e2c5402c8057010a2d445a48ac90c8d018e58a8033162a02fc046839d009900565a78009168e2d540bc8a37162900265ae8b53169e080c58a8015062e2d6c0048b4b0566157c09480c2802b2c545a98b4f020a170c004c3e916be2d745a98b15000a2d2c0948171087e067415a82b716aa09841584005801200141c48186800b018c5ad8b15169e02340478b550d362d440028479150633042c58b5d144a17fa002c08f16aa00240318b5b162a2d4c5a78015168e05ec5af8b5d0d660c5c6a185ed000900560318b5b002a2d3c5a98b1507d22d745af8a25062e10f40d7810516b217ec1cd80ff0685023e10c800980c62d6c00a8b53169e080c58a808d011e2d44030810916ae00cc18981130272162c2c9805b001233042c48b59038a0e0c34d80a516aa085c5b0829f0c6504260478b5100c2018c5ad801516a62d3c1018b15008e02341648177196a016c5ac83830d3602945aa82170212016c5ac83830bd905de0478b5100c2018c5ad808d02ee06a4186869b014a2d5410b810883532c540238b53169e080c1c18b5907122d7c4ed85e300c62d6c1c58b6109e208a415a808f16a202340d489bb16a906a61c48b5f071615845b0408f80c62d6c00a8b53169e080c58a8047011a01640d489bd13f6) (ReplayFast.packedGroup 6 0x119c079404584a2280c0224011803609dc269827b0b7e004421d827901360e3c40f807b055624dc03b8149049e052c2968be7167e314c1f28bbd0c1a2f72067c8dd04421f0a04dc24f09a614b415589370292033a030c7c301360182067c3e318a5011606784830e72011403a82ab01de24dc3d8881918260c5c59e40ef87020aac077883b0a9103be40c88bd04760fe436684f11861033e26984e88137237414f887880ef203c1fb89491862233a030c96b0d76237200dc01104ee09ec13c801b13c205e415580cf00c20bf424184d30f622ea460a8b3d182e049c070406184a208ac030809b098e07f403b8738813705e4067814109a604d200dc01104f209ec13b824f00361ccc15584d3126e0524314806180c20b1c04d40e18e96133c3a6401b849e11e429681b100360aac0bc80cf0292120424184850e3a00fc26980e10f622f9460b8bef18061fdc5be40e1855605e4067814900361204242871d007e149424180e107460f0416a882306d2077c3f38a2d11460702070c01b01f633e41b2407b8e961d1c514874705c21cea008c27b095e11e413d827704f207640708721001e15dc12282ab02f200440a58a1709a624dc5f88c0717ce2cfc2c38b8106be0d8440c40118556033c5f88c0717ba2f9c59f8203034600c40ba85d119820044287858b170206e4026810103c62eac08e807b19062ef2070c57705560384328860681c3026c0b9825107760aac296824f01c203bc269809b126e052468241d984f609e41d582170e420bf430a8549083e1ec4613409d8e3e191c391401b80361f4204dc4d3013602741d841358fce208c516884a819f04d441781d9019e0052274c8510c6d0ec627483b08ca3134c49b81488763018415586c50ca21a1c36489370761070660b8bfd05c207023d7ca1f145225b20e0c9470f5e22720ddc941127d000e0dd80030381226e44d87c2917f13ec1d5476f91ca1dbc497461585fa185245ecb41182e0c4c60f48a3899e2522444c4d3126d0766444882f107607623d8c8a3117a24f220cc2770f6105060a0843108311ec62698257126e31e43d8483b926e0fd4417c83b05360a7c41747b189a6095c4718b9b10f503ce60a8bf901e6228c3d888bd85ba0b8449148a385be0b8448a489b8c8625a2425c84b0f69200e48f880290a3134c461829f10a121c660c8bf90962308a425c947036a22721b2cc5f06c9206640c8b3e8c2b134c30a482b85c62522414c4d304ad208e3bd89511162289c43c47e78fce21fa404cd3d061a117640483ec87030e0422e8315062e302222ecb3906222cda1c0c45d167505ae0b5816d038e33641c0481f921e330c488481998360c4c60a43e387c6113a366c6cd101f1ed41fb86d690130284641461587561852401c91111da0e5c48247ff8be205d41018c108fef00442f847e78efe22dc51389588e57134c395441f923e249c4a4841f12c90a2e14586588fa3010c181445d88ba303a079c94705ba249200dc025003603ca3e5c1a30022042a3d9c4c313251ec644d81d10f611ebe0e887b487270e4c49347ab814632423d3c2570b411e9617082f88f3f1534162446588ca331c34f4545877a1db416584228a7f19242a2853e829b0f440a681ce8f2f0b5c1a7478980c201740fd424b849620c22ffc2df0bfd0236232808c8edb0ef466a8ae48bc715342f1446188c20cd22f9c52d13cd16fe2df85f28eb30aac0a4451788c2145a1f3c05707cd161e01685868e2305c43cb4007841e001a26cc05b09b117166708d2f0b8a0fec3d743f98e220fe41fa870e8e231c4420088bc856313041584071898e01c239cc30b047905ce291824f02e50c1602183048e5b2b6c0ba471585c20b7c39646298a5a0eec4f0835901c23412233c075008908ee1fa84010e7105ce314823b08ce05cc11e469d8d3a1b02379c6f3053e1c523a9c5330a6221d21f8c87107e2217a25ec4bd0a5226ba0d8c23b03611cd616b8c488dc31094370429582620a52399c30b0dc91c9607a80008e3b34a407946fb878a177a34bc4c5188104461dd81108bbf150464d45218302177a28bc4630a2d11a60d981f6853b0a74014446781de1a5a06dc4690a42119c06d83dc8dcb0d6418088308dc30c8c4d540a583120292047c08f10b51a5e070802887870f0c6824679831e19e22d4c69709a6214444a85a90d6b07a4359c1cd1aad01a64f08831018e01a2352c2a516e516a648786430f5505e626985a9120a230c44a8851054a14dc656856711fe10940bc89a68b53134c34b8571112a214415285371a4d055e14b85a880d3055c034815a8b6b16d418583068bfb0a9463484250bfa04bc572469789a6244442888950b42133c4874691899e3532306c0310c1919fe0d981de8cab283c22a41b183620942326c4990e49191e171871c8c2b244447686030c2a241231bc91111861aec3d54615872e309a156cac505ae0ab2308ccd11a05181e2968c348c0723e468789088bff0b8c45e42e985d20f6a2fdc0f113c117d62128c288be703b41ef4179825e05e214cc299176230ba2f6c07902a1178e2b884c1142d17760218cde8b9b173427945d780ce00021f3c05500b62db20bdc2e3069d03f607e816d07ce05ec5e545d582da181a1d0c37309e20e8220bc56d082d02be057884b00990e1e0908be286730e1c19c45cd8682))))) (q (q (q (ReplayFast.packedGroup 6 0x281c631837902e217da258c4d3096113a62698273121112c624c89088847134c4844135884613d407184b109d2205422d84cf1a9a28a426381350ff913d6254881a896312c4280881b01c6205c274881509ea1e12280c4d309322072274c4d309462072258c4d309522072211c4d310390d0665384f3068211b21dec3bd09a622ba1dec2730932128c45584ad111e22b400887db1066287c16b82e106be32541f04355877a108c1aa854485170a2c3c742cf9ab2325a01dc2cf0076126413986d90dc61b9c1408a990db500ee01d84a90dd100ee24b803a890b12c407144818dbe281c377409b81361d2a233c73f125a0fdc47f441f80221fea20cc4d701c50e4e1c987d2881f1cc46ae86ca87f31e6414d87a287e314a4504428b851621e214ec1490539022e267808a87cb134439243df8a521a5a05cc03f0172057c07842cf89a61ba20b2c07902ca07e20ebc1d700620b3a1afc3df06be23221efccbb07be0ad41f883e512690fc62548cba87cb23243ea889886bf0a0465d40c386fa030c55d860481870d7c0618a0e860f125c18340dd83d603721f1c04702e20dc42e1858f1a850d161a2859f0071022e22d808a87bf126449843a383ba028c42d416582ca07345e442d585360b52144c11901b9018e262851d0a2a146c28f854d0922127c27183a3044a01f403181fc82d705ac14443c3813e31d21d3c3a711650efe3598600874f0e9c1df88e3053606c41e143c98a0232b21e1c77d077e053447143bf91660efc4b7849f07850efe27783be87870efc4b683c3128612ac4b38a2d12190f0e1e183bf877e1e9c43d43c3877e0f0c2b984c1030e0f7c62183e3079225821f1c52b188201f43d58d3f04490f7e1e488b512c10f261df887b07860a9429b8187195a25521e1c7c5077e21ec4b6864311650efe13683a7077e073c45943bf818e09942dd89e112850ec65b384b6874f00444134375884a0dd430543a38a5210b42a8852487271d7406988628703004407140a586fe02921b4c4d311010d9626984d0847b08f43c543438686134c4884361893234f21a1c27306860a143944343909e00441a187f886b70eec29d883107ba0bb4404434399ca18d456888f6832303340c88c6c85e7230c14d889485d3080c55042d5899e13fc2b4840d07a10b2e5e48a1a851706dc14542ad855601f214cc1b70ead0a2e00887d284f71b5c0e8870c84f310c46144125824e1a9a08dca61106e09e408d8125163d09e641b857b1631099e2e986d6829f053c3a6425f839a3072040c6d70e6203d426880810bae1b2a11bc52b046d09661dc82ac846f08dc2c04251885223ea127c77f01a6251a11ec7b501a61d3a11dc4cf0c75022e514808b096908de1dd83430afd07fe66687fa83d3293c38341d981d617741ef41c1900625941c9891080eb01d417941b99a2e0d6c1ae8b1b188106c630881ce8317103c56e81608037150c2a385330a92006c24d880482f31cbc39b82dd0e45027638a809c82e7009437d4149877e0ba2082c14b0209050646f8162826b133c2e640fb89aa18ea079c3bb05da177c17d82ed08c903be4f08359077604242ef80f081d31cd441840dd84b21a9a060c57113a502f61d3845481371cfc19287308037006c2a4401184ce004203dc1ff0f8101de3d8860280c320ac4934045805202f405b83ec80431d4c2a3401b8a8e14c429983f08023004424f8277003609ec444401b803609dc15580110042130403d402184f6134c010801b04ee0aac008806100ee052c03d84bf008a215c33888390ce621e43c7887f0576062c0e882b919d206d44ba821d09b608dc1928c8719f50116008827b09a6018401084ef0136226c15d818b046a14dc15c85650ace081c1bc8d4f04be07a402c80c1008a1eea04dc01104ee0aac00d807700f612fc13d84d300c2008421d88b711621e6444b82bb0316026c3418685116e14dc15c85650ace087426d85aa81371af435f889c80f705242f9407780c2008413d84d300ee28cc3ae407780c20084269801104f6125c03b8a330e9e1dec022877c80ef28cc3b1406184f209ec269802100221c3437c87470dae125c02287488043004413d827709a6211444682350042355c0e6828e804309dc13d84d311ba1e8c446801111ce116c0e884b709ae125c471401b804209dc13d84d3126e004400d8963115e21cc33787c10982167200dc02104ee09ec2698937002209e400d80611aae07346338c2f0df10186010827704f6134c49b8c6704f609e4269801b0e961b5c32186f88037008413b827b09a624dc13c801a804309dc13d84d30022239c422888d00421ad43d14021926e2114337888c8037319c3864011802209ec20c40118922006c13b84d304f6095c155893709c600440108be903c60c3c1228bf3168200c414580508043134c49b806100422cd43e488e9110222e4022c29905dd0086471896f10f6344c3e2401b8936004613d84af0022006c01082510d7e0bf45018d011a690086296824f01da03a406e87d100420b2c1e483c28023006c13b801109a6078c2df847904f609142f682ab02f224dc3d88b3d17ca2fbc60186590346080c396401180360044501827709a616fc13c827b0a5a09441558179126e148c28f85190cfe01141c7807b00ee026c11e847917ce301c5f88bf909060b4443885a48137) (q (ReplayFast.packedGroup 6 0x83406f81d907ce015402d805916f2001c5bf8d330565001e02d81d900aa037c0038b89030605f2003c20d027a037c0ec83e700b601542908b7f00b601541f3817f16ca01645bc89cd000e08cc2734007810e016c02a8479000e2dd2106c13d01be07641f3805b00aa01645bc80a301420ca20ecc13d0bda31820c1c0df03b2060c0b141d9827a10e20bec561170d04f62f6854d0466037c02b805500b208340ec813d16d22dbc0be8b6a827b1534119820d03b2037c02d805500b204f46158b7913762dfc0bec17d12fa0a6c340420d80ae016433b898f0022195a0f0c68d03b3015c02c82930779037e02d805901be15ac0f0807903b107e602b8059052506ce02b80590365078635784b90d6107660be805700b225f40d9c69505261a020bec05b00b21a6206fc52702fa037c2ac40f3836605f4079409f813e2e4c639417d80b6015402c854d069607644e1817d139907661a58c890a9a01e46758d4103c201f4051833a836715b402d805500b203cc1a58d1b13862acc2c285bd08a503ce00880f2830b12a425186b682fb2e4c1e141738502036a089c147069503ce1a48bae81df260435c849f0cba1b1a076c48d03dd03ae24981ee81bf00441a440db8022198c5808684813327bc4f284f113ed01161268cf10e1a034444e4029808a113c0148831092230f2022c029002e127c21284d3126e159c29b856901de21fa014c8310052092c04c8b130226011204cc0290496131c418802101320ccc1a88331089d026600b80210052026406f814900ba0aac21982ad098e12bc07580db050d03ae29e835913c20eec2958d29030a03aa06fc02910620d742274099802e0ab401484c70a560d9c2258029098e0d9c4188021002e14142288af90a9e097401484c700420eec295829d095e14f411c405f994204d2022c017055a0ac2014c9e110620084104402387760f741da8023002e0a1c02283bb07b6008404c80ed0046005c29580291ab20bb456a4029802e0aa402f83bb07b6026407680df03b20084295802901e606cc2f682a7059d03ce04c802101e60f7c0be86e481e70fac01080f30142316a079c3bb00be0f6c079876d06aa01e40fe40f38042005c07987ab18b503ce022853d09c60eec02f83db0042008c0b98c3f0b6a03cc62d4173808a138c02f8a31004202640118c4b188e0a34079ca3d06da134c12b81c117a62f0460f820d17e901161da80990046005c022828681d7005c1dd852b0a7a0cd4234824281330ed400b83bb0132153428a8c5f00fa31f42f283ed0c1e0892011c021002e0eec29582810046147c155838300f9008e41883b513c2005c1dd853b0592037c632805f03b200842958a13004606cc0fc82cf091a03ca02fc3bb0a56017c4f080eb01be057c0b9853b10622c6c164810f0052155411c417393c2057c0fa83b5002e0a1c4f0815f11be0afc2aa81fc821f0e2c01082c5042d008624d84d3004212b441882d70f5d0086256883105ea004400b83bb0042341c41040ef899e22e40728880817b1a9445840458ae60b6a00bc271086a278405e8173002e131c1dd80450aa214ac32486e4817b05cc00b8273098212ba00bc017007f00fc0fe401781de20c43c48173008a0eec51182c9071234f418080170a9e153442d81f7042a2ba40c480bc802f0eec295869f0a7e0abc00b40ef8f1205cc0228541077614ac0878831008608fc1668301005206cc0fc801101dd08fe2a68c5f19e601f211cc1b303f505ce2528359008a0eec03183f10d3e118c262878902e61192077c01701e101164188359047e090402282c90051011611c824106b209c450985fa804700a450980f0803b0eec06f83db002f0c7413883c5021e09040128017003a008c2a0801101ea14ac02280ef0712098c1358189011e314a14accf1002905460e6829480830bf4181804102a1042608480f5061a34f41dd845c828305040fa4473802213a221fcbbf168604745f043e182ce0f840328796870f2cc41c38bb487ab03441ea42018022201a0d2c201034a1ab20f4c17106f210da00ac531002a0ef40f4842508521c0c299843f114907a62a1870b0a6212640f440158a6212b400a8705094614c200ac545002200ec2808015036e2a1c23980c705ae0b841f08700802b005429845458a021bfc3848c9d0e0a127c11d870a8a8712a42984533895a14c2143c011050d14c6269870c802b14c42638baf04e60a0400a87588a63140424c86d5143e14c416b88310d9d14c61708a1f09321b52291cd5103ed140628087268a3b10a42b445018e560a0439585010a6a1932280c70f0a020d0c267856505361bf228cc4a906851406254872a89eb018c3d944a187fa0fdc1af435b853e323427a82ba81e7128441880f306b509560b78254878715341e144e989a620b21c1c2d10706165c2d940f385ea03ca258c1a30ffd108e18786cc85d3034463d41ff83fe0942141c0310c8a0ba20ffc4a309a6127c44a855d112a23e41178343048a09240ff8491074e1f5413f88c284df05344614251884612a42118251109a12c413788c084a312c446084d3121215bc274842504a212c4460828309d2109413b87f315ca22440978aaa84a309442288900850712c446082770fe623cc26989090506339439144e981ca2242258c4e9109a0d0c2588a99120d13d61168b9b1496) (ReplayFast.packedGroup 6 0x20c0f6401f82e2054c02685910abe06642208081006e16342cc864b065e16b42c586a1006a0c9c023801f1821020e215820a803f001c0a9803503d608740418247003e032c118834705b212ca040c00702e2054c02685910abe0664220858d0b32192c19f832f0d4200d41938065084a02040f38af7043a34641b68427015e10ec04a831f117d02560548bd117b60acc600408381ae03640588246810300d40a98171064e0ae40a9804d0b1a1664325833f0b22157c197858b008e020c107801f01023032041c153009a16442af832f17d900de003817102a6013401a83270b1e011c1bc81e9006e084c15c408185a20ce202ac781099e1dfa022c01900aa1d34022814f19861d2a02ac0a3008b01143a580550e3602042b980830e8e122c1d3845f09ae13d413d84b68107004401d804500aa1c6c0408015045e12fc2b9874b08b6020c61c84710bda1b5a041c74b002200ec02280550e36020400a822f0d9602fc36b81870e7e054416340818e96004401d874d01c202043a38c4f09e628a465386d7071e03aa040cc8f008b004406f80950e9a004401d8083002a08bc3a586d700aa1c6c0408323036a0a5c03e84bd04ce011204ac0830e96006413d8015002200ec04083230e76263c0978c1d074e286c39f840d06de0c2439040838102020c2f6809b054e0734298808106460044165803a81071d1c39d874b188a17b43984081810607343a580950e9a127c0404095810607343a58975183a015c3a3408381061cec00c8d57012a1d1c16381f50e62053c032817a812b0a9c041c74b04f61d2c00880db04ce12ec22f8056810325d43a340198022027c06280ed013602d436b840f01d2134407a808107ca025404b8083067600645d38b9f03b607945d040e9816a1b5c04f80ed0136031436580e90e6102d604f80ed01361cfc39880c50d96015438d80f3021e1d1c05a84c10e9a00842e58500816b02d40a380150262071a087c4c507be0cdc0d040f3818a004406fc03b09a2073c29840c580aa1c6c2ba80c501be1e7c008803b0dae1d2c02a871b002a08bc0da80ef852e0afa06fc09f0e621d2c02a871b0e7e037c39d83b90bea30da06fc09f0136031424f874d0e6220c416b82f50b921402062c0df1a42015438d801100760314097801509da02ea062ccf9013e1cc404d80c502c601941a640c5825e027c04d873f00aa1c6c2ba80c481bf037c0638747013e1cc439d82e301de015438d809f0022037c5e38431108630b44f440ef928a1cfa06fc74b013e1cc40b0812f01be008c39d80ed18661cfa076c05504f21c6a06fc161025e1d2c008803b0dae348c298409f802200ec04f85ed0dae03b406f874681db015438d809f0aea14a41b184c30a3606e4216409f8a62027c00881cf007503ae19182d70545037e33a801481b7004414a803a8147127c3a38731092e0e9c25589850a01027e00880c713c21342043c0c702c9016e263869080b3329c370856280ab0154298405789220e9a02ac011007601540a686ca80ab0a6c00881b10075009e400875500ce1e2a004c387023e04a4593400789a600440048007004e015c02a8ad102b50026004805900b6004431c405b80b2002402d864f0952036a02dc059004e002402b805500b6184c0c780cd02a9016e02c800901b609d431e8499153207ba02cc05b01b6015402c899b03e2061202dc01101b612a44cd865e800f001c0b9805700aa189c32b89970d110026043805b0012027c051835f00ae01540ad80c7076e0f72051c9c10d45016e06d856d0012016c02c80df15fa03b405140df80ae016c35480c59a4a1052051c05b00b212e457e80eb0d39027e04380070c62036c2b68009000e18b4089805700b62384087862a810f0024003805700b6021c4e3862c810f0564004817300ae016c4e3868a8013036c004808709521b02043c009004e036c0b980870366027c24e815900b601644ba868e813f015c02c809f05261a342f18656813f194c2f183bc810f016c02c8b01010e25d433d408780122c0424f868080130024013815902e6036c02b805b00b219dc34984ff131e0a9405182690cad002602d805909720022013c00702e6015c02c86230526189a004c0db082e1aba003c0070d8603bc003c17301e609cc004800700b60ab41558027010e1904333829f013e1a041108c04813f016c02c856b082619ec4ba867c810f07e4013c057010d002602b80270012021e33b8d0b0cd500260048425004e021c5258666804f001c008809f004e19045808638813f19dc5808656804f078400484250952021c3408221057a09d430b400983c20164013809f17b2002433b81950c2e09d41558667053e2fea004c059013e009c004805516f6057c5d280c513c21a2406f82ab0cd60a945fd40df84d209d432b80d10c35031604f8087910a14d4043409f81be002409e8027018a0aac04f40c599d609d41348349131607cc0f0853b17b60604062413d8012009c29d805500b2037c5bb82ab030209d4062c0c515ba0fb206fc0df04e6028a06fc29f1a6d028e335829b0ccd027e02c8bd501be2fdc22081e0804f002400385271a36027c20d853b0cfd0026003800903ba077c051802713e9037e1bd81f306a6029c25383ac810f12640f7400980ae01645e78007071a015c02c8009179a07842208bc4800f))) (q (ReplayFast.packedGroup 6 0x1401c806b014a080c08a8d430b261624114858b008e02bc07080850575038613880bd040604546a185930b12292c11440af800a01ac0168039014a080c08a8d430b26162402380bf0b5e02ba05ec52706d102be002806b005a00e4052806d840604546a185930b12089c0f185270a5a14a4635806c814b2a6c52480a5013e01442c585930b2a32bc2c4857d0b5e16c45488aa3015e09c42e78aa7040e0dcc1d08633031a02f2057c5eb04a609841e58a04814b292408b8553056a0afc04f80510b2616542c4857d0c6616c45538aa3093613aa04fc03114d501b64b58d1d0a4e14b4274852912d601b404f8c4d02b5027e0178a8680db14a429382ef12d501ae03580051342154c2938455134a260c22184d312c901ae01c8117005a00144d0849b09e2138c4d64039805a14a4293830f007226240358999130e12bc23c87cb0dba25ca035c0050072268418889a48073001401c806b08062c0a035c039061e14a429582fd000a2a6c016855705921b741e389cf14fa11e43e54039861e00b4294852b062600e454a82fd0dba040c19f89bf14d62a9c10384f10b4d00e60168317061e14a429384af14fe11e418b8313061e04b42e8859915de14a429582fd067e01b436e89d0805b00145658991013e16442af8527005a00e4035814b02a604ac5678a0b0baa2942035c039000a2b2c4c88a8d005a14ac29680f5159604ac5678a0b14a22ac40b682b900a500e64f2802b159d00b604f858d0b3200b44f28127159d00b608a85290a5614b45e380f5029602944e2802d007201ac563833f0609029608a852b0a5a338c05b8a51023a282a04fc09f091229c204fc317159d01c600289a115362b2c53e81ab0259017629485270a5a058c46e4043950a29d42758a80800b0c7c05785290aa6149c2578479008626444c3809f13320df424189ad131204b403887cb0ba225cc4db805d014e13941d7899d067e00144c68215014a114204fc987132214a429582fd06ba0cfc4b9806d0b36327c09689888087045c04f8a7f062a29e40af80430e81027e2948527095e11e424180af013e03840af86dd008600ac00089e481c3045c05785290a4e12bc23c8483013e0c540858a95025a33042c58100813f0df40238acf161e2a7c10384b10f96174464f89d1136e029c27286dd075e2bec577833f000a0ddc55c809f02d21a6a057c5290a560c7c08b80af130e29fc18a8a7905921f443a040af82e614a418f811709060df423c852b015e03841d782fd014e041c085c991062a2b1a070c11702e611e4294852b01c2264456b8a8d062a17c45638cc106ba0b243e8858b138a04944f240e1867e05cc08b84790a5214ac070830b005600043e88107820e0c544c487cb12e500064ef87cb0001041e54a87cb1395038608b84e50dba038454a83151311038623c81a30216174466089b70b1604044cc8995135a26741618377065a134c293852b11460f3c1fb897701c2041c095897a8203149c295831502022bd420083f701b3228c4a340af82e60c7c2418479159e2b8c5878a9f040a17c43e58c9f195227442728afb06ee02bc06c8b0b07d22862038c3b3075601c4053817d159e2a7c3e589d082fb045c29580df136905ce2948527063e12ba0b1c1b70fd5057e294852b0636102a0adc203039201420acc0cb0b15055645c84cf116d054e269804482a3010c2054139853610a42088cad0a3a140c242828e822f04e40a8848d02a211ac008811703fe1fd20a8c251027212a41a18153022e05440ac8ced0f521a4448541538272004408b84990fe9045e0a98251027212a40568342816714d422c850b173618d414f8d3b057602cc27084df022e02d20a8c1390aa205441198343098a056c00880e3099e131c3f6816304a105460a8815b00221f7c3eb87830536055435d834282b7056c0af815102e604e428c815f02fa04e424c87a90faa1e4a0beccb7036e33c4267889282e733b43cd4165899e058e22d834082bf04e413981390aa208cc1a184c702a2057c42388eb19b622ea0afc15f050a04e20afc50102721544119815102be058c0b981650bfd05ce0a8816507aa03a20b2c1470685058e174884882bf11ac263821682b7054c1284159893204e20aac4a90271054e251813882a30a0409cc4d30271053e14d81b0827304e420f41479532001a09cc1470ed604e444a82f30361051e44a813904dd04f60ce8056827309ac2d4412989220a9c12f83a68227093c12440df87ea037a087ccf1116d03ce2dc875481db22c40db87dc81d70fec1f7892c81d303ac13980ed119603a4466882f166903b624c80eb89a6233a074c497119612a456c88ce815305bc10282550abe02a2031c06307bd037e1fd835e800f001c1ad40db800e17e206cc0070679035e00381a881ab001c21b40cb800e1c42042c007010902fe003819a817b001c09c40b5800e2b32058c007151d02be003889e8153001c2f440a3800e156a04fc0071969004e00380128137001c3dd4097800e16da04ac0071925020e05e895e81031e7436887b6809b12644064037943e1334506866909e60f341734035962224b200fc553057e17aa006c123000e05c40a9804d0b22157c0cc858d0b32192c197850f0b5a1a8401a83270b1e007c06a80d9001a02cc64081bf006e0ae410e842b1a3100de0b880471106) (q (ReplayFast.packedGroup 6 0x9408b801b001a0dfc0158315005a27ac4f2835d187611e4000875e805b009408b801b001a0fa418a800309f614ac293802b0a521dbc29687ef022e128454385c50066176c0af8a1115ea081c01b8a5706a601e401c8aea80370094016801b12f600bc015812b12ed006e4c88003005a009427d89ad040e012400680310876278c21883a51306318408f816d133a0ddc05a890301b602ac00d897e8063009401589771322000c01681170062266427d89ad040e14a4293852b0a5a12843f7876f01be1ec44c18ced0b8a00cc01b835300f2267401cc0f906ee02ac05a40378aae07f2019c557007d00c601285290a5600ac0a88976805b009408b80030aa6155c27e89a10622040c4cc4025934a0034294852b004a2b3c57782fd0dba0b241f4833f13a21f4450c89f1006229fa012cacf00060c1c006811706262c0c00184fb161e2bec1bb83e91432081c53f809714bd006e0a58142801b154c22880430006006c0168039001a13ec0208b0f15de00cc01b837d008e0b441ba80250a1a14441f68a9f00a233cc2b08ae280a3045406b817114bd010608b850d0a4e14ac28883150e4200ac02083ec808f125c1864041825627aa006c037007200b400d85290a560bf41ae82c90fa201043af817d13a227c40068a5e808700e408b801b000614a42958acf02160bf41648a71074a01040be403796162b4c01c8117005a006c00185290a560c5457982fd06ba0cfc1d289d5006e2a0201cc31f003500de25080dc806307ac144402d8a1a14441f6801b005a2694017c9910006149c29585570a5a00ac4bb80b719c625cc0fe898703d60ffc21183a9022d00b609586eb1349006e016801b134900b600d8b030006001400185530aae13f400d831302062bba00dc50d0a220e6c00d80031342154c2ab84fd0956045c00fc1030805006e2a9844d0a4e14ac296801b135225ec1b8843d005625dc05b812b1a8e1c8407a8ce313320c3c0a5834512e5006e0018317000b12ac08b4003807201ac002801f022a350c2c9858904fe09c40368117005a1704017849b000600dc01884f10a4e14ac29680430446080c1028aa71522006c02f84eb1551010e269805c806300e400f827104fe00142e0802f000600dc03581151a86164c2c4802d153601c41018283044614e42a3805c800700e408b849b005e007c002806b022a350c2c6850f0b1601b4023802d0442010c0018a9b050618d432c4003805a01b40028039003e1704138806b022a350c293802f008e162c269821f0a5a000c02f8391031a028a001c5270072045c24d8005003e00b4036806b022a350c2c6850f005e011c2c580430062000c26983a7149201d414140038442000c0de81a70491010e10f8a4514fa0adc27880cb008500de293852d006e1fac5dc8844805f001401c8117003e170403581151a86162c2c1827f04e201b401685290a4e126c0288037074e00bc5248a450506014c067807580da00b429c84f108b211fa029c4f114ce29142ab81e303ee0cac0e68af108b212dc52c81cb08d900be2e0802f006f14ac00d402f8a4e14ac29683a7005e1da454c8392805f031c08a8d430b2215e42c58553029611540b08af7005e18745718443080900be278802f154e2a4454484eb07c62a8a017c55703ee149c1d384f10bb2011c10180cb006e00bc021403780a62ab2017c2830a5600bc293855703ae07940d2832b0f6a1f0403d80ff046a096401b4053958213ac55e4051807201ac0638005003e04546a1858d0a1e162c66081450bb209fc138806d005a2a6c52e8a7d09a601440a5816115ee2b7c30e8ab5033e13ca028ca7d0a4e14ac2ab852d0ed2088415b823d0cb22b7c0fb861d1476148c09b401f80da00140358039022e00b4293852b0a5a014c017849b003e2a6c52e8a7d02460a0c0228253050e0d9400d82b5029610ec23a401f805e01442c580470aa6149c295852d09e201d45248a4514ce080c1418253003e0d940c584eb01c2114c08c801b008901d6293812302a5014e036800500d600e408b802d0a4e14ac296849b00a6292404f8a6b13be014407a858b0b1a052c6578599026626fc67180b9016e28ac5028477023a222c0224053817e011c295852d0406014c07a809913b2277424482830b16094c065801f09d627ca029c203017e13c408b850d0a26154c293852b0aae14b407e8a45150a277408082bf003e29d4131816f056e02dc0298ce301ee351c03a87f1014a31bc4634101948a011c0c584eb14022a040ac8d4481fb052c10180470a4e14b424482830b0e162c2c8859304a6157c2c48287003e0ad40c5822303ca03841ce8a671372293457884eb14b2298c4ed89d9017203f2070c9fd1442032c2758a1c817f149c295852d153629744f78a7d01ea00c4141814b04a60a1c00f82b50316065c50a40bd8936045a052c527010b134c1d3406d8a4e14b4274800500d600e401680a5040601b415a826b04520da42f3858f091201440178bb880db00b4002803900d60294293806d0bd6094c1418a7d148a0214057c4d311d102161018047017e0adc63585270aa601140ca845512c901b60168005007201ac0528203022a09c46a1858b0b26162411380bd010a29742d7806d0a4e14b42748cc1084a113c50385270a5a13a4294852b036e04b449d896b12ba14e44f64085805a) (ReplayFast.packedGroup 6 0x1a9443f801101c60644138804480a7134c3e484cf0f8d001e00384e8809b04fc00140498842000a023c41d000500d616e8116801715440fb854f03c60ad40d6839f0096080c0b582bf044a075404a400180c6008c05d828104d617b400584d305fa01dc2048035028201bc0398001075e345a000c2fd050201dc2048433000227a2005cc29084a02ec14b8c6b0502010c13f80c50aea12ac05d8c290316052c15a800b0022046c190849b018e095c023843f070e00245e182e503862d12023c89d039e202a021c0571162012443c80e50086015c2fa88dc801b0034001404380ae2374026804300a6011c022405380ba21e4029808300061dec458804300ce2f5c4ff4067808622c45ca893c80bb015c13688dc80af010c15a836b116206c40a6877a808f1dec066804680a70134008882111620dac0d84051897e15cc00c404d809a1f0c15a804910f20044410822d12d218fc458404d802209fc0228821004624f40688046805b15cc016404984d62372023c1cf116100b6260802c80870044410404190fe0a9445b4037810e073a000c001018500d600082c080630004060402d8002274a012c0011869007e0008608803300042ac401580021492006c13100d1000e00c80150006003400a8003004a20f429b8887054a09f4469401585020062006c4a911a9000e00880030032013400180190952204459a800305361f62003c4cf01c5000e00180390061000e00c800304ea006400384a910d9001e00c8035000e219400c84d5095a189408b4007803229542548499084a21b452788688007000c6768030800700540018007001a008c018801f06be0f5417185ed122d007e003800d0046006400f802d11de24aa016c929002900ae1fe8116800f000c15a80811a5a1e52001c003005a1ee400f87bd166a0a6c3ca40038056009400c84ad000200642b682b5000630d423d87588007045c01b80190952045c001829f10da214c11d886a8007006410b849900062cd40038868806f00dc4a689190082130411d894e8083219c14f8523114100fe14d83be802b00340a78014806f17b40064031805600340a788a0805b126400c402b89460062012c2730031007e254801989a6007c00c891d004a2544006802d05c600aa016c02512a228a44ac402b804624b2012c49f12b60064012891c803300644ad8031001a00ac2f687be805700ac4544019801a00644a885ed006e0bac26182f705e20b5c4ac84cf0f7e13bc45481d1005a1244271809107462b0a016c1170002133c0168c4111ae0a6c0da85030ac900de4ac84cf001a17b43df803708ae1aac454403780322544261842c805b252c1cc80eb0631006e59a805680330034016808b12b1003600684d300321de400d814d115100ce1ca8116801b0a14006401b80220034269881304ea1f3c00d80370031006e26980110952204c00682710035001617080048037134c254801910de006c23c80068037006424f84d312a221bc05983a68033006c008803e801b0034020873d09a600cc25480188083004400d800d00761c4c02081470de1010600684d3006609cc00c402f85c2045a006c4d30082003401740418036235c3bc818f1a5a22a2006c00d008600cc00d8029001a134c02489510082011c0668a870f7d012600d800d09a6127c4ad804111ae063c02380cd0086323c48e815d00ca019c3df84c512b207ec12481cd0a0e0222023c011001a011a021c00d0022010c023c52f1025010e08a804100220414006830f09a6119c1e9892c808300342978778801b006c006876509321dcc25482730eee2a643ad400d801a27841878011022a126429d82730211003602080cd00860fdc13984a3049208b40064043808209cc31788588083004413987cf003600443f086790ea100e60598006806700e425480328073006c01c84d311ad00e665e84d31152004401c84870ea100e6269814d0ef100ce01c8033114e006c46a84870eed00ce00d8011006600fe44387650fc208bc0e78b11018e27840744033807200fc3b0829b09a600cc3bc403f832600fc15d802f0732084201fc1931a5a134c4544039802204d400d83bd11a205343b840379022126454c880c806b126443440338eea133c2b2853509321dca017c4ad022d006e14084d3003e006c00888130ef222a411780170069007e00f895b115200bc018c49f12a100be3df802b802219d4409401f8f7e0044409801f12a2256424883a7033a22a200fc1b719e222a200dc0110502134c409886f00562544652801b022e008400f401b8036134c140802b12a200bc4ac84cf0c76016c48e402f8502134c0158951005b00444098ced0f7d007e26982810022007c409402b89a60a0424883a7003621bc45484d50b410096252811701f6015a00dc281003632e200fc77910de2e0c496401b89a6007c00d828112a20094260828112b2125c6a684d7074d00961408caa803f0a04269849f12b5006e008828109a6204a006c7a510cd000e48d8953043224aa000c0010956000a000c00d07d2009408b801b062a14a429580010006007c1d282fd1422003452b816d021613ec57a812108623184575837701622a5200fc5530aae007a000c025022e006c00185530aae000400fc01f09f90006012852b0a4e00ac294876f0a5a1fbc00081af014e2a1c01b85c48003)))) (q (q (ReplayFast.packedGroup 6 0x2e54044405d814e073a024c4a5006500ae24d80bc803f1094024401d997e021200bc46f0085005603c80bf00ed0026418801705ae03f44f0849f191e002411580170056007c06380150da6109412480110102292c04340098056005c00a8287002e0054015805d010a14d400480e7003a005c063801500d5017600a80db08c100ae00b80f30006005c21a8277001202ac063801500be00ac61280c28013005c24f83b502a6007c248882909c6002200fc83105ee0bec00f40238922073407a401f802a04ac2648c83012600443c8802300fd007604380ed19fe008200bc9e1094612b4418820907760f6c00a853b050a12b400b83ed1906028424c8c3a802f05242568360802b0174251826b06b2278400e805d191e005c02e8015002203c424f80c700fa20c408882ed003e038c232401f8aa2153c32a801e80fb005c00a81530202004407f807d010e04d42748195005633f203ec1cf00de0ef404f8cf500d900564f083bb00ba0b4c1c48c8f002a016c05183db00fa0b240c4808e802b040402e810d0a2e0eec2a080150456031c008823704920292080c4a500bb09cc02e40ff8122073c03840fd801a28a402140fb8cea010a07ac0f5010903e61ea815281ef02f421740f5801a20a468440f384fe054a077c135145e111a076c081053e021a075c011010d03960218491094a02140198cbe81770044014405784d601aa001cc290502004400180eb0051000e140826b01ca000c24f804301c22a1c02b40038502039424f804301760044048802d001a000c310808281d71094070857501de29ba05dc42500220a0407080bb052e062468680510ad2001c0e780ca81cb0a0413580e500220204070806a81cb0044140842501ca001c5ef40e581c218d2035c06b0491038e05281cf00cd00c6018817881c30a040088ad101c209fc1b240e184d609fc0638161164a0a0408d815281470e1405140dd84d6020206dcc2b055902d62128046801300241c38bc3023a2d12013c00701690086014802d004213a435d829b010500860148021093e010c06e8027012231fc06d834f071e2dc206ec029005a008406e84e9044213e422740dd96260086010808281b3027402340218042121c09a40d787ee045a05fc399022d02f61f781168147101c19d40038862000a04ec3c10005016e2a6800280b3128c05f403188d60272014c05909d2020c02d84c1001a10640428029000600c402c84e90016016c26e84db010e0a6c0f180a3026a34b415c818d013500a602c84e90016021c14d8029026a0f2409c402980b213a400580d9008600a42238495145a045a02dc05909d2002c04380d90086016c0018083001a0a6c2b28ca70a0615a42068b9c80b7003402c84e90016021c06c804301060a6c65385650646035a02cc0d9008613bc02d800d000e02f40428535143e038402c804e81af15a4281842501ae0a4205ec0dd017903862638d4c81bb13bc00380d90086003465383230c7628a4661809105ae0e3c151405b801a03640018043099e329c192805b0121023617f808c81b3127c27480bf001902d605a800d01ba003405a849101b1037e248804281bb001c684808481b70b7c08b40d999d2010a035c22f045a01aa02bc63500ad035e09784208033127c021400b8ae61304005801880bb00344eb8042801b0044006805d148e2e64071814d172d01761c0800d148e2e5c14d805c819f124404240cd89a60362021c4d30085032e2698154818b134c07640c389a603ca060c4d3027902fe2698128804f134c013405589a6015202fc4d300bd02e6269828a816f134c1fc40b589a634c2059c4d31a3902c62698b62809f134c02740ab89a60702030c4d300c1029e2698768814b134c33240a389a6198204fc4d31119026626988d8812f134c48a409589a61eb2048c4d31001022e26988c68113134c3c0408789a61faa041c4d30fb9020626987d280f7134c3da407989a61f2203bc4d30f8101d626987a280e3134c44b406f89a61e62036c4d3117101ae269883880d3134c44e406789a61a1a031c4d30d05015e269878e808b134c3b3404189a61d8a016c4d30f15008626987548037134c4a4400d89a600b400188b700821dfc0068947008a289c43f400d80360084006404589a622dc020877f172a099407140418702134c0168003003600044b18b85008225c445b86a510fe073c01b80c7124a0e5c30f83e10dda09b4022404189a622dc0168003003615cc24f804300821dfc000800b05b600944b18947124a0b8c00880e307aa1a94022826d10fd01061c084d3005a000c02088b6801b134c016805712c600342b981170006006c00582db004a322c4a3405789a6006c006827701c622dc016800300021dfc020c13102ae340a006c4d3116e09dc071822f00821dfc02b89630226134c45b802d0019015e2698041116e00b421d80568083134c4b88117005a006c0008963170a0e642228b070046251a016c4d3008200b4008806301c500b626988b7005a09dc00d803701c500b6269801b005a25c4020800112c6251c45b8925072e0044071806700ca0d3c0bd8043094a00d2033cbd702cd0106269801b116e005c2fe887e8037134c00880e30f8e006c02181b7021d006e269849f12e209ac020801a80c7093c0e788b680bb134c0d888b680af134c4b180030efe) (q (ReplayFast.packedGroup 5 0x1c12280c5094a000a002c22f049203840024003817e0072000c007000a000c000800b077a019c03480150bda17bc00b8073003210bc222809d084a011c02684a5011900661f980f2802b000c0058069000a00041de8007008600540388017197e02140158445084a0064214832301b1006617185a2802b17b4001400b800600dc0018005000209fc00384ef02a611f41af80cd02ee025a001c0050006002c00e800d0036006400384ef0016030400a401d89220074003401b8032001c0a5806900de0ef403180bd017e112422280f7084a10ac04e80470646003426784ff097213dc05481e519ed0066252800a802f0ef41cb80708017005c02181b700de001c277807b000a11f40a9826d0172014c2d04007800a001c005801b003201ec03b80688033006c00c800501a203ca00dc005002203740088083000a001c005801b005900660038011000a002c00c802d0106007c136801b0101007e00880070026006409a8447000a054c077866d07ae016c25e8051009e010a00dc2a500d5006602b80048027000c002400788e601b400d805f00da004c003803708e5001e003804300da004427480b319e1001e00985ed09220214003800c8027006c009804300c2001400884e904fe03e2009c00d0026008c1534013819e001e03c81c503a201b2002c0050052001c23980b1039e01b2003c029000e004401f4007800a00a40198013003200440034019803200a414d8569084a00440104013801a007c26780d3049a011414d82a100c62c4428480c907b20ec4283803d096a0b0c26c801303a6178432d8503132e04ec2b140458aca140c588401f801a010402a829b07a20b5427f8569025e0c8c00f403380d20044074802918ba05342234029802200340198029008a02440a78070808b0124021816500890126022803300ba00a4024809100e2025411784c51a9634aa024c4cf009213ca019c029008a03a4045800d099e01d42798cd3071e00cc04c844f091e10941ab4075988a010a02ec05d0052022c02280eb013e33c40db80e480bb003466b80448053004402e8075006e00a203ac00d00ba011403a807d00fe116c06f407f80ba011426786aa80fb00340ce808480eb00340028053008a017403a8011005a0b5405b809d09fe0c8c05a856880bb001402285ed00de032c65b809e808b00142398005015e053c03640198022020a002c005093e03f2002c011000a021c04f805d000a011403a80e90bda00640454045800a00440438077013d00fe04380e9008a2e5404f4005802200140348447007e01ec03bc49f01f500661718018800b127c002804280d708d40da800c80bf) (ReplayFast.packedGroup 4 0x301c01580290f0e08844124029802a006c014402b802a006c01b8bf117ce068c6038203167e001400181e30cb2171c66081750086138c6114029808631e2009c013026a0104001802b000a00b465f8d15149d004e004800d005200fc0098009007e007401d83f3001a0be401440318e8a00e40184043802a010c26b84d5000621f2021c04309ae0e02021c4df09aa13840248047053e010c0258044808f013402384d5001600bc02880d7009d01461eb80d1009f00740018030809b002401f4049989a011e006804909aa011a024c29f0572137c024804b1a7608b431a829f057605b410d8ab701a901261168c62808f000c01940459a760aec15c816d0135010e116829f0a6a096a003c0070de500062a58000808315b4000403f800e03a201ec007118900de00382aa8067001c46d4031800e1c62016c0070fc900ae00387e88053001c3f14027800e1c5a011c00710810086003883e803f001c3d0401d850a000200dc00709961f3200cc02f143d005e0128030802b09cc0004013801600ba006c4a30001002e2568000800f0a04000400589320002001c4a9000300240088001000e13bc01380bb00030004002806f0026001c034800d00b2010c67781cd03ea0b1c0328071002e05ea000c003000a01a40008b0d0081000e0028013077a))) (q (ReplayFast.packedGroup 3 0x5e0048013002e001c00c800300160034010893b1242034401a83d680430024003800308b2006c01f86190079006e0218b9a802f001c0018028800f005c00d800b000d005e004801b0032003c0058001001a005400e801309021cdc0db8a1f002e1b3a00dc0ad0026010c006801b002a1f545cd8834803700240068015007e339401040198006002c00d80d70052002c00d80d7000f003400a801d0032001c59a4029801a005400e801300621bda00dc0090006005423c803f003621840dd8b9a8037002401f800d002a02b454c885c8027001401480090026002c100801d01ae00ea009c013002a000c002801b006e) (q (ReplayFast.packedGroup 2 0x3e00e8013000200bc00783d50de9003e001803900250026004885e800f002449c4003800a002401f80010026005400e802319ca009a000c009001a005400980010016000c00c800f000e005c43b886108b200bc30c829910aa00943c64017800e00640078003000200340098017003600cc6268025003d) (ReplayFast.packedGroup 1 0x1600440068005001e000400380030026005401c8008801f005400e80130002003c3a18ce510e9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22076 : (runProg 6 (evenMask 217) (s22076,get4 s22076 0) p22076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h92 h93 h94 h99 h107 h108 h110 h116 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s22076 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5371,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1132 7),(R Z6178 u82 82),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2262,(R Z7678 u108 108),Z2262,Z2262⟩,Z3729⟩,⟨⟨Z297,Z5506,Z297,Z297⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z6390 u82 82),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,(R u116 (R u99 Z2642 99) 116),(R Z4411 u93 93)⟩,⟨⟨Z514,Z5687,Z514,Z514⟩,⟨Z1761,Z6672,Z1761,Z1761⟩,(R u57 Z2940 57),(R Z4816 u93 93)⟩,⟨⟨(R u71 Z745 71),(R Z5968 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2013 71),(R Z7005 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3322,Z5054⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5406,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,Z6230,Z1197,Z1197⟩,⟨(R Z2345 u110 110),(R Z7791 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z4064⟩,⟨⟨(R u71 Z331 71),(R Z5560 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u63 Z1562 63),(R (R Z6436 u83 83) u108 108),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u116 Z2706 116),Z4571⟩,⟨⟨Z555,Z5740,Z555,Z555⟩,⟨(R u116 Z1856 116),(R (R Z6750 u68 68) u82 82),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2961 121),Z4842⟩,⟨⟨Z811,(R Z6010 u68 68),Z811,Z811⟩,⟨(R Z2055 u8 8),Z7112,(R Z2055 u8 8),(R Z2055 u8 8)⟩,Z3382,Z5244⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5438,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1277 121),Z6284,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2463,(R Z4199 u93 93)⟩,⟨⟨(R u65 Z427 65),Z5592,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1659,Z6490,Z1659,Z1659⟩,(R u126 Z2813 126),(R Z4711 u117 117)⟩,⟨⟨(R Z646 u93 93),Z5780,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1925,(R Z6855 u68 68),Z1925,Z1925⟩,(R u121 (R u107 Z3060 107) 121),Z4887⟩,⟨⟨(R Z890 u20 20),(R Z6052 u83 83),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7286,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3470,Z5296⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5470,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 Z1373 92),(R (R Z6336 u80 80) u108 108),(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u121 Z2535 121),Z4305⟩,⟨⟨Z476,Z5644,Z476,Z476⟩,⟨Z1726,Z6584,Z1726,Z1726⟩,(R u63 Z2843 63),Z4791⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5845,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1969,Z6900,Z1969,Z1969⟩,(R u63 Z3231 63),(R Z4971 u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z6120 u83 83),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7467 u80 80),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3524,Z5344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5378 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1141 7),Z6188,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2306,(R Z7707 u88 88),Z2306,Z2306⟩,Z3823⟩,⟨⟨(R u7 Z314 7),(R Z5515 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1458,(R Z6402 u83 83),Z1458,Z1458⟩,(R u99 Z2656 99),Z4431⟩,⟨⟨(R Z519 u43 43),Z5696,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6688,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,(R u57 Z2947 57),(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u71 Z751 71),(R (R Z5978 u68 68) u83 83),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7026,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3326,(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5412 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1207 u8 8) u20 20),(R Z6240 u82 82),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R u63 Z2404 63),(R Z7833 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4072⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R Z5564 u93 93),(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨(R Z1600 u93 93),(R Z6448 u83 83),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u116 (R u84 Z2710 84) 116),(R Z4635 u117 117)⟩,⟨⟨Z564,(R Z5764 u117 117),Z564,Z564⟩,⟨Z1888,(R (R Z6765 u68 68) u82 82),Z1888,Z1888⟩,(R u126 (R u121 Z2996 121) 126),Z4846⟩,⟨⟨(R u1 Z823 1),(R Z6018 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2073,Z7137,Z2073,Z2073⟩,Z3388,Z5253⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5444,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z6298 u80 80) u83 83),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4235⟩,⟨⟨Z446,Z5610,Z446,Z446⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6512 u88 88),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R Z2821 u117 117),Z4724⟩,⟨⟨(R Z651 u93 93),Z5786,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1946 u46 46) u166 166),Z6885,(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z4896⟩,⟨⟨(R Z942 u20 20),Z6068,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2128 121),(R Z7298 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3489,Z5310⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5483,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u92 Z1424 92),(R Z6348 u80 80),(R u92 Z1424 92),(R u92 Z1424 92)⟩,(R u121 Z2548 121),(R Z4316 u93 93)⟩,⟨⟨Z483,Z5650,Z483,Z483⟩,⟨Z1743,Z6600,Z1743,Z1743⟩,(R (R Z2875 u117 117) u127 127),Z4797⟩,⟨⟨Z705,(R Z5858 u117 117),Z705,Z705⟩,⟨(R Z1975 u110 110),Z6920,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z4995⟩,⟨⟨Z1082,Z6136,Z1082,Z1082⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z7538 u82 82),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3548,Z5349⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5394,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1148 7),Z6202,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7729 u88 88) u108 108),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3976⟩,⟨⟨(R u71 Z318 71),(R Z5526 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6414 u83 83),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u116 (R u84 Z2696 84) 116),Z4451⟩,⟨⟨(R u107 Z538 107),Z5705,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1829,(R Z6700 u108 108),Z1829,Z1829⟩,(R u121 Z2952 121),Z4828⟩,⟨⟨Z771,(R (R Z5986 u68 68) u88 88),Z771,Z771⟩,⟨Z2038,(R Z7049 u108 108),Z2038,Z2038⟩,Z3355,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5423 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1244 57),(R Z6252 u88 88),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u107 Z2428 107),Z4095⟩,⟨⟨(R u1 Z395 1),(R Z5575 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1604 u127 127),Z6464,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2735,Z4663⟩,⟨⟨Z609,Z5769,Z609,Z609⟩,⟨Z1898,(R (R Z6792 u68 68) u80 80),Z1898,Z1898⟩,(R u57 Z3020 57),Z4857⟩,⟨⟨(R u1 Z830 1),Z6030,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2080,(R (R Z7198 u80 80) u108 108),Z2080,Z2080⟩,Z3425,Z5271⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5452,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z6306 u80 80) u88 88),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R (R (R Z2503 u80 80) u108 108) u110 110),Z4248⟩,⟨⟨Z456,Z5625,Z456,Z456⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z6520 u88 88) u108 108),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2828,Z4776⟩,⟨⟨Z657,Z5826,Z657,Z657⟩,⟨Z1951,Z6889,Z1951,Z1951⟩,(R u126 Z3197 126),Z4944⟩,⟨⟨Z1032,(R Z6086 u108 108),Z1032,Z1032⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7388 u108 108),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3500,(R Z5323 u117 117)⟩⟩,⟨⟨⟨Z289,Z5489,Z289,Z289⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z6358 u82 82) u88 88),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4361⟩,⟨⟨Z487,Z5665,Z487,Z487⟩,⟨Z1750,(R Z6616 u108 108),Z1750,Z1750⟩,Z2888,Z4805⟩,⟨⟨(R u7 Z714 7),(R Z5869 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1986 7),(R Z6937 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3304 126),Z5029⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6154 u108 108),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2254,(R (R Z7601 u83 83) u108 108),Z2254,Z2254⟩,Z3635,Z5356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5399 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1175 71),(R Z6218 u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2336,(R Z7783 u108 108),Z2336,Z2336⟩,(R Z3996 u93 93)⟩,⟨⟨(R u71 Z324 71),(R Z5544 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1554,(R Z6428 u83 83),Z1554,Z1554⟩,(R u116 (R u84 Z2701 84) 116),Z4531⟩,⟨⟨Z548,Z5726,Z548,Z548⟩,⟨(R (R (R Z1839 u35 35) u52 52) u164 164),(R (R Z6733 u68 68) u80 80),(R (R (R Z1839 u35 35) u52 52) u164 164),(R (R (R Z1839 u35 35) u52 52) u164 164)⟩,(R u121 Z2957 121),Z4835⟩,⟨⟨(R Z780 u8 8),(R Z5998 u68 68),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z2047,(R Z7070 u80 80),Z2047,Z2047⟩,Z3373,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5429 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1265 121),Z6272,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2451 u127 127),Z4191⟩,⟨⟨(R u65 Z418 65),(R Z5584 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6478 u108 108),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4687⟩,⟨⟨Z621,Z5774,Z621,Z621⟩,⟨(R Z1920 u117 117),(R (R Z6834 u68 68) u88 88),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3033 57),Z4865⟩,⟨⟨(R Z885 u20 20),(R Z6042 u80 80),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u57 Z2089 57),(R Z7234 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443,Z5287⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5465,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1359,(R Z6326 u80 80),Z1359,Z1359⟩,(R u57 Z2509 57),Z4291⟩,⟨⟨Z466,Z5636,Z466,Z466⟩,⟨Z1717,(R Z6532 u88 88),Z1717,Z1717⟩,Z2837,Z4784⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5833 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1960,Z6895,Z1960,Z1960⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z4953⟩,⟨⟨Z1049,(R Z6110 u80 80),Z1049,Z1049⟩,⟨Z2171,(R Z7431 u80 80),Z2171,Z2171⟩,Z3517,(R Z5332 u93 93)⟩⟩,⟨⟨⟨Z293,Z5497,Z293,Z293⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z6370 u82 82),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,Z2613,(R Z4372 u93 93)⟩,⟨⟨Z491,Z5670,Z491,Z491⟩,⟨Z1756,Z6656,Z1756,Z1756⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z4811⟩,⟨⟨(R u7 Z722 7),(R Z5960 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1997 7),Z6976,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317,Z5034⟩,⟨⟨(R (R Z1126 u88 88) u94 94),Z6168,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2258,(R Z7656 u108 108),Z2258,Z2258⟩,Z3689,Z5360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5374,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),(R Z6180 u82 82),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2264 u43 43),(R Z7697 u88 88),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3750⟩,⟨⟨Z298,(R Z5510 u93 93),Z298,Z298⟩,⟨(R u92 Z1439 92),(R Z6392 u82 82),(R u92 Z1439 92),(R u92 Z1439 92)⟩,(R u116 (R u99 Z2645 99) 116),(R Z4413 u93 93)⟩,⟨⟨(R Z515 u43 43),(R Z5689 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1762,(R Z6674 u108 108),Z1762,Z1762⟩,(R u57 Z2941 57),(R Z4818 u93 93)⟩,⟨⟨(R u71 Z746 71),(R (R Z5970 u68 68) u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7012 u108 108),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3323,Z5196⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5408 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1203 u8 8) u20 20),Z6232,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R Z2346 u110 110),(R Z7793 u108 108),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u71 Z332 71),(R Z5561 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1564,(R Z6438 u83 83),Z1564,Z1564⟩,(R u116 (R u84 Z2707 84) 116),Z4623⟩,⟨⟨Z557,Z5741,Z557,Z557⟩,⟨Z1871,(R (R Z6753 u68 68) u88 88),Z1871,Z1871⟩,(R u121 Z2963 121),Z4843⟩,⟨⟨(R u1 Z814 1),(R Z6012 u68 68),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2058,(R Z7114 u108 108),Z2058,Z2058⟩,Z3384,Z5245⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5439 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1282 u93 93),Z6292,(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2472,Z4216⟩,⟨⟨(R u65 Z428 65),Z5596,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1666 1),Z6492,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2815 126),(R Z4715 u117 117)⟩,⟨⟨Z647,Z5781,Z647,Z647⟩,⟨Z1928,(R Z6862 u68 68),Z1928,Z1928⟩,Z3071,Z4889⟩,⟨⟨Z935,Z6056,Z935,Z935⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7289 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3471,Z5301⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5471,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1393 u83 83),(R Z6338 u80 80),(R Z1393 u83 83),(R Z1393 u83 83)⟩,(R u121 Z2541 121),Z4307⟩,⟨⟨Z479,Z5645,Z479,Z479⟩,⟨Z1729,(R Z6586 u108 108),Z1729,Z1729⟩,(R (R Z2872 u117 117) u127 127),Z4794⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5848 u117 117),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1971 u110 110),Z6901,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z4977 u93 93)⟩,⟨⟨Z1076,Z6124,Z1076,Z1076⟩,⟨(R u107 (R u99 Z2226 99) 107),(R (R Z7485 u80 80) u108 108),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3545,Z5346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5380,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1143 7),(R Z6190 u88 88),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2308,(R (R Z7708 u88 88) u108 108),Z2308,Z2308⟩,Z3854⟩,⟨⟨(R u7 Z315 7),(R (R Z5517 u93 93) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1461,(R Z6404 u83 83),Z1461,Z1461⟩,(R u116 Z2693 116),Z4439⟩,⟨⟨(R u107 Z526 107),(R Z5698 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z6690 u108 108),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z4823 u93 93)⟩,⟨⟨Z764,(R (R Z5980 u68 68) u83 83),Z764,Z764⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7027 u108 108),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3351,Z5206⟩⟩,⟨⟨⟨Z35,(R Z5413 u117 117),Z35,Z35⟩,⟨Z1235,(R Z6242 u83 83),Z1235,Z1235⟩,⟨(R u63 Z2409 63),(R Z7837 u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z4083⟩,⟨⟨Z387,(R Z5566 u93 93),Z387,Z387⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6452 u88 88),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u116 (R u84 Z2711 84) 116),(R Z4636 u117 117)⟩,⟨⟨(R u92 Z575 92),Z5765,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1893,(R Z6767 u68 68),Z1893,Z1893⟩,(R u126 (R u121 Z2997 121) 126),Z4847⟩,⟨⟨(R u1 Z825 1),(R Z6020 u68 68),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2077,(R Z7141 u108 108),Z2077,Z2077⟩,Z3390,Z5256⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5447,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z6300 u80 80) u83 83),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2488,(R Z4239 u117 117)⟩,⟨⟨Z450,Z5612,Z450,Z450⟩,⟨(R u65 Z1692 65),(R Z6514 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,Z4749⟩,⟨⟨Z652,Z5821,Z652,Z652⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6886 u80 80),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u116 (R u92 Z3115 92) 116),(R Z4899 u117 117)⟩,⟨⟨Z943,Z6070,Z943,Z943⟩,⟨Z2136,(R Z7304 u80 80),Z2136,Z2136⟩,Z3491,(R Z5313 u93 93)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z5484 u117 117),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z6350 u82 82) u83 83),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,Z2560,Z4319⟩,⟨⟨Z484,(R Z5659 u117 117),Z484,Z484⟩,⟨Z1744,Z6606,Z1744,Z1744⟩,(R Z2876 u127 127),(R Z4799 u93 93)⟩,⟨⟨(R u7 Z707 7),Z5860,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1976 u110 110),Z6923,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 Z3301 126),Z5000⟩,⟨⟨Z1088,Z6138,Z1088,Z1088⟩,⟨(R u107 (R u99 Z2235 99) 107),(R (R Z7553 u82 82) u108 108),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,Z3550,Z5350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5395,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1149 7),Z6212,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7771,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3983⟩,⟨⟨(R u71 Z320 71),(R (R Z5528 u93 93) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6416 u83 83),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u116 Z2697 116),(R Z4455 u117 117)⟩,⟨⟨(R Z540 u67 67),Z5709,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1831,Z6708,Z1831,Z1831⟩,(R u121 Z2953 121),Z4830⟩,⟨⟨Z774,(R (R Z5988 u68 68) u88 88),Z774,Z774⟩,⟨Z2041,Z7056,Z2041,Z2041⟩,Z3357,(R Z5223 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5424 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1245 57),Z6260,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u107 Z2432 107),Z4103⟩,⟨⟨(R u1 Z396 1),(R Z5579 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6472,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2738,Z4675⟩,⟨⟨Z615,(R Z5770 u117 117),Z615,Z615⟩,⟨Z1899,(R (R (R Z6802 u68 68) u82 82) u108 108),Z1899,Z1899⟩,(R u57 Z3022 57),Z4860⟩,⟨⟨(R u65 Z854 65),Z6032,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2081,(R Z7199 u80 80),Z2081,Z2081⟩,Z3427,Z5272⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5456,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1341,(R (R Z6308 u80 80) u88 88),Z1341,Z1341⟩,(R (R Z2504 u80 80) u110 110),(R Z4259 u93 93)⟩,⟨⟨Z459,(R Z5628 u117 117),Z459,Z459⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6522 u88 88),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2829,Z4777⟩,⟨⟨Z663,Z5829,Z663,Z663⟩,⟨Z1954,(R Z6890 u88 88),Z1954,Z1954⟩,(R u126 Z3200 126),(R Z4948 u117 117)⟩,⟨⟨Z1038,(R Z6088 u108 108),Z1038,Z1038⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7391,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3501,Z5325⟩⟩,⟨⟨⟨Z290,Z5492,Z290,Z290⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z6360 u82 82) u88 88),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4363⟩,⟨⟨Z488,Z5666,Z488,Z488⟩,⟨Z1751,Z6618,Z1751,Z1751⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z4807⟩,⟨⟨(R u7 Z716 7),(R Z5954 u68 68),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1987 7),(R (R Z6955 u82 82) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3305 126),Z5031⟩,⟨⟨Z1112,Z6158,Z1112,Z1112⟩,⟨Z2255,(R Z7604 u83 83),Z2255,Z2255⟩,Z3661,Z5357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5400,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z6220 u108 108),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2339,(R Z7787 u108 108),Z2339,Z2339⟩,Z3999⟩,⟨⟨(R u71 Z325 71),(R Z5545 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u63 Z1557 63),(R Z6430 u83 83),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u116 (R u84 Z2702 84) 116),Z4535⟩,⟨⟨Z550,Z5729,Z550,Z550⟩,⟨(R u99 Z1845 99),(R (R Z6744 u68 68) u108 108),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z2958 121),Z4836⟩,⟨⟨(R Z782 u8 8),(R Z6000 u68 68),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R Z2052 u8 8),(R Z7073 u80 80),(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3375,Z5235⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5433,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1270 121),Z6274,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2454,Z4192⟩,⟨⟨(R u65 Z421 65),Z5587,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6480 u108 108),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4695 u117 117)⟩,⟨⟨Z625,Z5776,Z625,Z625⟩,⟨(R Z1921 u117 117),(R (R (R Z6835 u68 68) u88 88) u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 (R u107 Z3047 107) 121),Z4866⟩,⟨⟨(R Z886 u20 20),(R Z6044 u80 80),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7244 u88 88) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3445,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5466,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6328 u80 80),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u57 Z2512 57),Z4295⟩,⟨⟨Z470,Z5640,Z470,Z470⟩,⟨Z1718,Z6572,Z1718,Z1718⟩,(R u63 Z2839 63),Z4786⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5835,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1962,Z6896,Z1962,Z1962⟩,(R u63 Z3228 63),Z4958⟩,⟨⟨(R Z1072 u117 117),(R Z6112 u80 80),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7456 u80 80),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3519,(R Z5333 u93 93)⟩⟩,⟨⟨⟨Z294,Z5501,Z294,Z294⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z6380 u82 82),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,Z2626,(R Z4399 u93 93)⟩,⟨⟨Z492,Z5681,Z492,Z492⟩,⟨Z1758,(R Z6658 u108 108),Z1758,Z1758⟩,(R u116 Z2910 116),(R Z4813 u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z5962 u68 68),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2007 71),Z6979,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318,Z5045⟩,⟨⟨(R (R Z1127 u82 82) u94 94),Z6172,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2259,Z7657,Z2259,Z2259⟩,Z3691,Z5361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5375,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1137 7),(R Z6182 u83 83),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2267 u43 43),(R Z7699 u88 88),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3756⟩,⟨⟨(R u7 Z308 7),(R Z5511 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z6398 u82 82),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,(R u116 (R u99 Z2647 99) 116),(R Z4415 u93 93)⟩,⟨⟨(R Z517 u43 43),Z5691,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1763,Z6678,Z1763,Z1763⟩,(R u57 Z2945 57),(R Z4820 u93 93)⟩,⟨⟨(R u71 Z748 71),(R (R Z5972 u68 68) u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2018 71),(R Z7023 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3324,Z5201⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5409,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1204 u20 20),(R Z6234 u80 80),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2401,(R Z7804 u108 108),Z2401,Z2401⟩,(R Z4068 u93 93)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5562 u93 93) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u63 Z1566 63),(R Z6440 u83 83),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u116 (R u84 Z2708 84) 116),Z4631⟩,⟨⟨Z559,(R Z5748 u117 117),Z559,Z559⟩,⟨Z1879,(R (R Z6760 u68 68) u108 108),Z1879,Z1879⟩,(R u121 Z2964 121),Z4844⟩,⟨⟨(R u1 Z817 1),(R (R Z6014 u68 68) u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2070,Z7115,Z2070,Z2070⟩,Z3385,Z5248⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z5441,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1288,(R (R Z6294 u80 80) u82 82),Z1288,Z1288⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4221⟩,⟨⟨(R u65 Z431 65),Z5605,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1677 1),(R Z6500 u88 88),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u126 Z2816 126),(R Z4716 u117 117)⟩,⟨⟨(R Z649 u93 93),(R Z5783 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1937,(R (R Z6880 u68 68) u108 108),Z1937,Z1937⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z4891⟩,⟨⟨(R Z938 u20 20),(R Z6058 u88 88),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7295 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3472,Z5305⟩⟩,⟨⟨⟨Z247,Z5481,Z247,Z247⟩,⟨(R u92 Z1421 92),(R Z6340 u80 80),(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R u121 Z2542 121),Z4308⟩,⟨⟨Z481,(R Z5647 u117 117),Z481,Z481⟩,⟨Z1732,(R Z6588 u108 108),Z1732,Z1732⟩,(R (R Z2873 u117 117) u127 127),(R Z4795 u117 117)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5850,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1972 u110 110),Z6911,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z4983⟩,⟨⟨Z1077,(R Z6126 u88 88),Z1077,Z1077⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z7531 u82 82),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,Z3546,Z5347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5392,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1145 7),(R Z6192 u88 88),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2310,(R (R Z7719 u88 88) u108 108),Z2310,Z2310⟩,Z3866⟩,⟨⟨(R u7 Z316 7),(R Z5519 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1464,(R (R Z6406 u83 83) u88 88),Z1464,Z1464⟩,(R u116 Z2694 116),Z4443⟩,⟨⟨(R u107 Z529 107),Z5700,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6692 u108 108),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u121 Z2949 121),(R Z4824 u93 93)⟩,⟨⟨Z768,(R Z5982 u68 68),Z768,Z768⟩,⟨(R u71 Z2023 71),(R Z7038 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3352,Z5219⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5415,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1239 57),(R Z6244 u83 83),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z2415 63),(R Z7839 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z4091⟩,⟨⟨(R u1 Z389 1),(R Z5567 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6458,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u116 (R u84 Z2712 84) 116),Z4655⟩,⟨⟨(R (R (R Z594 u68 68) u80 80) u108 108),Z5766,(R (R (R Z594 u68 68) u80 80) u108 108),(R (R (R Z594 u68 68) u80 80) u108 108)⟩,⟨Z1894,(R (R Z6775 u68 68) u108 108),Z1894,Z1894⟩,(R u126 (R u121 Z2998 121) 126),Z4849⟩,⟨⟨(R u1 Z827 1),(R Z6026 u68 68),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2078,(R Z7184 u108 108),Z2078,Z2078⟩,Z3413,Z5266⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5448,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6302 u80 80),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2501 u108 108) u110 110),(R Z4240 u117 117)⟩,⟨⟨Z452,Z5614,Z452,Z452⟩,⟨(R u65 Z1694 65),(R Z6516 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2826,Z4772⟩,⟨⟨Z653,(R Z5824 u117 117),Z653,Z653⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6887 u82 82),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z3156 121) 126),Z4901⟩,⟨⟨Z1023,Z6080,Z1023,Z1023⟩,⟨Z2145,Z7338,Z2145,Z2145⟩,Z3495,Z5314⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5485,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u92 Z1426 92),(R (R Z6352 u82 82) u83 83),(R u92 Z1426 92),(R u92 Z1426 92)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4320⟩,⟨⟨Z485,Z5661,Z485,Z485⟩,⟨Z1746,Z6610,Z1746,Z1746⟩,(R (R Z2877 u117 117) u127 127),Z4800⟩,⟨⟨(R u7 Z710 7),(R Z5864 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1977,Z6926,Z1977,Z1977⟩,(R u126 Z3302 126),Z5013⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6148,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R u107 Z2238 107) u108 108),(R (R (R Z7584 u83 83) u88 88) u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3609,Z5352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5397,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1169 71),Z6214,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7772 u108 108),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3984⟩,⟨⟨(R u71 Z321 71),(R Z5530 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6418 u83 83),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u116 Z2698 116),Z4459⟩,⟨⟨Z546,Z5715,Z546,Z546⟩,⟨Z1833,(R Z6713 u68 68),Z1833,Z1833⟩,(R u121 Z2954 121),Z4832⟩,⟨⟨Z777,(R Z5994 u68 68),Z777,Z777⟩,⟨Z2042,(R Z7057 u88 88),Z2042,Z2042⟩,Z3359,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5425 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),Z6262,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u107 Z2434 107),(R Z4108 u117 117)⟩,⟨⟨(R u1 Z398 1),(R (R Z5581 u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,Z6474,Z1606,Z1606⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4679 u117 117)⟩,⟨⟨Z618,Z5771,Z618,Z618⟩,⟨Z1902,(R (R Z6818 u68 68) u88 88),Z1902,Z1902⟩,(R u63 (R u57 Z3029 57) 63),Z4861⟩,⟨⟨(R u65 Z856 65),Z6038,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2082,(R Z7201 u80 80),Z2082,Z2082⟩,Z3428,Z5275⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5461,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1352,(R Z6316 u80 80),Z1352,Z1352⟩,(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z4260 u93 93)⟩,⟨⟨Z461,Z5629,Z461,Z461⟩,⟨(R u65 Z1704 65),(R Z6524 u88 88),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u63 Z2830 63),Z4779⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5830,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1956,Z6892,Z1956,Z1956⟩,(R u126 Z3201 126),Z4950⟩,⟨⟨Z1044,Z6090,Z1044,Z1044⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7425 u80 80),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3503,(R Z5327 u93 93)⟩⟩,⟨⟨⟨Z291,Z5494,Z291,Z291⟩,⟨(R u92 Z1430 92),(R Z6366 u82 82),(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R u116 Z2598 116),Z4364⟩,⟨⟨Z489,(R Z5668 u117 117),Z489,Z489⟩,⟨Z1752,Z6626,Z1752,Z1752⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z4808⟩,⟨⟨(R u7 Z719 7),(R Z5956 u68 68),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1992 7),(R Z6965 u83 83),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3306 126),(R Z5032 u117 117)⟩,⟨⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z6160,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2256,(R Z7626 u83 83),Z2256,Z2256⟩,Z3663,Z5358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5401,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1184,Z6222,Z1184,Z1184⟩,⟨(R Z2342 u110 110),Z7788,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z4031⟩,⟨⟨(R u71 Z326 71),(R Z5549 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1559,(R Z6432 u83 83),Z1559,Z1559⟩,(R u116 Z2703 116),(R Z4539 u117 117)⟩,⟨⟨Z551,Z5730,Z551,Z551⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6748 u68 68),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u121 Z2959 121),Z4838⟩,⟨⟨(R Z783 u8 8),(R Z6006 u68 68),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R Z2053 u8 8),(R (R Z7078 u80 80) u108 108),(R Z2053 u8 8),(R Z2053 u8 8)⟩,Z3376,Z5239⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5435,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1271 121),(R Z6280 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2459,Z4195⟩,⟨⟨(R u65 Z422 65),Z5588,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6482,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 Z2809 126),Z4699⟩,⟨⟨Z629,Z5777,Z629,Z629⟩,⟨(R Z1923 u117 117),(R Z6848 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 (R u107 Z3058 107) 121),Z4880⟩,⟨⟨(R Z887 u20 20),(R Z6046 u82 82),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2115 121),(R Z7261 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3446,Z5289⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5467,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6330 u80 80),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u57 Z2515 57),(R Z4299 u117 117)⟩,⟨⟨Z472,Z5641,Z472,Z472⟩,⟨Z1723,Z6580,Z1723,Z1723⟩,(R u63 Z2840 63),Z4787⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5840,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1963,(R Z6897 u108 108),Z1963,Z1963⟩,(R u63 Z3229 63),Z4964⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z6114 u82 82),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2185 u108 108) u110 110),(R (R Z7457 u80 80) u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3521,(R Z5338 u93 93)⟩⟩,⟨⟨⟨Z295,(R Z5503 u117 117),Z295,Z295⟩,⟨(R u92 Z1436 92),(R Z6382 u82 82),(R u92 Z1436 92),(R u92 Z1436 92)⟩,Z2631,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z493,(R Z5683 u117 117),Z493,Z493⟩,⟨Z1759,(R Z6660 u108 108),Z1759,Z1759⟩,(R Z2928 u88 88),(R Z4814 u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z5964 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7001,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3319,Z5049⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z6174 u80 80),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2260,Z7659,Z2260,Z2260⟩,Z3696,Z5366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5377,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1139 7),(R Z6184 u83 83),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,(R (R Z7701 u88 88) u108 108),Z2295,Z2295⟩,Z3757⟩,⟨⟨(R u7 Z310 7),(R Z5513 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u92 Z1443 92),(R Z6400 u82 82),(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u99 Z2651 99),(R Z4416 u93 93)⟩,⟨⟨(R Z518 u43 43),Z5693,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1764,Z6680,Z1764,Z1764⟩,(R u57 Z2946 57),(R Z4821 u93 93)⟩,⟨⟨(R u71 Z749 71),(R (R Z5974 u68 68) u82 82),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2019 71),Z7024,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3325,Z5203⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5410,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z6236 u80 80),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z2403,(R Z7808 u108 108),Z2403,Z2403⟩,Z4071⟩,⟨⟨(R u71 Z364 71),(R Z5563 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1574,(R Z6446 u83 83),Z1574,Z1574⟩,(R u116 Z2709 116),(R Z4633 u117 117)⟩,⟨⟨Z561,Z5750,Z561,Z561⟩,⟨Z1885,(R Z6763 u68 68),Z1885,Z1885⟩,(R u126 (R u121 Z2992 121) 126),(R Z4845 u117 117)⟩,⟨⟨(R u1 Z819 1),(R (R Z6016 u68 68) u108 108),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2071,(R Z7122 u88 88),Z2071,Z2071⟩,Z3386,Z5251⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5443,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z6296 u80 80) u82 82),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4224⟩,⟨⟨Z440,Z5606,Z440,Z440⟩,⟨(R u1 Z1678 1),(R Z6502 u88 88),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u126 Z2818 126),Z4723⟩,⟨⟨(R Z650 u93 93),(R Z5784 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6884,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z4892⟩,⟨⟨(R Z940 u20 20),(R Z6060 u88 88),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z7296 u80 80) u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3488,(R Z5308 u117 117)⟩⟩,⟨⟨⟨Z267,Z5482,Z267,Z267⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z6346 u80 80),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,(R u121 Z2547 121),(R Z4315 u93 93)⟩,⟨⟨Z482,(R Z5648 u117 117),Z482,Z482⟩,⟨Z1734,Z6592,Z1734,Z1734⟩,(R Z2874 u117 117),Z4796⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5855,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1974 u110 110),(R Z6917 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z4989⟩,⟨⟨Z1079,(R Z6128 u88 88),Z1079,Z1079⟩,⟨(R u107 (R u99 Z2232 99) 107),(R (R Z7535 u82 82) u108 108),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,Z3547,(R Z5348 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5393 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1146 7),Z6200,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2313,(R (R Z7723 u88 88) u108 108),Z2313,Z2313⟩,Z3868⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z5525 u93 93),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z6408 u83 83) u88 88),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u116 Z2695 116),Z4447⟩,⟨⟨(R u107 Z535 107),(R Z5703 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1818,(R Z6698 u108 108),Z1818,Z1818⟩,(R u121 Z2950 121),Z4826⟩,⟨⟨Z770,(R Z5984 u68 68),Z770,Z770⟩,⟨Z2030,Z7041,Z2030,Z2030⟩,Z3353,Z5220⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5421 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1242 57),Z6248,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2423 u43 43),Z4092⟩,⟨⟨(R u1 Z392 1),(R Z5570 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6460,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u116 Z2713 116),(R Z4659 u117 117)⟩,⟨⟨Z599,Z5768,Z599,Z599⟩,⟨Z1897,(R (R (R Z6789 u68 68) u80 80) u108 108),Z1897,Z1897⟩,(R u63 (R u57 Z3019 57) 63),Z4853⟩,⟨⟨(R u1 Z828 1),(R Z6028 u68 68),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2079,(R Z7190 u80 80),Z2079,Z2079⟩,Z3422,Z5270⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5451,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u92 Z1317 92),(R Z6304 u80 80),(R u92 Z1317 92),(R u92 Z1317 92)⟩,(R (R (R Z2502 u80 80) u108 108) u110 110),Z4243⟩,⟨⟨Z453,Z5615,Z453,Z453⟩,⟨(R u65 Z1695 65),(R (R Z6518 u88 88) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2827 63),Z4774⟩,⟨⟨Z654,Z5825,Z654,Z654⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6888 u83 83),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3195 126),Z4935⟩,⟨⟨Z1025,Z6082,Z1025,Z1025⟩,⟨Z2151,Z7340,Z2151,Z2151⟩,Z3498,Z5319⟩⟩,⟨⟨⟨Z287,Z5486,Z287,Z287⟩,⟨(R u92 Z1427 92),(R Z6356 u82 82),(R u92 Z1427 92),(R u92 Z1427 92)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z4340⟩,⟨⟨Z486,Z5664,Z486,Z486⟩,⟨Z1749,(R Z6614 u108 108),Z1749,Z1749⟩,Z2878,Z4803⟩,⟨⟨(R u7 Z713 7),Z5866,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1981 7),(R Z6934 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3303 126),Z5019⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6150,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2253,(R Z7597 u83 83),Z2253,Z2253⟩,Z3613,Z5353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5398,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1171 71),Z6216,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7775,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z3995 u93 93)⟩,⟨⟨(R u71 Z322 71),(R Z5540 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1553,(R Z6420 u83 83),Z1553,Z1553⟩,(R u116 (R u84 Z2699 84) 116),Z4495⟩,⟨⟨Z547,Z5725,Z547,Z547⟩,⟨Z1836,(R Z6731 u68 68),Z1836,Z1836⟩,(R u121 Z2955 121),Z4833⟩,⟨⟨(R Z779 u8 8),(R Z5996 u68 68),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨Z2044,Z7059,Z2044,Z2044⟩,Z3372,(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5427 u93 93) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1254 57),Z6270,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u107 Z2438 107),Z4116⟩,⟨⟨(R u65 Z415 65),(R (R Z5582 u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1614,Z6476,Z1614,Z1614⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4683⟩,⟨⟨Z620,Z5772,Z620,Z620⟩,⟨Z1919,(R (R Z6831 u68 68) u88 88),Z1919,Z1919⟩,(R u63 (R u57 Z3031 57) 63),Z4862⟩,⟨⟨Z882,Z6040,Z882,Z882⟩,⟨Z2083,(R (R Z7211 u82 82) u108 108),Z2083,Z2083⟩,Z3441,Z5285⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,(R Z6318 u80 80),Z1358,Z1358⟩,Z2507,Z4263⟩,⟨⟨Z462,Z5630,Z462,Z462⟩,⟨Z1712,(R Z6530 u88 88),Z1712,Z1712⟩,(R u63 Z2836 63),Z4782⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5832 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1957,Z6893,Z1957,Z1957⟩,(R u126 Z3204 126),(R Z4952 u93 93)⟩,⟨⟨Z1046,Z6100,Z1046,Z1046⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7430 u80 80) u108 108),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3505,(R Z5328 u93 93)⟩⟩,⟨⟨⟨Z292,Z5496,Z292,Z292⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z6368 u82 82),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R Z2611 u82 82),(R Z4371 u93 93)⟩,⟨⟨Z490,Z5669,Z490,Z490⟩,⟨Z1755,Z6628,Z1755,Z1755⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4810⟩,⟨⟨(R u7 Z720 7),(R Z5958 u68 68),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1993 7),Z6973,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3315 u127 127),Z5033⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z6166,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2257,Z7655,Z2257,Z2257⟩,Z3665,(R Z5359 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5404 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1191,Z6224,Z1191,Z1191⟩,⟨(R Z2344 u110 110),Z7790,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z4036 u117 117)⟩,⟨⟨(R u71 Z330 71),(R Z5559 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u63 Z1560 63),(R (R Z6434 u83 83) u108 108),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u116 (R u84 Z2705 84) 116),Z4543⟩,⟨⟨Z553,Z5736,Z553,Z553⟩,⟨(R u116 (R u99 Z1850 99) 116),(R (R Z6749 u68 68) u80 80),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,(R u121 Z2960 121),Z4839⟩,⟨⟨(R Z784 u8 8),(R Z6008 u68 68),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R Z2054 u8 8),(R Z7089 u82 82),(R Z2054 u8 8),(R Z2054 u8 8)⟩,Z3380,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5437,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1276 121),Z6282,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2461,Z4196⟩,⟨⟨(R u65 Z424 65),Z5591,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z6484,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,(R u126 Z2812 126),Z4703⟩,⟨⟨Z632,(R Z5779 u117 117),Z632,Z632⟩,⟨Z1924,(R (R Z6852 u68 68) u108 108),Z1924,Z1924⟩,(R u121 Z3059 121),Z4881⟩,⟨⟨(R Z888 u20 20),(R Z6050 u83 83),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u121 Z2117 121),Z7271,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3469,Z5290⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5468,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z6334 u80 80) u108 108),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R u57 Z2518 57),Z4303⟩,⟨⟨Z473,(R Z5643 u117 117),Z473,Z473⟩,⟨Z1724,Z6582,Z1724,Z1724⟩,(R u63 Z2842 63),Z4789⟩,⟨⟨Z683,Z5841,Z683,Z683⟩,⟨Z1966,Z6898,Z1966,Z1966⟩,(R u63 Z3230 63),(R Z4966 u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6118 u83 83),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2187 u110 110),(R Z7458 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3522,Z5340⟩⟩,⟨⟨⟨Z296,(R Z5504 u117 117),Z296,Z296⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z6386 u82 82) u108 108),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,(R (R (R Z2634 u35 35) u52 52) u179 179),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z505,Z5685,Z505,Z505⟩,⟨Z1760,Z6664,Z1760,Z1760⟩,(R u57 Z2939 57),(R Z4815 u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z5966 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2012 71),Z7003,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3320,(R Z5052 u117 117)⟩,⟨⟨Z1129,(R Z6176 u80 80),Z1129,Z1129⟩,⟨Z2261,(R Z7663 u108 108),Z2261,Z2261⟩,Z3727,(R Z5369 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22076 ok22076)
