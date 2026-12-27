import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s37148 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348502524000) (lf 8781505956480817807402) (lf 90117)) (node (lf 1318945) (lf 8412553066105004310580) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 119853881753690) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 828743704423596040) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 864774698452910104) (lf 1155085) (lf 1155085)) (node (lf 15503515811) (lf 12885491776) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 1130485979237498892) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528373178456) (lf 7969903241739952013320) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1220755) (lf 119857237147676) (lf 1220755) (lf 1220755)) (node (lf 4228243495) (lf 9150503897146556252218) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109380) (lf 134702523744288) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3277089) (lf 828744804740546580) (lf 3277089) (lf 3277089))) (node (node (lf 101715094462613) (lf 125355869110316) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 1035940071326974024) (lf 106115288703129) (lf 106115288703129)) (node (lf 1859683) (lf 134701986414640) (lf 1859683) (lf 1859683)) (node (lf 1116978478555529244) (lf 7305649331493499338784) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1204359) (lf 6641530511643681980440) (lf 1071961177267748926) (lf 1204359)) (node (lf 7084274890716363292816) (lf 1026919677798449204) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 117111747289221) (lf 131948912394336) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407076245678) (lf 6272613635771236352008) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 918820095555379332) (lf 9150503878454858579992) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101166211170440) (lf 16107044936) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302214727) (lf 1103500665357533196) (lf 5302214727) (lf 5302214727)) (node (lf 2105589) (lf 7453151215494289850380) (lf 2105589) (lf 2105589))) (node (node (lf 83418980840614172431630340) (lf 8855301932278463594524) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416605713) (lf 8855473085556978401338) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577716423) (lf 134702523777060) (lf 16577716423) (lf 16577716423)) (node (lf 3309873) (lf 7010528441314304147476) (lf 3309873) (lf 3309873))) (node (node (lf 119309428007049) (lf 954857684640268332) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819325107) (lf 136347495694408) (lf 12819325107) (lf 12819325107)) (node (lf 125909316706469) (lf 1130512370872401982) (lf 125909316706469) (lf 125909316706469)) (node (lf 589831) (lf 101165808025632) (lf 589831) (lf 589831)))) (node (node (node (lf 4630683653) (lf 774702705905336344) (lf 882809987549134910) (lf 4630683653)) (node (lf 15235080355) (lf 8855392017465150701620) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 1130484879457419272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 811091) (lf 7010510420318724866056) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 1026904285038542872) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 136353669906516) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16174932173) (lf 1103489670777962516) (lf 16174932173) (lf 16174932173)) (node (lf 3252619) (lf 738667311682322444) (lf 3252619) (lf 3252619))) (node (node (lf 117110136348821) (lf 9150539909450900865052) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833297) (lf 8855355995265201438784) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865689) (lf 1103490771497566246) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227993) (lf 1071938082557460500) (lf 3227993) (lf 3227993))) (node (node (lf 119857371906194) (lf 9150539918246993887276) (lf 119857371906194) (lf 119857371906194)) (node (lf 35738356162593) (lf 8855419052257054507084) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 1103500669249847366) (lf 131407143297191) (lf 131407143297191)) (node (lf 105562176831552) (lf 7010528451209908797478) (lf 105562176831552) (lf 105562176831552)))) (node (node (node (lf 581639) (lf 10201137176) (lf 8191327255104513048646) (lf 581639)) (node (lf 11611185285) (lf 1035926877456089140) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 1103489669972656136) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 882806691161735176) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 774704904928591900) (lf 9731940489) (lf 9731940489)) (node (lf 97318390243469) (lf 15435907174) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 1130507970141470742) (lf 1728659) (lf 1728659)) (node (lf 3211535) (lf 101164465848332) (lf 3211535) (lf 3211535))) (node (node (lf 10671546515) (lf 9150666010240467468316) (lf 10671546515) (lf 10671546515)) (node (lf 837768498751226002) (lf 105560230592576) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6308978762) (lf 1130514568553513002) (lf 6308978762) (lf 6308978762)) (node (lf 83571943997464) (lf 7305703369191469744150) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 2214846487) (lf 1080958476085968940) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231119008) (lf 1026937269984690260) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500738633) (lf 134706147213416) (lf 66527500738633) (lf 66527500738633)) (node (lf 112157300195339) (lf 891803992664358950) (lf 112157300195339) (lf 112157300195339))))) (node (node (node (node (lf 286727) (lf 125351439925259) (lf 101166881767472) (lf 286727)) (node (lf 53328528744465) (lf 7822284277342989189172) (lf 53328528744465) (lf 53328528744465)) (node (lf 55530505150531) (lf 8855464095949909688410) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584211051) (lf 7969660047360073564168) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000833945388945089052676) (lf 954846689523990552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 12885688384) (lf 12416508069) (lf 12416508069)) (node (lf 5167939596) (lf 1130493675819008012) (lf 5167939596) (lf 5167939596)) (node (lf 141303956299961) (lf 8781623031379431981064) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013723795) (lf 10469851164) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 9150539925943575281722) (lf 11879702695) (lf 11879702695)) (node (lf 1098997070629994644) (lf 1130512368859136032) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211559) (lf 6493974571253223391252) (lf 3211559) (lf 3211559))) (node (node (lf 119307817394327) (lf 7084387488397454164012) (lf 119307817394327) (lf 119307817394327)) (node (lf 136901614280857) (lf 116554675683400) (lf 136901614280857) (lf 136901614280857)) (node (lf 15504023779) (lf 138001461477438) (lf 15504023779) (lf 15504023779)) (node (lf 1116987273641295883) (lf 747685506053357600) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 1597587) (lf 7526974227183351070744) (lf 909835988728627270) (lf 1597587)) (node (lf 864779649745617040) (lf 7822338320538517733428) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 954875284410613892) (lf 8855473108646722584676) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129789796400) (lf 7231844327605877866504) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 253969) (lf 8486457120597125791768) (lf 253969) (lf 253969)) (node (lf 25841543503907) (lf 13690994764) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449731143) (lf 137998105378828) (lf 7449731143) (lf 7449731143)) (node (lf 7986733119) (lf 8781316788803793485836) (lf 7986733119) (lf 7986733119))) (node (node (lf 117108257235091) (lf 1035913683047874588) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494649641645491191824) (lf 918839882200711232) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108007568621060294) (lf 1130514568150859812) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3227973) (lf 855785094202769428) (lf 3227973) (lf 3227973))) (node (node (lf 7969822186296669536392) (lf 1035922479140896812) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 1117018059967332424) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 134702925938750) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 786443) (lf 855771897110446112) (lf 786443) (lf 786443)))) (node (node (node (lf 11074084997) (lf 7084360455804573614104) (lf 909831585313407038) (lf 11074084997)) (node (lf 1351717) (lf 981883681927544884) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 1130491476527284232) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023669) (lf 7969741112153366380552) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 8855473066865280729112) (lf 1695879) (lf 1695879)) (node (lf 102266259726498) (lf 14630600794) (lf 102266259726498) (lf 102266259726498)) (node (lf 131955221430416) (lf 1130522263658627092) (lf 131955221430416) (lf 131955221430416)) (node (lf 3178761) (lf 828755799320117260) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957885309074) (lf 1026906483659112476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 132504104607889) (lf 8412670166292385923136) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426767385) (lf 1130525563401519142) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309929) (lf 7969714098252183502870) (lf 3309929) (lf 3309929))) (node (node (lf 1286173) (lf 981879283881033772) (lf 1286173) (lf 1286173)) (node (lf 4362469408) (lf 1080976068271931468) (lf 4362469408) (lf 4362469408)) (node (lf 1071983720075411622) (lf 138001997692998) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 116553870278663) (lf 855785095410728998) (lf 116553870278663) (lf 116553870278663)))) (node (node (node (lf 1630343) (lf 10201333784) (lf 1071967769371410506) (lf 1630343)) (node (lf 15369281669) (lf 1116991671688314932) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 1130514566271811592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040053) (lf 1071957875511640072) (lf 2040053) (lf 2040053))) (node (node (lf 10805715081) (lf 7527082315773431414812) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907620) (lf 16643981418) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972369429) (lf 1130512368188047382) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178773) (lf 7453367388276404027404) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 7822230229749414133804) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557179412) (lf 1026926275271098432) (lf 3557179412) (lf 3557179412)) (node (lf 14698569931) (lf 1130534359763107882) (lf 14698569931) (lf 14698569931)) (node (lf 1026904286984699928) (lf 891813891356016662) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 6375596055) (lf 105565196386356) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1117009263874277460) (lf 4765294659) (lf 4765294659)) (node (lf 13282196226605860044872) (lf 5903588682303826657288) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1035944469373550603) (lf 1071947978162110502) (lf 1035944469373550603) (lf 1035944469373550603))))) (node (node (node (node (lf 286739) (lf 126450951569419) (lf 7969885249331675054128) (lf 286739)) (node (lf 87046201075363972919787536) (lf 8486367063997741006900) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042086981) (lf 1080983764853407834) (lf 55531042086981) (lf 55531042086981)) (node (lf 110620845065368920025317422) (lf 6493929528659879837704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293082253) (lf 1035911484024619032) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508041) (lf 136352327729216) (lf 12416508041) (lf 12416508041)) (node (lf 130305886871749) (lf 1103478675124649996) (lf 130305886871749) (lf 130305886871749)) (node (lf 1153058410315284664) (lf 6051198665889813790732) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004465171) (lf 837755299711893532) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226795) (lf 9150566947541339553850) (lf 12819226795) (lf 12819226795)) (node (lf 14967054535) (lf 1130525562998865952) (lf 14967054535) (lf 14967054535)) (node (lf 3326247) (lf 7969714097152671875092) (lf 3326247) (lf 3326247))) (node (node (lf 88520954912905) (lf 7527136367765052981292) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 1117009263874179144) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 138002266783818) (lf 15504007331) (lf 15504007331)) (node (lf 981883680853491723) (lf 828759099197227040) (lf 981883680853491723) (lf 981883680853491723)))) (node (node (node (lf 872488965) (lf 8855139800492854706200) (lf 972888582535184458) (lf 872488965)) (node (lf 2885984291) (lf 918833287144243252) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839556) (lf 9150666049822886068324) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 141303419363505) (lf 720650714149552136) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 647179) (lf 8412697165899917639704) (lf 647179) (lf 647179)) (node (lf 58827831877675) (lf 131955086458956) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 1130493676355878932) (lf 1827023) (lf 1827023)) (node (lf 7919616062) (lf 7305586270103599759372) (lf 7919616062) (lf 7919616062))) (node (node (lf 86321931657349) (lf 8412634117704157593628) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460911) (lf 1026926274868215872) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568620961942) (lf 137999715991588) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3227975) (lf 7305793440084505690132) (lf 3227975) (lf 3227975))) (node (node (lf 12550660253) (lf 918828888426643500) (lf 12550660253) (lf 12550660253)) (node (lf 106115691405471) (lf 131948912394312) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029942616135) (lf 1130512371275055172) (lf 61029942616135) (lf 61029942616135)) (node (lf 1080966172666970123) (lf 1071944679627227168) (lf 1080966172666970123) (lf 1080966172666970123)))) (node (node (node (lf 13221601413) (lf 810731502253277208) (lf 7969885260326791331908) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 1035926877187604532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745223) (lf 1103475376321282056) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007219) (lf 7010528434717234380808) (lf 2007219) (lf 2007219))) (node (node (lf 927837191354318982) (lf 9150666008041444212760) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 24741897609229) (lf 15435874400) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1130534358286712852) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 765688909446594572) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 1116978477548699676) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 981890278326222912) (lf 3557187619) (lf 3557187619)) (node (lf 14564368537) (lf 1130534359494672422) (lf 14564368537) (lf 14564368537)) (node (lf 3342703) (lf 6494001593950499291158) (lf 3342703) (lf 3342703))) (node (node (lf 1946320908) (lf 94565114314796) (lf 1946320908) (lf 1946320908)) (node (lf 141300197744817) (lf 9150611993433217990732) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129454243941) (lf 134703731245130) (lf 62129454243941) (lf 62129454243941)) (node (lf 126452897726536) (lf 972878685722574886) (lf 126452897726536) (lf 126452897726536)))) (node (node (node (lf 9740205138888510980100) (lf 131951596797976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 112162668904506) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416455883) (lf 1130525561388253192) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 7453367386077380771848) (lf 2023543) (lf 2023543))) (node (node (lf 1319057) (lf 810733701947621404) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 8412580091001303466042) (lf 1433647) (lf 1433647)) (node (lf 48384216547348) (lf 1130525562327777302) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211543) (lf 8781541968785162420236) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346057) (lf 810742498040643628) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517816152213) (lf 8855473088855513284672) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338127) (lf 1103489672657010736) (lf 6510338127) (lf 6510338127)) (node (lf 1116976279532273688) (lf 882787997316579350) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 12819112095) (lf 119858847760436) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 9150611997831264501844) (lf 13624713411) (lf 13624713411)) (node (lf 60480320978986) (lf 6493884492663606050824) (lf 60480320978986) (lf 60480320978986)) (node (lf 119853210615819) (lf 891813892698193962) (lf 119853210615819) (lf 119853210615819))))) (node (node (node (node (lf 1106053) (lf 136347495776267) (lf 1071953475720249392) (lf 1106053)) (node (lf 88521223381137) (lf 918833285130944564) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289283) (lf 125351439925344) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957436235950) (lf 7969669054559328321544) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112710479093893) (lf 7822338305145354944536) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589961) (lf 786504) (lf 12416589961) (lf 12416589961)) (node (lf 15906480269) (lf 1130507969470382092) (lf 15906480269) (lf 15906480269)) (node (lf 2056411) (lf 828743704692031500) (lf 2056411) (lf 2056411))) (node (node (lf 46732801155093) (lf 8043645193033766928412) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 1026922976736215098) (lf 16040583343) (lf 16040583343)) (node (lf 14564253847) (lf 1103475378200330276) (lf 14564253847) (lf 14564253847)) (node (lf 3309867) (lf 828753600833699860) (lf 3309867) (lf 3309867))) (node (node (lf 119309428007061) (lf 864785693569187884) (lf 119309428007061) (lf 119309428007061)) (node (lf 34088820293674) (lf 1117012562409111624) (lf 34088820293674) (lf 34088820293674)) (node (lf 57181383442500) (lf 16443179112) (lf 57181383442500) (lf 57181383442500)) (node (lf 1116991672695062580) (lf 882806692772347936) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1409392645) (lf 774702703623634968) (lf 118759604682840) (lf 1409392645)) (node (lf 12013838499) (lf 954862083492184116) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 1117024657037197418) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1153054011731837104) (lf 7305649318299359805448) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647215) (lf 83569998037016) (lf 647215) (lf 647215)) (node (lf 90068884532267570048622602) (lf 125358553464916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 1130500273425743892) (lf 16040714443) (lf 16040714443)) (node (lf 141303889133760) (lf 828750301761896460) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 117108257235077) (lf 8412670146501176623132) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879686289) (lf 8043699256020504772672) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 134702523793446) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162443) (lf 7453376399873705295892) (lf 3162443) (lf 3162443))) (node (node (lf 14698373277) (lf 8043735273822407524396) (lf 14698373277) (lf 14698373277)) (node (lf 864796144299262110) (lf 8486457149184428113996) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526599) (lf 134703328591940) (lf 131407143526599) (lf 131407143526599)) (node (lf 954868679756480523) (lf 792723701350400036) (lf 954868679756480523) (lf 954868679756480523)))) (node (node (node (lf 1105927) (lf 8855247886883911794712) (lf 909834883848290372) (lf 1105927)) (node (lf 15369281699) (lf 8486529193584326639668) (lf 15369281699) (lf 15369281699)) (node (lf 48933166948361) (lf 134702523547656) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 7305703361494888349704) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 7822194192156302082076) (lf 3288473613) (lf 3288473613)) (node (lf 26391299260428) (lf 126459138850916) (lf 26391299260428) (lf 26391299260428)) (node (lf 14295916739) (lf 1130496975025029142) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 855785093665898508) (lf 3244301) (lf 3244301))) (node (node (lf 1252017190694215686) (lf 1035913683316555804) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 12148170915) (lf 8855419045659984740416) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 138001058709546) (lf 1794139) (lf 1794139)) (node (lf 83571943604235) (lf 8781397859094644441110) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 10537312397) (lf 1026915280154820652) (lf 10537312397) (lf 10537312397)) (node (lf 141300197695649) (lf 981901273442500692) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454243913) (lf 134704670769240) (lf 62129454243913) (lf 62129454243913)) (node (lf 136348502523976) (lf 855775195645329446) (lf 136348502523976) (lf 136348502523976)))) (node (node (node (lf 684626317392527492) (lf 7527136356769936703512) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1324114368157466630) (lf 125356808634426) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 119860593524939) (lf 1130534357481406472) (lf 119860593524939) (lf 119860593524939)) (node (lf 16712130791) (lf 7453376393276635529224) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 105563585773596) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 102261024423994) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 1130493677161185312) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326231) (lf 8781559983183671934988) (lf 3326231) (lf 3326231))) (node (node (lf 48930482233353) (lf 112161729380396) (lf 48930482233353) (lf 48930482233353)) (node (lf 9002839869819446395028) (lf 9150666030031676768320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510329944) (lf 1130514568956166192) (lf 6510329944) (lf 6510329944)) (node (lf 1026906486007955484) (lf 8781541974282720559126) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 1826975) (lf 12080463924) (lf 1826975) (lf 1826975)) (node (lf 14161600707) (lf 1080980466318524500) (lf 14161600707) (lf 14161600707)) (node (lf 16175177933) (lf 7969624018563054534664) (lf 16175177933) (lf 16175177933)) (node (lf 125353386082400) (lf 1071957877793341482) (lf 125353386082400) (lf 125353386082400)))))) (node (node (node (node (node (lf 155653) (lf 136347495694347) (lf 882798992432857130) (lf 155653)) (node (lf 35736342732825) (lf 9150422829054728552500) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 1080983764853325914) (lf 1613893) (lf 1613893)) (node (lf 1080994217999302828) (lf 7231790284410349322248) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 42333143932933) (lf 8855301930079440338968) (lf 42333143932933) (lf 42333143932933)) (node (lf 15503581351) (lf 112163071557696) (lf 15503581351) (lf 15503581351)) (node (lf 5167988804) (lf 1103469879031496716) (lf 5167988804) (lf 5167988804)) (node (lf 8121139304) (lf 909801898499457032) (lf 8121139304) (lf 8121139304))) (node (node (lf 12013707411) (lf 10469769244) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 954865382027067450) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109332) (lf 138001058627616) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195173) (lf 7305586274501646270484) (lf 3195173) (lf 3195173))) (node (node (lf 119307280507029) (lf 126455380754476) (lf 119307280507029) (lf 119307280507029)) (node (lf 136902151184565) (lf 112157300195400) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913040483) (lf 138000521297968) (lf 6913040483) (lf 6913040483)) (node (lf 1116978477548142603) (lf 738678306798600224) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1335431) (lf 85772107743256) (lf 891820490707484740) (lf 1335431)) (node (lf 725166411895472272) (lf 98963160629300) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125907840311429) (lf 136347495776352) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974385) (lf 6493974564656153624584) (lf 1974385) (lf 1974385))) (node (node (lf 918828891648401540) (lf 8043735262827291246616) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101166882275464) (lf 16643981384) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989323) (lf 1103503963892465676) (lf 6375989323) (lf 6375989323)) (node (lf 2105581) (lf 7969660049559096819724) (lf 2105581) (lf 2105581))) (node (node (lf 83418980840616371656237060) (lf 9150449837458353291292) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62126769446957) (lf 9150620990736868098106) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966907031) (lf 138001058660388) (lf 14966907031) (lf 14966907031)) (node (lf 3350935) (lf 765693307493105684) (lf 3350935) (lf 3350935))) (node (node (lf 6789122479188201341064) (lf 981879282807144492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819325099) (lf 1035953265466703944) (lf 12819325099) (lf 12819325099)) (node (lf 130307497435301) (lf 1130514569895690302) (lf 130307497435301) (lf 130307497435301)) (node (lf 1105992) (lf 1071957877122252832) (lf 1105992) (lf 1105992)))) (node (node (node (lf 4630814725) (lf 8855211858086892765208) (lf 8781532989073698357310) (lf 4630814725)) (node (lf 12013887651) (lf 9150539922645040398388) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 1103464381204840456) (lf 13893165251) (lf 13893165251)) (node (lf 811059) (lf 7231871349203642138632) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 8855464059666025971736) (lf 1695889) (lf 1695889)) (node (lf 95669055742114) (lf 14630518874) (lf 95669055742114) (lf 95669055742114)) (node (lf 16174915729) (lf 1130512368053829652) (lf 16174915729) (lf 16174915729)) (node (lf 3260675) (lf 828753600296828940) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283269) (lf 8412697168098940895260) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460881) (lf 9150503900445091135552) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769417) (lf 1130512369261789222) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277145) (lf 6493974572352735019030) (lf 3277145) (lf 3277145))) (node (node (lf 119859250970780) (lf 981879283209945132) (lf 119859250970780) (lf 119859250970780)) (node (lf 4362584112) (lf 1026932871938179148) (lf 4362584112) (lf 4362584112)) (node (lf 135805189808295) (lf 1103503967784779846) (lf 135805189808295) (lf 135805189808295)) (node (lf 1080969471201902603) (lf 828759099599880230) (lf 1080969471201902603) (lf 1080969471201902603)))) (node (node (node (lf 1122439) (lf 112160387203096) (lf 972886378143219782) (lf 1122439)) (node (lf 15369347237) (lf 8855473082258443518004) (lf 15369347237) (lf 15369347237)) (node (lf 58829174300739) (lf 1103490769484300296) (lf 58829174300739) (lf 58829174300739)) (node (lf 1859763) (lf 891813890416492552) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 9150359765465805717532) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577741) (lf 131956831289446) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 1103489670912180246) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 7453340366678639755276) (lf 3244303) (lf 3244303))) (node (node (lf 711652314142883974) (lf 98967589650476) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1482805) (lf 1080969471202164800) (lf 1482805) (lf 1482805)) (node (lf 6107578442) (lf 1103500667370799146) (lf 6107578442) (lf 6107578442)) (node (lf 954846692946640920) (lf 7453277321781414592534) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 4228128799) (lf 1116987273641803820) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231053472) (lf 1035944469373648980) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66528037642313) (lf 138004682096744) (lf 66528037642313) (lf 66528037642313)) (node (lf 1080976068271767563) (lf 8781541983078813581350) (lf 1080976068271767563) (lf 1080976068271767563))))) (node (node (node (node (lf 155659) (lf 1080989262411497483) (lf 1071957878195994672) (lf 155659)) (node (lf 53330676293657) (lf 8043645206227906461748) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412161093) (lf 9150612001129799385178) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584211047) (lf 666607518621007880) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000834017446539126980612) (lf 981868287690866712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11208532105) (lf 125357211287616) (lf 11208532105) (lf 11208532105)) (node (lf 13758980293) (lf 1130494775330652172) (lf 13758980293) (lf 13758980293)) (node (lf 136905775325369) (lf 1071931485487693832) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1466515) (lf 136349911810076) (lf 1466515) (lf 1466515)) (node (lf 12819243183) (lf 8412697184591615311930) (lf 12819243183) (lf 12819243183)) (node (lf 14967054547) (lf 1130514567882424352) (lf 14967054547) (lf 14967054547)) (node (lf 3227943) (lf 828750302298767380) (lf 3227943) (lf 3227943))) (node (node (lf 101715094462601) (lf 837764095804915756) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 1026937269984591944) (lf 12953526425) (lf 12953526425)) (node (lf 15369789635) (lf 134703329247300) (lf 15369789635) (lf 15369789635)) (node (lf 864790088797028363) (lf 7305676353091263610912) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 1597603) (lf 8412417942723020161048) (lf 972886383511928902) (lf 1597603)) (node (lf 864779649611399312) (lf 918833286473154612) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1026932878448541828) (lf 9150621013826612281444) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584202800) (lf 7305631303900850290696) (lf 7584202800) (lf 7584202800))) (node (node (lf 385041) (lf 954846691000483864) (lf 385041) (lf 385041)) (node (lf 32438747504683) (lf 125358016593996) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 1130534357749841932) (lf 7449862223) (lf 7449862223)) (node (lf 7449862207) (lf 6051207673089068548108) (lf 7449862207) (lf 7449862207))) (node (node (lf 99516339626131) (lf 85769021095964) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678096) (lf 954868679756546112) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 999917878626533526) (lf 1103500666968145956) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3342661) (lf 972878684514615316) (lf 3342661) (lf 3342661))) (node (node (lf 7969822190145161576584) (lf 94565114118188) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362592315) (lf 126450951569480) (lf 4362592315) (lf 4362592315)) (node (lf 9003074083391570215076) (lf 138001460822078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 102263641669690) (lf 7305793446681575456800) (lf 102263641669690) (lf 102263641669690)))) (node (node (node (lf 13221568645) (lf 810731500642664472) (lf 972881980096708670) (lf 13221568645)) (node (lf 29140078338083) (lf 8855419039062914973748) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964805) (lf 1103472077786349576) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056437) (lf 747672311913824264) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 9150620972045170425880) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 131956025983066) (lf 1417261) (lf 1417261)) (node (lf 131955221430416) (lf 1130525562193559572) (lf 131955221430416) (lf 131955221430416)) (node (lf 3211529) (lf 7010528436916257636364) (lf 3211529) (lf 3211529))) (node (node (lf 7822230218758660702340) (lf 1035913683048071196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827497320592) (lf 954868681233039424) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12691792317210304249880) (lf 134701315325990) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3342697) (lf 720658410730946582) (lf 3342697) (lf 3342697))) (node (node (lf 18143888187405) (lf 8855419034664868462636) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 1117004865827766348) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 1103512763877933126) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 116557292929096) (lf 882806693175001126) (lf 116557292929096) (lf 116557292929096)))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 999917871512141912) (lf 1122313)) (node (lf 99517413499013) (lf 9150666023434607001652) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 1103500665089097736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 7305766411889671651336) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 810733701276532764) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907596) (lf 136355548954736) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 1130514567211335702) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195157) (lf 7453376395475658784780) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346069) (lf 8043591158634331406380) (lf 48929945346069) (lf 48929945346069)) (node (lf 29140413874196) (lf 8855464081656258527296) (lf 29140413874196) (lf 29140413874196)) (node (lf 1126021967331868874) (lf 134702523875376) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1035911486239457304) (lf 972878684648833046) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 6375858207) (lf 12080185396) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 6051162634893771505672) (lf 61030076604459) (lf 61030076604459)) (node (lf 1117009264881107028) (lf 828759099868315690) (lf 1117009264881107028) (lf 1117009264881107028))))) (node (node (node (node (lf 548883) (lf 1080990361923141643) (lf 891809490222497840) (lf 548883)) (node (lf 88521357631641) (lf 864790091615698996) (lf 88521357631641) (lf 88521357631641)) (node (lf 55530505150469) (lf 1117012562409242714) (lf 55530505150469) (lf 55530505150469)) (node (lf 132507192058063) (lf 828744803935240200) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112710479126669) (lf 83569997840408) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589989) (lf 13690830920) (lf 12416589989) (lf 12416589989)) (node (lf 112713566560397) (lf 1130500272888872972) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445854497302812229816) (lf 6124985642184786214924) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46732801122323) (lf 9150422815860589019164) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 1026922976333529146) (lf 16040452267) (lf 16040452267)) (node (lf 16577716441) (lf 134700912672800) (lf 16577716441) (lf 16577716441)) (node (lf 3162411) (lf 720657311219318804) (lf 3162411) (lf 3162411))) (node (node (lf 119307817394325) (lf 7822284272944942678060) (lf 119307817394325) (lf 119307817394325)) (node (lf 1116998273120764056) (lf 119853210615880) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1035953273856082082) (lf 134704671424600) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 98965106982964) (lf 7305703374689027883040) (lf 98965106982964) (lf 98965106982964)))) (node (node (node (lf 1409359877) (lf 9150287705672744402968) (lf 999910180299456586) (lf 1409359877)) (node (lf 2886000675) (lf 8855355988668131672116) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1080990361923174502) (lf 1630279) (lf 1630279)) (node (lf 16175194289) (lf 6272631650169745866760) (lf 16175194289) (lf 16175194289))) (node (node (lf 385031) (lf 981868288764755992) (lf 385031) (lf 385031)) (node (lf 58827831894059) (lf 136353133035596) (lf 58827831894059) (lf 58827831894059)) (node (lf 1958095) (lf 1130494775867523092) (lf 1958095) (lf 1958095)) (node (lf 17249018097) (lf 7453160222693544607756) (lf 17249018097) (lf 17249018097))) (node (node (lf 99516339658901) (lf 8486421093999130017820) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686383) (lf 1035933474257174592) (lf 16174686383) (lf 16174686383)) (node (lf 1108007568218308758) (lf 1130534359360454692) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260743) (lf 8191237155624174780436) (lf 3260743) (lf 3260743))) (node (node (lf 14698143901) (lf 8412634126500250615852) (lf 14698143901) (lf 14698143901)) (node (lf 864796144299262110) (lf 136347495776328) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616103) (lf 1103500669115629636) (lf 61029942616103) (lf 61029942616103)) (node (lf 1116994970222804999) (lf 828753601907441700) (lf 1116994970222804999) (lf 1116994970222804999)))) (node (node (node (lf 11074183301) (lf 8412526029114077249560) (lf 8191246189211708604484) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 98963160825908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964745) (lf 1130496974085505032) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056439) (lf 7305676339897124077576) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 6641602571436743295004) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 868448) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1130491477466808342) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 8781415867995595816972) (lf 3326217) (lf 3326217))) (node (node (lf 10256524826167014998022) (lf 8486529180390187106332) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557187603) (lf 8412697187890150195264) (lf 3557187603) (lf 3557187603)) (node (lf 16711884953) (lf 1103478677137915946) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 828753600967917590) (lf 3252619) (lf 3252619))) (node (node (lf 17594132365324) (lf 1080958476085887020) (lf 17594132365324) (lf 17594132365324)) (node (lf 141300197744801) (lf 1080976068272013388) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500755045) (lf 138002266128458) (lf 66527500755045) (lf 66527500755045)) (node (lf 126450682888203) (lf 999900283486847014) (lf 126450682888203) (lf 126450682888203)))) (node (node (node (lf 9740205143286557491204) (lf 136349643374616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526040113556504708) (lf 116560715481146) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410282221763) (lf 134699302060040) (lf 120410282221763) (lf 120410282221763)) (node (lf 991351) (lf 7969876220142187741192) (lf 991351) (lf 991351))) (node (node (lf 1450129) (lf 8855247889082935050268) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 864793390150582330) (lf 3288719403) (lf 3288719403)) (node (lf 396363501956268052) (lf 134700241584150) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3227927) (lf 7969903243938975268876) (lf 3227927) (lf 3227927))) (node (node (lf 18143619751945) (lf 9150395803058917769260) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 9150620994035402981440) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070927) (lf 1130511270421233712) (lf 14967070927) (lf 14967070927)) (node (lf 10469212171) (lf 8781532967083465801750) (lf 10469212171) (lf 10469212171))) (node (node (lf 14966595743) (lf 12080382004) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 1035944469642133588) (lf 14161584323) (lf 14161584323)) (node (lf 60480320782378) (lf 7231754255613330292744) (lf 60480320782378) (lf 60480320782378)) (node (lf 1035947767908483083) (lf 972878685991010346) (lf 1035947767908483083) (lf 1035947767908483083))))) (node (node (node (node (lf 1204357) (lf 1117024658043895920) (lf 882809992917844030) (lf 1204357)) (node (lf 106113677893785) (lf 954862082686779444) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907840311491) (lf 1080989262411497568) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080995317645164718) (lf 675614717875765256) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552835717) (lf 918817893310365720) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099600830600) (lf 15301640264) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886822541) (lf 1103490769752735756) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056379) (lf 7010429357724455305228) (lf 2056379) (lf 2056379))) (node (node (lf 46732801187861) (lf 8412580074508629049372) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 8855464078357723643962) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577667223) (lf 1130496975964553252) (lf 16577667223) (lf 16577667223)) (node (lf 3178801) (lf 7305658332095684329492) (lf 3178801) (lf 3178801))) (node (node (lf 101715631349897) (lf 8855301941074556616748) (lf 101715631349897) (lf 101715631349897)) (node (lf 4161232946) (lf 125351037239368) (lf 4161232946) (lf 4161232946)) (node (lf 57181383442468) (lf 16845832296) (lf 57181383442468) (lf 57181383442468)) (node (lf 1116991671687872523) (lf 891813892027105312) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 2483134469) (lf 8043555118842196099096) (lf 1071975470918910040) (lf 2483134469)) (node (lf 15235063971) (lf 8412670159695316156468) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1103458883646619656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 7969732104954111623176) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 1080947480969609240) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96218878664867) (lf 126458065109076) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972615) (lf 134702523645972) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 7305631306099873546252) (lf 3162371) (lf 3162371))) (node (node (lf 117110136316053) (lf 8486457122796149047324) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686381) (lf 8412634137495366893632) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332377) (lf 138001058676774) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195211) (lf 891794097059708948) (lf 3195211) (lf 3195211))) (node (node (lf 14698373279) (lf 954857685445673004) (lf 14698373279) (lf 14698373279)) (node (lf 105565935485086) (lf 954875278302806092) (lf 105565935485086) (lf 105565935485086)) (node (lf 131407143526567) (lf 1103512763743715396) (lf 131407143526567) (lf 131407143526567)) (node (lf 1026926277217255488) (lf 855785095276511268) (lf 1026926277217255488) (lf 1026926277217255488)))) (node (node (node (lf 73735) (lf 9150395792063801491480) (lf 972885278631592004) (lf 73735)) (node (lf 125905692565667) (lf 1026919678201331764) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 138001058430984) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056419) (lf 7969786148149640167432) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 774704904257503260) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 15301689444) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 1130500273559961622) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 891813890684928012) (lf 3260685) (lf 3260685))) (node (node (lf 1252017190627065862) (lf 9150620974244193681436) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12148170899) (lf 9150566950839874437184) (lf 12148170899) (lf 12148170899)) (node (lf 52232909905995) (lf 1130507971483648042) (lf 52232909905995) (lf 52232909905995)) (node (lf 126452897726475) (lf 6494019608349008805910) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 88521223348365) (lf 9150611975841031946284) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 8412697198885266473044) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500755017) (lf 1103512765085892696) (lf 66527500755017) (lf 66527500755017)) (node (lf 112159246516300) (lf 7305793449980110340134) (lf 112159246516300) (lf 112159246516300)))) (node (node (node (lf 106507) (lf 7822284261949826400280) (lf 106507) (lf 106507)) (node (lf 1324114368627269638) (lf 126456320278586) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 119860459299010) (lf 1103463281961631756) (lf 119860459299010) (lf 119860459299010)) (node (lf 2040055) (lf 7969885227341442498568) (lf 2040055) (lf 2040055))) (node (node (lf 5570207763) (lf 10469572636) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 1026922976333332538) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 1130494776672829472) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178785) (lf 1071933684510949388) (lf 3178785) (lf 3178785))) (node (node (lf 396334361072533512) (lf 116559775957036) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 1098977826827436180) (lf 954875276826345544) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332622901280) (lf 1103500667773452336) (lf 53332622901280) (lf 53332622901280)) (node (lf 1035913685262712860) (lf 972859989864153110) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 12819095703) (lf 131953475846196) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1117009263874359380) (lf 15235342531) (lf 15235342531)) (node (lf 16175177901) (lf 630578721601978376) (lf 16175177901) (lf 16175177901)) (node (lf 126452897726560) (lf 7231979454286396899370) (lf 126452897726560) (lf 126452897726560)))))) (node (node (node (node (node (lf 286725) (lf 1035953267681312868) (lf 891813893100847152) (lf 286725)) (node (lf 53328528777241) (lf 864790089333997620) (lf 53328528777241) (lf 53328528777241)) (node (lf 42336097181763) (lf 1117012562409160794) (lf 42336097181763) (lf 42336097181763)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 9150449835259330035736) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035923583015338118) (lf 116561118134336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167988748) (lf 1130491476795719692) (lf 5167988748) (lf 5167988748)) (node (lf 8121139288) (lf 8191327221019652587528) (lf 8121139288) (lf 8121139288))) (node (node (lf 14161191059) (lf 125354795368476) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 8412670162993851039802) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 1130507970812559392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227941) (lf 7969669061156398088212) (lf 3227941) (lf 3227941))) (node (node (lf 88520954929289) (lf 11543593004) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 1117004865827602504) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 1130534360165761072) (lf 7181475939) (lf 7181475939)) (node (lf 94565113888779) (lf 828753601639006240) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 1597575) (lf 7084252369413516525592) (lf 972885284000301124) (lf 1597575)) (node (lf 864779649745649816) (lf 1080962874132201524) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 125908377182341) (lf 1117024657037197408) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856913457) (lf 828750301493461000) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918828892453707908) (lf 954846690329395224) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166882259080) (lf 116561923440716) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731147) (lf 1130525561656688652) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 8191020978444014092300) (lf 2007277) (lf 2007277))) (node (node (lf 86321931657363) (lf 954848888547246108) (lf 86321931657363) (lf 86321931657363)) (node (lf 11215908654132681342992) (lf 1116994970223198266) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577716375) (lf 1130507971080994852) (lf 16577716375) (lf 16577716375)) (node (lf 3178821) (lf 7305703368091958116372) (lf 3178821) (lf 3178821))) (node (node (lf 7969714099905612644488) (lf 94564443029548) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824107) (lf 125351439925320) (lf 12550824107) (lf 12550824107)) (node (lf 1099008066820260036) (lf 1103500668712976446) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 14630838362) (lf 7305766425083811184672) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 9463472261) (lf 9150359763266782461976) (lf 7969885257028256448574) (lf 9463472261)) (node (lf 15235113123) (lf 981883681256456244) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 1130485978969063432) (lf 15503777987) (lf 15503777987)) (node (lf 679987) (lf 7305658325498614562824) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 9150611964845915668504) (lf 1302663) (lf 1302663)) (node (lf 102266259734699) (lf 125358956118106) (lf 102266259734699) (lf 102266259734699)) (node (lf 16107815116) (lf 1130514567077117972) (lf 16107815116) (lf 16107815116)) (node (lf 3293443) (lf 7305658327697637818380) (lf 3293443) (lf 3293443))) (node (node (lf 6641530511650192507012) (lf 981870487788011548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174817457) (lf 8043735284817523802176) (lf 16174817457) (lf 16174817457)) (node (lf 53332287234073) (lf 1130514568285077542) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 828750302432985110) (lf 3318163) (lf 3318163))) (node (node (lf 119859250954386) (lf 8412697176895033917484) (lf 119859250954386) (lf 119859250954386)) (node (lf 4362584096) (lf 1035940071327137868) (lf 4362584096) (lf 4362584096)) (node (lf 1108016365720846534) (lf 1130525565549002822) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1116998269764829248) (lf 7969786164642314584102) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 1237127) (lf 116558433779736) (lf 1071965570348154950) (lf 1237127)) (node (lf 12148056197) (lf 9150620987438333214772) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 1130512367248523272) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 972878683709308936) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 98966515908636) (lf 11879456909) (lf 11879456909)) (node (lf 130303739076749) (lf 136354877866086) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1130511268676403222) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 855760901994168332) (lf 3260687) (lf 3260687))) (node (node (lf 1253401) (lf 810742495758942252) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 1116998268757999680) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967070931) (lf 1130525563669954602) (lf 14967070931) (lf 14967070931)) (node (lf 981868290710913048) (lf 8781442895090918227990) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 6375612447) (lf 9150666019036560490540) (lf 6375612447) (lf 6375612447)) (node (lf 1153027619828400288) (lf 116555346870356) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 13282196226605860044900) (lf 5460866824533992112136) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 1117004865827602443) (lf 972868785957175334) (lf 1117004865827602443) (lf 1117004865827602443))))) (node (node (node (node (lf 286731) (lf 1117018060974129252) (lf 855780693203468336) (lf 286731)) (node (lf 87045020344130017658339344) (lf 864790090944610356) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55530505183301) (lf 1035947768177016922) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960551) (lf 5903633718300100444168) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000834017453136398098442) (lf 83569326751768) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416589991) (lf 126456722931776) (lf 12416589991) (lf 12416589991)) (node (lf 15906480331) (lf 1103475376589717516) (lf 15906480331) (lf 15906480331)) (node (lf 141303956054201) (lf 5534689831825006821388) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1728659) (lf 837755299040804892) (lf 1728659) (lf 1728659)) (node (lf 16040468655) (lf 981886980462428218) (lf 16040468655) (lf 16040468655)) (node (lf 14564352199) (lf 1103500666699710496) (lf 14564352199) (lf 14564352199)) (node (lf 3260711) (lf 7231844334202947633172) (lf 3260711) (lf 3260711))) (node (node (lf 119307280507017) (lf 9150422824656682041388) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711688377) (lf 1035944469373550664) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 134703463465030) (lf 15369789603) (lf 15369789603)) (node (lf 918833285130780683) (lf 7969759139746015428640) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 873787397950718084) (lf 8486204919017992585240) (lf 108864000032838) (lf 873787397950718084)) (node (lf 1335331) (lf 8412634130898297126964) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 1080989262411546724) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175194349) (lf 7453205256490795139080) (lf 16175194349) (lf 16175194349))) (node (node (lf 647185) (lf 8855392002071987912728) (lf 647185) (lf 647185)) (node (lf 58827026571307) (lf 126457528238156) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695947) (lf 1130491477332590612) (lf 1695947) (lf 1695947)) (node (lf 7919747166) (lf 6272568601973985820684) (lf 7919747166) (lf 7919747166))) (node (node (lf 117108525670547) (lf 1080949679992668188) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 981890277923422272) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621060246) (lf 1103503965503078436) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3162439) (lf 101165002719252) (lf 3162439) (lf 3162439))) (node (node (lf 7969822190145161560200) (lf 1080958476085690412) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362592303) (lf 1080990361923141704) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820014244) (lf 1130534361105285182) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 981886979388424203) (lf 882793494874718240) (lf 981886979388424203) (lf 981886979388424203)))) (node (node (node (lf 10000375941) (lf 7822230218754297856024) (lf 1071961172301643838) (lf 10000375941)) (node (lf 55528894341157) (lf 9150566944242804670516) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259987013) (lf 1103473177297993736) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007267) (lf 8781397851398063046664) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 1080947480969691160) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 136354072559706) (lf 26941055131685) (lf 26941055131685)) (node (lf 16107815056) (lf 134700107366420) (lf 16107815056) (lf 16107815056)) (node (lf 3227913) (lf 7453250294686092181516) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957683957892) (lf 85769021292572) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 8855392024062220468288) (lf 1466419) (lf 1466419)) (node (lf 12691900403601361141784) (lf 137999850209318) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3285391) (lf 6272631657866327261206) (lf 3285391) (lf 3285391))) (node (node (lf 2147721236) (lf 9150566939844758159404) (lf 2147721236) (lf 2147721236)) (node (lf 106115691389089) (lf 8486529206778466173004) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720617126) (lf 1130534361642156102) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 119855827861576) (lf 891813892429758502) (lf 119855827861576) (lf 119855827861576)))) (node (node (node (lf 9739988966106397196292) (lf 126454038577176) (lf 1071975465952804952) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 105565599039546) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 1130522262853320712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007253) (lf 7969849198544423469064) (lf 2007253) (lf 2007253))) (node (node (lf 1187977) (lf 8412526031313100505116) (lf 1187977) (lf 1187977)) (node (lf 1062944631225090188) (lf 7822284280641524072506) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1103500666028621846) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227925) (lf 7969885229540465754124) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768329) (lf 810742497369554988) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557064724) (lf 9150611986836148224064) (lf 3557064724) (lf 3557064724)) (node (lf 1826911) (lf 138001058758704) (lf 1826911) (lf 1826911)) (node (lf 1035911484024225803) (lf 101165136936982) (lf 1035911484024225803) (lf 1035911484024225803))) (node (node (lf 1319071) (lf 112162266251316) (lf 1319071) (lf 1319071)) (node (lf 5033746499) (lf 1026937270387376212) (lf 5033746499) (lf 5033746499)) (node (lf 58830516477995) (lf 6124949611188743929864) (lf 58830516477995) (lf 58830516477995)) (node (lf 1117009263874179083) (lf 7969786166841337839658) (lf 1117009263874179083) (lf 1117009263874179083))))) (node (node (node (node (lf 548899) (lf 1117019160485757030) (lf 7969903263730184568880) (lf 548899)) (node (lf 106113677910173) (lf 8855301945472603127860) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 9150666044325327929434) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507192058031) (lf 7231799291609604079624) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552868493) (lf 1080947480969412632) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879620745) (lf 14227767368) (lf 11879620745) (lf 11879620745)) (node (lf 15906480325) (lf 134702523580428) (lf 15906480325) (lf 15906480325)) (node (lf 1121531563521802424) (lf 6272559594774731063308) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 29139004497941) (lf 864776895194464284) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 102261695709242) (lf 12819226791) (lf 12819226791)) (node (lf 14967054487) (lf 137999447556128) (lf 14967054487) (lf 14967054487)) (node (lf 3195179) (lf 6272631656766815633428) (lf 3195179) (lf 3195179))) (node (node (lf 101715094446217) (lf 8043645201829859950636) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 119853881704520) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 134705074077790) (lf 1876069) (lf 1876069)) (node (lf 1026919677798285323) (lf 792721502327144480) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 2483101701) (lf 94568200896536) (lf 111063023288394) (lf 2483101701)) (node (lf 11208532131) (lf 9150503893848021368884) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 1117019159479009382) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177905) (lf 6493992579054663139336) (lf 16175177905) (lf 16175177905))) (node (node (lf 385055) (lf 9150566928849641881624) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 119860995244116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 1130496974890811412) (lf 13893198023) (lf 13893198023)) (node (lf 17249018049) (lf 675616916899020812) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525703317) (lf 918820093004709916) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607919) (lf 105560230395968) (lf 132504104607919) (lf 132504104607919)) (node (lf 1777753) (lf 1130496976098770982) (lf 1777753) (lf 1777753)) (node (lf 3293511) (lf 882786897804951572) (lf 3293511) (lf 3293511))) (node (node (lf 12550643859) (lf 8486421102795223040044) (lf 12550643859) (lf 12550643859)) (node (lf 105565935583406) (lf 1117024657037197384) (lf 105565935583406) (lf 105565935583406)) (node (lf 57731273252903) (lf 1103503967650562116) (lf 57731273252903) (lf 57731273252903)) (node (lf 1116994970222805003) (lf 828755800930730020) (lf 1116994970222805003) (lf 1116994970222805003)))) (node (node (node (lf 13221666949) (lf 8486313005409049673752) (lf 891820485338775620) (lf 13221666949)) (node (lf 11611185315) (lf 1080962874132398132) (lf 11611185315) (lf 11611185315)) (node (lf 57729259986953) (lf 1103478674856214536) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023651) (lf 765686710423339016) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 774704902646890524) (lf 1140957193) (lf 1140957193)) (node (lf 26391299309604) (lf 16107044960) (lf 26391299309604) (lf 26391299309604)) (node (lf 1745107) (lf 1130493676490096662) (lf 1745107) (lf 1745107)) (node (lf 3178765) (lf 7305703363693911605260) (lf 3178765) (lf 3178765))) (node (node (lf 10256524826167014998022) (lf 1026906484061798428) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959840787) (lf 8486484164185122619456) (lf 3959840787) (lf 3959840787)) (node (lf 136903762026649) (lf 1130500274902138922) (lf 136903762026649) (lf 136903762026649)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075))) (node (node (lf 10805813397) (lf 1116987273641721900) (lf 10805813397) (lf 10805813397)) (node (lf 106115288670369) (lf 1117004865827848268) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498697) (lf 1130534361910591562) (lf 57731273498697) (lf 57731273498697)) (node (lf 9060565064) (lf 101166210678822) (lf 9060565064) (lf 9060565064)))) (node (node (node (lf 9740205143287027277830) (lf 9150422813661565763608) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1324083581831888902) (lf 119859250413626) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 981897982156300482) (lf 137997836943368) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8121147495) (lf 882780300735184904) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 9150395794262824747036) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 9150449853951027707962) (lf 3288719399) (lf 3288719399)) (node (lf 46734747664404) (lf 137998776467478) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277079) (lf 8191264172823892541452) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233365) (lf 105564659515436) (lf 48930482233365) (lf 48930482233365)) (node (lf 1098979476296319140) (lf 1080969471202246720) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610177917086) (lf 1103490772168654896) (lf 122610177917086) (lf 122610177917086)) (node (lf 864776894657298443) (lf 7969885235038023893014) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 1302679) (lf 125356405981236) (lf 1302679) (lf 1302679)) (node (lf 15235326147) (lf 8855473099850629562452) (lf 15235326147) (lf 15235326147)) (node (lf 58830449360938) (lf 7305541231908302716936) (lf 58830449360938) (lf 58830449360938)) (node (lf 119855827992666) (lf 999900283755282474) (lf 119855827992666) (lf 119855827992666))))) (node (node (node (node (lf 1335429) (lf 1117024657037197323) (lf 972881985465417790) (lf 1335429)) (node (lf 106113677893777) (lf 981883680853655604) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182403) (lf 1117018059967332448) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957436039342) (lf 8781325793804024987656) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 112711552966797) (lf 8412634115505134338072) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882275492) (lf 15435874376) (lf 101166882275492) (lf 101166882275492)) (node (lf 1062962225558880396) (lf 1130512367516958732) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2105595) (lf 7231790286609372577804) (lf 2105595) (lf 2105595))) (node (node (lf 83417800140907063963435012) (lf 8486367050803601473564) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 9150611983537613340730) (lf 1450033) (lf 1450033)) (node (lf 14967005383) (lf 1103478676735262756) (lf 14967005383) (lf 14967005383)) (node (lf 3211569) (lf 747678908983590932) (lf 3211569) (lf 3211569))) (node (node (lf 119307817394313) (lf 9150449846254446313516) (lf 119307817394313) (lf 119307817394313)) (node (lf 4161232938) (lf 7114326088) (lf 4161232938) (lf 4161232938)) (node (lf 55531914428452) (lf 134706147819630) (lf 55531914428452) (lf 55531914428452)) (node (lf 12482723851) (lf 909828290536620064) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 4630618117) (lf 774702705234247704) (lf 1071978769453793374) (lf 4630618117)) (node (lf 11476983971) (lf 8486457135990288580660) (lf 11476983971) (lf 11476983971)) (node (lf 12027736542807803314182) (lf 1130480481410842632) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 974931) (lf 738665112659066888) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 1116976278525444120) (lf 1187975) (lf 1187975)) (node (lf 102816082665643) (lf 14227947604) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 138001058529300) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 7453205258689818394636) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626117) (lf 954848890023739420) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751766673) (lf 8486421113790339317824) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 1130507971215212582) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293515) (lf 909808495569223700) (lf 3293515) (lf 3293515))) (node (node (lf 14698373267) (lf 8412670155297269645356) (lf 14698373267) (lf 14698373267)) (node (lf 105015844126878) (lf 9150539935839179931724) (lf 105015844126878) (lf 105015844126878)) (node (lf 127008828350631) (lf 1130534361507938372) (lf 127008828350631) (lf 127008828350631)) (node (lf 1035933476472012864) (lf 101166076461092) (lf 1035933476472012864) (lf 1035933476472012864)))) (node (node (node (lf 188423) (lf 102264782405656) (lf 1071964470836527172) (lf 188423)) (node (lf 125906229436579) (lf 8855464075059188760628) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745161) (lf 1103486371437723656) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056403) (lf 792708308187611144) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 8412490002516081475612) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 131956697071716) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 134702523662358) (lf 1794259) (lf 1794259)) (node (lf 3293453) (lf 909828289194442764) (lf 3293453) (lf 3293453))) (node (node (lf 10268893331) (lf 1080949679992946716) (lf 10268893331) (lf 10268893331)) (node (lf 12550824099) (lf 1026926274868412480) (lf 12550824099) (lf 12550824099)) (node (lf 51683154083914) (lf 1130511270018580522) (lf 51683154083914) (lf 51683154083914)) (node (lf 702645113813434392) (lf 7010528442413815775254) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 87971467526284) (lf 1035922479409578028) (lf 87971467526284) (lf 87971467526284)) (node (lf 869299194036617376) (lf 981901274113589332) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66528037642341) (lf 134705073422430) (lf 66528037642341) (lf 66528037642341)) (node (lf 1026932871938015243) (lf 882796793409601574) (lf 1026932871938015243) (lf 1026932871938015243)))) (node (node (node (lf 352267) (lf 8043645190834743672856) (lf 352267) (lf 352267)) (node (lf 10847144907794593103878) (lf 12483117114) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860593516738) (lf 1130484879725854732) (lf 119860593516738) (lf 119860593516738)) (node (lf 2023655) (lf 891787499989942280) (lf 2023655) (lf 2023655))) (node (node (lf 5570224147) (lf 112160655638556) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 102261695512634) (lf 4228243499) (lf 4228243499)) (node (lf 117112149942421) (lf 1130496975696117792) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211553) (lf 6124994653782087483412) (lf 3211553) (lf 3211553))) (node (node (lf 88520954929301) (lf 119858310889516) (lf 88520954929301) (lf 88520954929301)) (node (lf 1098979476296204436) (lf 112156629106760) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510329888) (lf 1103503966308384816) (lf 6510329888) (lf 6510329888)) (node (lf 1035913683047514123) (lf 1071939182069088278) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 14966579351) (lf 136351522422836) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 9150666041026793046100) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 6124985639985762959368) (lf 15906676941) (lf 15906676941)) (node (lf 126450683084811) (lf 7969849217236121141290) (lf 126450683084811) (lf 126450683084811)))))) (node (node (node (node (node (lf 548869) (lf 1035953265466703883) (lf 972878686393663536) (lf 548869)) (node (lf 53330676293661) (lf 7527136372163099492404) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128323) (lf 1026940568922259546) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129856929895) (lf 7453151213295266594824) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 80999653353768227677749252) (lf 918817891968155672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 119859653066816) (lf 11879637157) (lf 11879637157)) (node (lf 42336164282380) (lf 1103472078054785036) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121024600) (lf 972852293282758664) (lf 8121024600) (lf 8121024600))) (node (node (lf 1237139) (lf 126454307012636) (lf 1237139) (lf 1237139)) (node (lf 11879702699) (lf 954865382698156090) (lf 11879702699) (lf 11879702699)) (node (lf 1098995421161226388) (lf 1103489671583268896) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162407) (lf 675621314945531924) (lf 3162407) (lf 3162407))) (node (node (lf 101715631349911) (lf 136350985551916) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622837) (lf 981901273039798344) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 134702926594110) (lf 7181492323) (lf 7181492323)) (node (lf 1116987274648551468) (lf 7305658338692754096160) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1335443) (lf 702645109585575960) (lf 107764488405060) (lf 1335443)) (node (lf 864779649745649808) (lf 1116991671688036404) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276964839618) (lf 1035953265735155812) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584202856) (lf 7010483398720960593928) (lf 7584202856) (lf 7584202856))) (node (node (lf 139275) (lf 8412670144302153367576) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 119860458373196) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 134699570495500) (lf 6375989319) (lf 6375989319)) (node (lf 140754267570412) (lf 666609717644263436) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 99516071190675) (lf 1026906483658915868) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 9150666026733141884986) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577519767) (lf 1103490771363348516) (lf 16577519767) (lf 16577519767)) (node (lf 3195205) (lf 792714905257377812) (lf 3195205) (lf 3195205))) (node (node (lf 7969822190145161576596) (lf 1026915279751938092) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998078634) (lf 1080989262411497544) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1099008066820260004) (lf 1130525565012131902) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1106016) (lf 7969849211738563002400) (lf 1106016) (lf 1106016)))) (node (node (node (lf 10000343173) (lf 98966247473176) (lf 891817186803892286) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 8412697181293080428596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 1103469878763061256) (lf 15503843527) (lf 15503843527)) (node (lf 64877763379250) (lf 7453232278088559411208) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1433735) (lf 1035911484293300248) (lf 1433735) (lf 1433735)) (node (lf 102266125508770) (lf 126458467762266) (lf 102266125508770) (lf 102266125508770)) (node (lf 13826097296) (lf 1103500665894404116) (lf 13826097296) (lf 13826097296)) (node (lf 3318163) (lf 7453232280287582666764) (lf 3318163) (lf 3318163))) (node (node (lf 7822122132367603810436) (lf 8855419025868775440412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686353) (lf 954868680561950784) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769369) (lf 1103500667102363686) (lf 66526963769369) (lf 66526963769369)) (node (lf 3228009) (lf 7305631311597431685142) (lf 3228009) (lf 3228009))) (node (node (lf 119859250970770) (lf 8486484153190006341676) (lf 119859250970770) (lf 119859250970770)) (node (lf 35738289045536) (lf 112157300359244) (lf 35738289045536) (lf 35738289045536)) (node (lf 1108016365720846502) (lf 134703462809670) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1116998268757737483) (lf 8781442903887011250214) (lf 1116998268757737483) (lf 1116998268757737483)))) (node (node (node (lf 1368199) (lf 119856968712216) (lf 972888577166475338) (lf 1368199)) (node (lf 15369412773) (lf 1080962874132480052) (lf 15369412773) (lf 15369412773)) (node (lf 58829979607107) (lf 1103492968507588616) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 101164197412872) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187981) (lf 810733699665920028) (lf 1187981) (lf 1187981)) (node (lf 792728653582860428) (lf 16107044970) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 1103490770423824406) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 7305793435686459179020) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768341) (lf 7527082324569524437036) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557179428) (lf 8486529200181396406336) (lf 3557179428) (lf 3557179428)) (node (lf 14967070923) (lf 138000118644778) (lf 14967070923) (lf 14967070923)) (node (lf 83571944194072) (lf 855785094336987158) (lf 83571944194072) (lf 83571944194072))) (node (node (lf 4228112407) (lf 102266661453876) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1080980466318442580) (lf 1597507) (lf 1597507)) (node (lf 13282160193960349040712) (lf 5534653800828964536328) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 116557293027412) (lf 8781623047872106397734) (lf 116557293027412) (lf 116557293027412))))) (node (node (node (node (lf 548875) (lf 1117018059967332363) (lf 882802290967740464) (lf 548875)) (node (lf 87046200935750735069642768) (lf 8412580087702768582708) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042054213) (lf 8855473103149164445786) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960527) (lf 6124994647185017716744) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000834017453136196747268) (lf 1026904284635660312) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879637129) (lf 12885770304) (lf 11879637129) (lf 11879637129)) (node (lf 13758980237) (lf 1130496974353940492) (lf 13758980237) (lf 13758980237)) (node (lf 1153058410315284696) (lf 5903624713299868942348) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1220629) (lf 8412553052910864777244) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 8855419042361449857082) (lf 11745452199) (lf 11745452199)) (node (lf 14564352151) (lf 1103503965234642976) (lf 14564352151) (lf 14564352151)) (node (lf 3309863) (lf 7305631310497920057364) (lf 3309863) (lf 3309863))) (node (node (lf 119309428007063) (lf 864785691287486508) (lf 119309428007063) (lf 119309428007063)) (node (lf 136902151184537) (lf 116555346772040) (lf 136902151184537) (lf 136902151184537)) (node (lf 15504007363) (lf 134703731900490) (lf 15504007363) (lf 15504007363)) (node (lf 954862086109429812) (lf 765699904562872352) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 1089541) (lf 702645111867277336) (lf 1071965575314260038) (lf 1089541)) (node (lf 2617548835) (lf 8486421107193269551156) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1117018059967381604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248952559) (lf 7969714090555602108424) (lf 17248952559) (lf 17248952559))) (node (node (lf 253963) (lf 9150539907251877609496) (lf 253963) (lf 253963)) (node (lf 58826892337187) (lf 13691076684) (lf 58826892337187) (lf 58826892337187)) (node (lf 1695943) (lf 1103472078591655956) (lf 1695943) (lf 1695943)) (node (lf 7919747134) (lf 6493929530858903093260) (lf 7919747134) (lf 7919747134))) (node (node (lf 117110136283283) (lf 1116978477548503068) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849709) (lf 105559559307328) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108004269683425430) (lf 134701181108260) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3211591) (lf 7231979442191768993812) (lf 3211591) (lf 3211591))) (node (node (lf 10671595667) (lf 1116987273641525292) (lf 10671595667) (lf 10671595667)) (node (lf 106115691405487) (lf 1117019159478976584) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892455) (lf 1103490773510832196) (lf 1892455) (lf 1892455)) (node (lf 102261695397899) (lf 891800694129475616) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 11074117765) (lf 8043591147639215128600) (lf 7453376426261984362564) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 1026919677798645812) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 1130494775062216712) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 6494019600652427411464) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 1116976278525526040) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 15301640288) (lf 26941055131661) (lf 26941055131661)) (node (lf 16107798672) (lf 137998642249748) (lf 16107798672) (lf 16107798672)) (node (lf 3260681) (lf 8191120057635816423436) (lf 3260681) (lf 3260681))) (node (node (lf 7822230220957885309060) (lf 1080949679992864796) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857203) (lf 9150539929242110165056) (lf 3959857203) (lf 3959857203)) (node (lf 16711885013) (lf 1103512761730449446) (lf 16711885013) (lf 16711885013)) (node (lf 3309935) (lf 6493992586751244533782) (lf 3309935) (lf 3309935))) (node (node (lf 2147721228) (lf 1026915279752134700) (lf 2147721228) (lf 2147721228)) (node (lf 141300197744825) (lf 1026932872340865100) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870067985174806694) (lf 1130525565817438282) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9060483144) (lf 909828290939273254) (lf 9060483144) (lf 9060483144)))) (node (node (node (lf 79791760533807327459983364) (lf 10201415704) (lf 1071978764487688286) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 12482838586) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 1103503963624030216) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007221) (lf 7305793433487435923464) (lf 2007221) (lf 2007221))) (node (node (lf 11879587985) (lf 8486313007608072929308) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693858444) (lf 8043645209526441345082) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48384216547396) (lf 1103503964563554326) (lf 48384216547396) (lf 48384216547396)) (node (lf 3162391) (lf 891789699013197836) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233367) (lf 8412526040109193527340) (lf 48930482233367) (lf 48930482233367)) (node (lf 101716973740181) (lf 1035933474525855808) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510338139) (lf 1130507971886301232) (lf 6510338139) (lf 6510338139)) (node (lf 1080947482513244184) (lf 7305793441184017317910) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 10805829783) (lf 116560312827956) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 8855464092651374805076) (lf 13356277955) (lf 13356277955)) (node (lf 60480320979018) (lf 6272523563778688778248) (lf 60480320979018) (lf 60480320979018)) (node (lf 119855827910746) (lf 792726999885283370) (lf 119855827910746) (lf 119855827910746))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019159478976523) (lf 8781623053369664536624) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 9150449850652492824628) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115941660810297348) (lf 1035953265466703968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957436235982) (lf 7305586267904576503816) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 95118293049477) (lf 1116976278525247512) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416491657) (lf 14630469704) (lf 12416491657) (lf 12416491657)) (node (lf 13758931085) (lf 138001058463756) (lf 13758931085) (lf 13758931085)) (node (lf 1153058410180837560) (lf 6493920523659648335884) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46731190542357) (lf 7822284264148849655836) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 1116994970223116346) (lf 16040452263) (lf 16040452263)) (node (lf 16577667271) (lf 1130534359092019232) (lf 16577667271) (lf 16577667271)) (node (lf 3244331) (lf 6493992585651732906004) (lf 3244331) (lf 3244331))) (node (node (lf 119307280490633) (lf 864785692898099244) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576115755) (lf 1080983764853276744) (lf 34638576115755) (lf 34638576115755)) (node (lf 57731139018789) (lf 138003608961118) (lf 57731139018789) (lf 57731139018789)) (node (lf 98963160465419) (lf 855785095008075808) (lf 98963160465419) (lf 98963160465419)))) (node (node (node (lf 4630585349) (lf 7084324427007554584600) (lf 999917876880851032) (lf 4630585349)) (node (lf 11476967587) (lf 8043735278220454035508) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 9150666050922397696102) (lf 56630151028807) (lf 56630151028807)) (node (lf 17248952497) (lf 7231862342004387381256) (lf 17248952497) (lf 17248952497))) (node (node (lf 647199) (lf 1026904284635856920) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 14227865684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1103478675661520916) (lf 14966972619) (lf 14966972619)) (node (lf 17248952513) (lf 6493974566855176880140) (lf 17248952513) (lf 17248952513))) (node (node (lf 99516071190661) (lf 9150503880653881835548) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460909) (lf 1116998268757803072) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332425) (lf 1130500274633703462) (lf 53332287332425) (lf 53332287332425)) (node (lf 3342663) (lf 8781532965983954173972) (lf 3342663) (lf 3342663))) (node (node (lf 14698127507) (lf 9150503889449974857772) (lf 14698127507) (lf 14698127507)) (node (lf 105565935583390) (lf 954875277631717452) (lf 105565935583390) (lf 105565935583390)) (node (lf 61029808136231) (lf 1130525565414785092) (lf 61029808136231) (lf 61029808136231)) (node (lf 105562176553024) (lf 765702103586127908) (lf 105562176553024) (lf 105562176553024)))) (node (node (node (lf 13221798021) (lf 810731502924365848) (lf 8781541999571487998020) (lf 13221798021)) (node (lf 12148056227) (lf 1116991671688233012) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745221) (lf 1130500272620437512) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023635) (lf 7231916385199915925512) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 7527046286976412385308) (lf 2214731789) (lf 2214731789)) (node (lf 24741830492172) (lf 16643981408) (lf 24741830492172) (lf 24741830492172)) (node (lf 14698586323) (lf 1130494776001740822) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 792710507210866700) (lf 3195149) (lf 3195149))) (node (node (lf 1252013892092182534) (lf 9150611967044938924060) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12550840499) (lf 981890278997311552) (lf 12550840499) (lf 12550840499)) (node (lf 136354006204568) (lf 134702523826218) (lf 136354006204568) (lf 136354006204568)) (node (lf 3219847) (lf 747680008495218710) (lf 3219847) (lf 3219847))) (node (node (lf 10805813389) (lf 8486529189186280128556) (lf 10805813389) (lf 10805813389)) (node (lf 141300197695665) (lf 9150666036628746534988) (lf 141300197695665) (lf 141300197695665)) (node (lf 66528037642343) (lf 1103503968992739416) (lf 66528037642343) (lf 66528037642343)) (node (lf 131950455947336) (lf 1071957877524906022) (lf 131950455947336) (lf 131950455947336)))) (node (node (node (lf 10268844169) (lf 864774696171208728) (lf 10268844169) (lf 10268844169)) (node (lf 10847144907794593103878) (lf 12483035194) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113263389532354) (lf 1103512759717183496) (lf 113263389532354) (lf 113263389532354)) (node (lf 974951) (lf 8781532959386884407304) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 102265050841116) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 954865381221662778) (lf 4228259887) (lf 4228259887)) (node (lf 48384216432660) (lf 1130534358420930582) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293463) (lf 909804097522712588) (lf 3293463) (lf 3293463))) (node (node (lf 48929945329673) (lf 11543314476) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098979476296319124) (lf 1116998268758081600) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690018337) (lf 1130512369932877872) (lf 53332690018337) (lf 53332690018337)) (node (lf 954848891969896476) (lf 891795196571336726) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 1564831) (lf 126455917625396) (lf 1564831) (lf 1564831)) (node (lf 13624729795) (lf 9150621005030519259220) (lf 13624729795) (lf 13624729795)) (node (lf 16175177957) (lf 7453115184498247565320) (lf 16175177957) (lf 16175177957)) (node (lf 1117012562409111563) (lf 101166479114282) (lf 1117012562409111563) (lf 1117012562409111563))))) (node (node (node (node (lf 1597573) (lf 6346382606463792283672) (lf 104465953521726) (lf 1597573)) (node (lf 106113677861009) (lf 98962489540660) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377247941) (lf 1117019159478976608) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080995317645164718) (lf 6125039683181291503624) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 774704907479523460) (lf 918817893981454360) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 96768164659336) (lf 868424) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 1130514566540247052) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 7305577262904345001996) (lf 2056429) (lf 2056429))) (node (node (lf 83418980732527781374738436) (lf 864776897476165660) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 1035930175990972474) (lf 35737416622125) (lf 35737416622125)) (node (lf 14161600663) (lf 1130500274499485732) (lf 14161600663) (lf 14161600663)) (node (lf 3244337) (lf 6494019607249497178132) (lf 3244337) (lf 3244337))) (node (node (lf 119309428072601) (lf 918828887084433452) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959832618) (lf 131948912312392) (lf 3959832618) (lf 3959832618)) (node (lf 57181383196708) (lf 138004682702958) (lf 57181383196708) (lf 57181383196708)) (node (lf 12885426187) (lf 972878685319921696) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 2483200005) (lf 8412490000317058220056) (lf 130854232637544) (lf 2483200005)) (node (lf 12013854883) (lf 954862084163272756) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106405347334) (lf 1103463281693196296) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 974899) (lf 828753600028393480) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 8486529178191163850776) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 131955623329876) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 1130507970007253012) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 720652913172807692) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 8855392004271011168284) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607917) (lf 918839884214009920) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972287513) (lf 1103489671985922086) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178841) (lf 999880488116797460) (lf 3178841) (lf 3178841))) (node (node (lf 102265185861778) (lf 954857686116761644) (lf 102265185861778) (lf 102265185861778)) (node (lf 1581121) (lf 981896876067078220) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 1130514570432561222) (lf 135805726941351) (lf 135805726941351)) (node (lf 105560230330375) (lf 828755801064947750) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 319495) (lf 105563317338136) (lf 909835983359918150) (lf 319495)) (node (lf 12148121765) (lf 9150611980239078457396) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1130507969201946632) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 855785093397463048) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 8486276978811053899804) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 136354743648356) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 138001058545686) (lf 1728707) (lf 1728707)) (node (lf 3162383) (lf 972878683977744396) (lf 3162383) (lf 3162383))) (node (node (lf 10671562903) (lf 1116978477548781596) (lf 10671562903) (lf 10671562903)) (node (lf 12550824083) (lf 1035933474257371200) (lf 12550824083) (lf 12550824083)) (node (lf 6308978770) (lf 1130512369530224682) (lf 6308978770) (lf 6308978770)) (node (lf 864774700399067160) (lf 828759098526138390) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 1302559) (lf 8855473077860397006892) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 9150566961834990714964) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129454227529) (lf 1130534363252768862) (lf 62129454227529) (lf 62129454227529)) (node (lf 112159246598220) (lf 7969885243834116915238) (lf 112159246598220) (lf 112159246598220)))) (node (node (node (lf 614411) (lf 8412580072309605793816) (lf 614411) (lf 614411)) (node (lf 11745419427) (lf 136351925076026) (lf 11745419427) (lf 11745419427)) (node (lf 1679437) (lf 1103464381473275916) (lf 1679437) (lf 1679437)) (node (lf 2039929) (lf 8781541966586139164680) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 116558702215196) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 1116994970222919738) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1130500274231050272) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244321) (lf 6493929535256949604372) (lf 3244321) (lf 3244321))) (node (node (lf 84122774184073) (lf 11543511084) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 1026932871938015304) (lf 12953526453) (lf 12953526453)) (node (lf 6510280736) (lf 1130525564072607792) (lf 6510280736) (lf 6510280736)) (node (lf 85770967531548) (lf 828752502127362080) (lf 85770967531548) (lf 85770967531548))) (node (node (lf 14966841503) (lf 837768493180338228) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1026940568519573594) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 6493920521460625080328) (lf 15906676909) (lf 15906676909)) (node (lf 9060565088) (lf 855777394668585002) (lf 9060565088) (lf 9060565088)))))))
set_option maxRecDepth 524288 in
private def p37148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b04364873122db45b4038519b817610ec37191938ea61cc28c7c70f0e8a1cd28c6c22d059144f611982769b071a648924c27a326309c62b80db231e33fa110c1db0441309e8b58437231a07dc89e919301a635b40228d371aaa1a7c32d86530c960a5c2e38d831a3e169c17485b3184e028a6b9c2b11641309e24b848f1ae635e42cb85eb184d45e634e869b22f146561f68440a32707dc8c6916b1a6e10dc8cd9195232544f634d913ca3371a6c03e8d5521fe0c448ccc0270591464e8c5830300be1a6c05d86e30d821c2c1de83111aaa08cc8c9519786220b228c7c69b231e0ed28cad1972323367c67f518d886e462c8b58d370606017c34d869922b2324c893807b1aaa46448ca918d01760ef4067912919b607a42ba8d7ea32f07848948cdaa32b08cc181805f0dc61b04385919384ee16cc6c151918d360ed464980d719fe463e1e68d6ca31b01ec0ef81f10176035c67f518b8d3212942548d7921a635da8c4c9df0c1a27828c3c1f10779461603e82cf01b200228c1c06d0006054a194c32901754606043832522ff1b5c8bec7570e3945ee25680d0a2f30f941da5177a2e202ea8bac7530de545ce5ba860d16e145c6379916f8ea61b8a194c6e706521c863638720a2db001c21d400985f21a6419291170e36002402e80610d7a3364674871321a60adc2f58ceaa2d70c5489d516983ee0ef2691d1691a45443e0ed910ea2d30b346ac51678eaa1bba8b2c05d006a036c0b6916380da444e05d91130d91457634d823d059144f618883bc9a6743341924437886e361434d913d076910de21b8d330d3e1a6c18e82e922b70c448ad4437886e077c8ae8d3305be35a403e82e11b0a0bcc0ff8ddf221a07ec67b805d03e2345c06f80bb0dbe1af438d82cb064a1a6c8b0c3bf0769450618a83bc886f10dc0e49150a24745043834d9f83ae454221bd123086e367c63c4437a2ba34cc16f8d6922720c546a88233018e0b846c282f300fa1a6c1da83bf086d367e14b8d9ea2bf1d54383515d83ee34cc8ac830b0d3644f41dc515b8592009c88851598d3e1a6c17582ef062245528abc2ef22ab08dc16451538eaa1cb2699cd331b3d454634d8699038534ce8848d32a29f1af4364806ca29b1a6c0f883cd077134ce699913aa29702ec37186c122371bcc0aa511183ee43fa699d111224e35a403e869b0182032c1788315061635446c28233059a0b3c6998cab009e027c0e483b5077e0f3468b8437052e31e221bc43702ca05cc0b68cd119ee36f607f8162886f037c88d805f041a1bec37f86bd0d821b7c38386cd017609dc03a806d0b5e10dc01b8dcd212e36f28a4c275228f1bd43a6870ca28b054c03691438dde45063aa86c8a27f1d5c375513d8796367a888d111226307dc8945125891e11e2888d12b2262377c67b805d03ee449434c83bf2276033c178830b062236146b4807d2222424468b513b83ee44e634d83bca26333dc02e81f70d364434898807f22560efc1de86990d36070c89280cf05e20c2c6c29111222e345c06c81d7195544de37b823304ea44d6363870ea26315b434c865d0ca644c2899c5850bdd44c66ea912fa1a614ca896c70f01761b1c373512b8d360ed2894c69b0d324462893c69b06220b12892d11b2247345c6cf91218d36447e1e683b4a237077c34d869903c2446a88ec23304e9446e67b9119820e071a88bc325222b02ec38d91138eaa1b7a888c69901be0c9438d86bd0dbe02ec88685751bbd443e026809ea21b1a6425384a3221737348698dd4a2131a6c06280c70779441e05f910581820ef2881c6770d5d440613390d0a1ff1a6c34c81c6876f19cc34143b5876e032c1da50fd8d360c6431080cd077143ee2a190f98bc61a02120c66d0a9e1a4a11fc23f0482199a87bc6450abd43d633a85db0d0143ce33986b0a1e303c411350ef8cd21acc348468f8cd21acc34750ed847600b2873c66909aa153c87350eb89a6157a1c4c133071143a610583c4a1cf050428143898cd20d5c1c48376a1cb19b426a8551026a140a871c207078943861c290df8cda0d5c09d8376869319a4347433586920cd40684593804e00a42c950dd848a436e18982c2a1b3196c32686a6a1af0c4416044cf861e0b0a262c4c50186133a86ac01b005210a284fc3f7213d434e25a83f708f94346337837f06e9433e19390cd8e0e432e3aa871aa193030c0668222a18f01a433e8448a18b018c074819100f1430e39990c18e9a1bd285fc35706e942f60f98574a1770324016423b847208ec333452b8cfa14ac03484b5089142e625b847ca16f19ec34750b5833e155a859c4bf01a142c632a86610a591a5e35a8696a15f19e434a50ad8ade15f2855c0e903de061411150a981d2018c0ce8078a14f064c2ab50a581fe051a115c0bd018a089a112c22b017e0892851c6690d2d428625884cca13f12d423a45318a62195c295509d8962133405f8574a13719bc13385aca13314b4295867d212d42261f89088a12f12bc84ac06907de1122849c4af099942460f9908f896215d2846c063095e1122845c06301da01e2844c48b095a11d2843c4df09c219943278375210b09c412e802ca107151c342508188c2157283fc6010d4d41f62308562a0f717048395079821a070283bc4d909b600b283ac6850c7e0d9a839c23d061e0a12838c32305a9) (ReplayFast.packedGroup 6 0x1a6c54783e103da1a440e381c315d2040410d837710de2b4c4fc854720e90e6e32f839b21a22a3a1cdc64b0cb61a7c4fc8367049a169c56d435583da367a155c39b073a0d541a782ab0dd644ec1658c5f225233848de8c9901c2468c8d781d7197e34140b3912919c203848d181d71a0a07848d78cbf00ba054c37786f50eaa1d34374870d236a447401f8d3d051634928dec2d1059e349414a8d6e8dd71a6434d913b225233848de8d0503da071c6cf8101193232fc06a81690dd546f68948ce101b605b4375512983ea44a2375d1b100b60b2c03686c90d961d543ab87070dd6447469e91b519320b441678d25050e35ba8dac6990d3646bc65f811d0392070c0e280bf0036027a8d7c6990d3646ba8d8c6990d3600c40198c99197e46be08081d9038946261bf89f8a27744ec8c3c31906160022887c0e3221d46161a7839aa2e7196c32985cb0c41456e25980d0a2b30bcc17a8d34a2630c741515127a30e0f922e7c4a70946173a890c0e12345359e0809110996332c40b38cd49abb350c18c913a9a9b01940fd81629a870c740044c898eaa1c4a4eec9dd1912323a698c6991ac2434c6af4cdf8d3211e464e847f0062022264bc7530e15309e66c8cb518a62c860b48152963f037406c8c3c93bb0b4c1678d1a91931bfc366c7530d991b0602f91cc8d7b05b410645cf9a8a434c6a1422180ba4772004c69b076a08848b58c971a8a10dc61391310d7a449c69a807d0d32434c6a184a90ca6196c2e791c519ae1b0434f869d0d360efc1e68cfb03c2002431c8d4d056218942d88b208d7b1a648698d430952335c34d9179076a07c48e583bf019e0c448df8d35230a470a110c699044245e48e580cf19be088464b8d908443017c3608c97226210dc61382f922d61a7c34e865b0ca646f435e82970c72171c1108ceb18d2374c31285b3119205b4685914d062235848d891ae84430a5c34c90d3238208844ee8d8322b11cb61a7836684431a6486991c1224e448417c82210c4a2c7c1588d66844346f402f8813119246c43078c531abe33646b391df02d2115467e8cb50e5a07c48a683cd191e030411046bd8d82325c613916b086e1a7c34e865b0ca618e42e386bd1a5234c489386250b660ba468d91b113b91af632d864b0d3e169c14f91bd22e61af489382e91aba18943038d67059a27726aed189059a0b4c6af8c8f1ace16dc07080451852028c2cb84931ab9449e34d869922b51af6117805f05f21a7c8e48dd3224e09dc4ee86250e0e0ba435e83110e36472c19380df1a1545ce031869921a6374c89386252312456407091b4a24f0b2c16691271ac145860788228a243037406c8d8318791b0634d86c107693456066847c8d831b0464b9131224234528adc311059200ac23e912b819a0ef2890c6992242033c66f51218d32434c34d865d0ca6447e1de8d5983fe14ca68ac69b22b63582360cc970d82364436091792396033c34c8cdf88fa00a488846c180fa325c8988c2722d610dc34f869d0d32196c32983cd0c72171c88f8d5919be34540f08dd301be1b0486984a91b91327634c90d308f2123c64e511f8d3235146a690d30c4a350c2d88c329953037c06e8c48992f309c8b58437223e325c89085eb1952037c89583cd1a2932a621b91210bd6475c64b911f094a01fc61382f922d61b040ef81e122c20b3c68a83cd0d3e1a7432d86530c72171c8b98323186616cc6cf8ca8a2e72dbc3059172a2c308cc34d82b70e261af438d9161064946f634d838b0769345634f869d0cb6194c31c85c719be3452360c05f05f21a6c05d86df0dc61af4360871b0e1646f489e5121a3ae325c88f805f086e129403f8c2705f2476489391db224233f40f080bb0dc61b0438591df18a60a5c6b38d1b0b6608bc13b51df80be078405d86e30d821c2c36f86bd0d9205b403680051ace16cc13b5121a242325a8eec0bb0dc61b04379815aa3b7449c06980df01ba036467e8c53191e018c0cd91b4a3b3475c64b911f00be10dc252807f184e0be434f82cb22b2476417482971ace314c31280dd222a077c0f08d9f19f9476634d915aa3af447c21b9131184e45ac34d91d722b633628ebc5eb1ab1475638a91d3a2fa0c9a6acc69f0d3a196c32986390b8e33d466fc6250b6630ca64bd13119be45e48e580cf03e2325c0f486990aea365a64bd13122f2472c188869b076a0efc0f88437094a309c6ac91851b3e325a8e8d0a90a5932261668c88a18b011c86251cf95ce182c570511fa2d6447c69d51cd806601b28dfc69903d215d46a4511fa2d61a6c8df911f19f546fe21b916b184e44c466b805d094a01fc17c869b01be078405d86df0d7a1c6c6a68625237d472e34d9186a39335142db8dbea38f1d5c36b5115a22a0c9a8e2c0d92387360c64551c18b6e16cc6e451bfa2c20caa8dec3b5077e182c19551bb81ce013c04f51b980fa017c119913d056e1c248dbc7570e2946d60228078a2df45bc38551b380be44f28d8c69b1ae630ca8d7cd4518d244f406e90ce93bb27743049188a35b1b7c3aa86d4a357039c24b91a980a2028a8d3c0cf098d469606c82d3064d468e022809e963f1a6c3048b1e8e5b00c4363807104ee1b2400a86bd0e5a10ea6c1c4ad1b05468625284a91b7d1b1e383870f0d7a1b1c364873522d9467e37180baa33b02ec36f86e30d7a)) (q (ReplayFast.packedGroup 6 0x339467f4d1183da01ac68891fb03ee34446db81df1b8b016c8b14db785fa0bcc6b74d1183f207dc89481df019a032c02d86530cba34446728d7f01760bf417f8dad1b2f18842e085329aff016c8a74c85990a46bc6564ce5855607b406680cb01b632146c18ce51a1534460e482ab03be016c06a8d11055a458a688c0d519be077c02d80870db21d4c3798158994b472c66f81ed03f207dc0ef805b1b4e34446b280db00fa0bf465280bb0dbe1b8c3aa87530df61bcc8f883c11b2e0a346bf4ca5a39607e46b2807d19be07b4688816d019a032c34c869b240a373c869847d1b8a00a41f884a9038a36dc6ef81c9006e113c6c1861d194a18cc8ef82cf1afd481606680cb094212946e28ddf23ff170431051fd990247cc2e78cdf03da33ec0b681f71a7a0d540ef805b00fa0bf48b151f3806200cc64591af1965463602d803708b601ba2e7c6990b9d45b61828d6899eb0a3467f4ce58bd647f2670c3c10655337e64082ab03da07e40fb912903be016c66b8cd319c233c48e580db23e6336403e82fd01761b7c37187550ea61b243988ce519d617ac66f8cf699cb033406580c500b61a64869847d19d200ac1f383f1050a33942d7844f0875337e06680cb00b618842e085af19d233d422a916c990307b40fc81f72252077c065805b19be334c6708cf101b60c048f991ff190202ec37187530e16032c34d911d04ea463466c51ffa25207dc66f8ce1060207b466980db00b61a741f18cdb07821e7c8de4cdf83da01ac8ff8cdf23f7036c6548cfe99bf07b40fc912903be033402d86990d3647ec1809201238605b46568d11235e040464281c500f60724901870f0e8a337a901c0cb0d36447413a918d19f9480602d91830e8a1c3c13a8011000a45128ffc1ed03f2077c065805b0d3647ec180920123fe34440b691830e8a1c3c88e8275231a35928c1c05b0da21bdc8c15201a3f60c040f681df0196016c06d80d5190a46bc8f38cad19fa05a407b911d228e054a8ffd1fb0602077c06680cb00b647fc3a686e50e1a09d413d800d0b5e02ec31084ab221947fe8fd91f723fd45be8b7827aa3ff07b406680cb0d5647f664c8d16a3f707dc0f681df00b646c468280db02da01b436487550dde05628fcc6990d360eac53a51f78dea077c8fac05b02da05628f8c1df00b61a6434d816d02a6083407a91f0a37b44a40f68cd303ee33841e081f919e247cc0ef80cb01761b7c3aa871b0656188c8de514fa29e1b7a640c07d00f633648f38c80a3e71a6425184a719d6434c67451f1839207128f7c69b061645a238cc7450e3147b606784cc8e531d4c39451eb846e0baa8f4c0ff1a991cde3918736a3cf1a6c16e82c4a35b46b405d51e58dc202ea1aac0db01aa33ec1aa8c8aa3c703dc8948cd6a38705a48e151e1919208328efc05b01aa021c03791dd8d9a1b628edc30b07710ad603e82b4a3a7184c32d865323a5476687f810103b9475e0f681dca3a712bc2e251cf87560f0a8e6c3070591472e34d91c099bf1b9c36e80bb0946129c66f8d0aa393016c06d81e1238b08340a991750dfd470e0b98cd2a1f719cc87d51c1847a0c3c164482f905e045408c893c905f22ac08d882ea37f1d1436251bda25203340fc861d19e21aac67b51b58a660624294515d803601140ee81c4993318cc30e4b6f8dce02ea579d12919c11c4e1a7836885571a6434d82ab16de44ec8948af31ade338402e87131a0a037c0f091bd019603340fc8da7236a356c164915d005634f423e82f51b4601fc25191150c46187464c8daca36b037c03e82f3236a36b430e86210c4616bc88a91b9094e34f42e08da0a36b12ac8da51bda2522bcc67087131a0a078402e8d6f0d321a6c0e381c3004e0084014810103ba46fc6ad91bd238236b48da849f094a11f46d151b585e601f406f91b4a383194c32e91c1097e12f429951c181ce03428decd6f1ab60bcc03e80df0d32033c23e8da3237a0c5c69e91b9046616bc15b86170e2a188c8e951bd9ade356c179807d01be46f46d651bfa25233840f080df00ba1a6434d839b0592027406782f1062611e46d68da300fe46f625291b5a22a32663128daa8e272bcc8948ce100ba35bc34c869b03da071c0e18d9f004e00a408081c9193232fc03d80d90072021c36b86d50eae1d543708713236a0b2406782f1062611f46d68da3094a02ec84881e91b4d46d664c807b1ade356c17982b7046608c469e8d2505123622579c6990cb6194c34e869f0d3646d44c28af307be0f8c1c681ed038e367c01382eb05de0b241448263019e0c4c2e385750c721a645648ae915a62b6c57091cf0ade174c83751b5877e1a6c8da8a7ca1971c4c8658324a3130d3c1cf4af38d362bca4c5c69b13160eac4cc4af3a36a2bca5b7c2ab227646245b791bf236b0eac5474b6fa37a0c746d583c30cb6192c149869f0b4e4704146865313322da419d832d16ea17448da8b6ea3830cdc1c6834513c227642ee89e2a37b46f48dfc337130946f65479189075636228dac5c70b9612f430e42ab8556462634d8a7c87371a6c1cd43e1846e0b1a1cdc2c7058a009c06590fe85570aac1d4839b073e0d3c1d583e123122a3a1f0c64b0d32197c34e869b151e27e41f0837703da1bae08081c687370e5c1d483ab073609243758a8f06ce4622375c2490c961a6432f86530d3a) (q (ReplayFast.packedGroup 6 0x1a6434d8355038e040407a80272252365c6df869b019e0b2461345cf86aa1a6434d84b30b9e019c18b9151038e034408091368b9f1a6489485cf1957079c0f1921d2122334a2e7c27d096644a41aa91511b2e1a6434d81c7004204046e6831301ea467402d85cf195634d466b8cb31a8a01f40b481550dea1d343728ccb017532ae259869906aa09f465591291b2e1a6c0e38021020200a48ce8cf10892330a678c4b30d320d542e7827d225245446cb869b038e00840808dcd062603d48ce805b0b5e464489e807d04661c3c8b687450dee332c0ad8cea999709f415586990d3a11948fc45cf84fa12cc894835522a2365c34c869b038e00840808dcd0626467402d8ccb1a6a47cc66b8cb31a9201f40b485cf22c5332e13e84b3195644a41aa91511b2e1a6434d81c7004204046e68313005246748c88cc30892374c119807d00b616bc8b6913d09461c3c6788ccb0e8a05a48c14dcd86aa4512661cce91b9a330a8c8ccb51b9a33622adc55b0c8d32ae25983550d321a6c8a881c7004204046558317228b034489bc0f101ce0772655c4b3225236dc13e8d970d321a6c1aa81c7020246749038313195643366a28dd399d633146e6c169240136de1aa86990aea48726cbc35501b603748c891c29957128403f919d0d321a6c1aa81c7020203d4894805b01761b7c37187550ea61b24379870b1956365c66b8b211965365e02d911c99571a6434d8355038e04048948cb519b232ac69a4d699b6e365c6aa4cab82d21b0213ec2ab06aa1a6434d8c9904fa10dc0e38029195617ac6afd1e31b4532ae13e9221060e356a13ec355195609f41848d5e84fb32ac1aa86990d3609f423e8029038d09f664c8d3119560aac1aa805b0d321a6c89481c71abe03d408083071aa235a42f58d4519d63314119816902ae1bd43a6870d1ba609f26b4d1291ac233640f38cfc9aa3016c67b8d691aa2079c89b921e99fb1a6434d8355038e040407a91290556016c03f84a50bd632d466c816902a61bd43a686e50176036c06a8cfd1b3e323a6dfc5752199357e34c869b244932ae1558355019e32ac8e58dbf1abe37326dfc0cf0192326434c869b06aa071c01382850cb6194c21985c49b5b01f41104cab896232aa6afcd5f0bd636b42578dbe9957033c1aa8dad243a326469880cf05560d5434c869b2252071c01380f502020b2461380db01aa451465585eb1a16367c64f4c27893e0aac02d8c2700fa02ec37187530de6487c2f58ceb1642331290fc05b19ee45c65908cd0984f127c067805b00d6487c03f80bb22e2309a916c1e719ee33ac915c5eb19b1433689490cc9957345c6cf8caaa44b45440e380210202489406852298066489e0b4806ca44b039407781dca447454c3644c9989663262910c3550d321a6c8cc8d5aa43f0d5434c869b1ac246668cc81c6a43b079c0f5912919e1442618c84b3221147e684883e319bf47e466f521b8d321a7421b8ddf21220f8c68b92198782337a8c5d18b1b09485e073809e9b9b12cc2578dcc9abf12bc6af511b87da446a90ac0f32421484e397873b8eae1cea908c30701a1483e02d80bb0dbe1d543648071000a3442906c34101a1482e02880a08e6302ec36f86e30eaa1d4c364873100de001c21c52098d324812903c43322e548168488d04a3ff1a6423e5109a21203428fec067061203428fdc4b70ae947de18b91fea2db016c8b651f181e603428f3c22f04e9467617b83011a6d32661868c989b5b1a6425680f3233a11f221bc4371b59478e256847ca39300c40454dd38b66374a8e2c6cd0e2d373e06e84a11b9d470e06e80d51925468606e84a70b6a373a8cec02501a145de26180d0a2df039c177516d8b5e34428a7c313059145166b286ab1ad1442e34c910aa25f02ec36f87550d9201c2896c05b02da055288dc5eb08d9443617e916ca19b10cc6eac6530cba14ca6e7c45500b646726e4d1a11b9a12846ea4db18dbe02ea6cbcdb705ee356a672c0cb0d3608b41198ce49b0745bc05d4d778d32128c2538da321a63682698cd3106060c1469e4d319aa20c046d64d11a25a09da684c2f5019a032c310861d0b5e188c13b90cd065533961648cfc99bf1a645434c8180b63202652c30124013276366871e991707248e2407580b601d2640c03500d9263e0b680db05ea48021aac1df019a032c34c869b03ee07e40f68c8119be263c1aa8d3d1a9233ec8f991fd1a6a0e6c16482cb004e00ac0e2847d0392351403f8c9d078234dc8fb91e70e9a322c36d8086993b05b48f98355041a472438091e30e9a32cc36d91af010e322a4c7c1ed03f207dc89480cd01961a6434e869f2396329467a8ce5094612ac253910d1a62188430e85c11b9234246d08dbf0c6611e464e8d8309160f8c1758d771b620f04167845b131d33d634c86530cba01f403f912f1ac133968e58cdf03da07e40fb912903be016c6728d5b19fa036c0b68d1101761b8c67a87530006446a688d1cb019a032c329865d060a365c6b44cf599be07b48e58cfd02da036c6bf4ce599be07b40fb912903be016c34c869b19ca34448e1816d1a0634146428cad05fa00c408080bb038a1b7c0e487550daa021c1678cf49a23339466f81f703be016c68880032362054c17e91769a23339466f81df00b61a6434d8d11038a03d48a24ce583da01ac06d8ca901aa) (ReplayFast.packedGroup 6 0xfc6c440bb8ca644a42ad80bb0dae1a6434d81ed038e006c32e8d5a817700fc6c4855b007e1c2c03f82ab0d3a0f7c66f84650176472c1458d6904ee35a46b68d0303ce017406f83c11a46445a13bc07f2252334c66d86e1078217b205dd129007e0aac34e855b07be337c232870b00fe1a6c66b919d08ce09dc06580bf03be10dc6b68d5f1a06455434d80df0782445c05d8a6d0dc60ac43a98cb50de6316a21bd12919a6336c06f91bc84ef0aac37a8a830c961a6432f865b0d3e1a6c8a881c7004e04040ee8377013a09cc24b85a4807f156c8948155007e31a46d18d7919d60a4414b919d00ba3514694822f04ea1c3c3a286dd04ee07b46cf9151193e07241cbc07b01b20b4c01d808684ef156c01f815518d20a446a282971a5208bc6d1919d225233ac02e82750e0e1d5438d8d7905561a7434d83e31a16037c1e08a6d064a0ac4165839b1ac100fe34c869b072e018c1488297007e07b4074819b038e006c03c403fa252335c1cb807f08ce2bcc69e8d051ade36ac69281e105ea037c117803f21fe032c06681f91b4e35dc68885af0b66188421b403f845e0bd403f82ab005203d40808cbf007e1aa4688827708c62c7a354c5af0b6a42346d044678d3a0f8c8948cd7072e01fc155919d19be119423384610dc2079c4c580cb017e1b7c67f8cfb19f23394901870f0e8a1b9c36280bb01b2321407b86a88dbf079c8ce912919ae1bbc8d787bf01be0f0405d91170dbe0b2c3aa839b23461bec0e489888ddf352466586ef0782277488b46ef9926347c6aa82d100761bba4c5d12919ae467437086990d36071c07a8101131633ec67c8cad045e00fc13a8b1f802e46fc387498b8d321a6c0e3810122a207240f3919d2252335c3df80df078202ec88b86df05961d541cd86fb131308340b38cb1059a32d23dfccd71a6e32e468f822f2292316a370d12919a6336c66a81e301be0f0488b82cb059a0e6c66c439780fe0aac89481550d3a317c62b8c450dae0bdc02e81e707c632a4624839707820e6c1658d1b222d1b5e03f81ed22a207540e48d9f2252055434c8c57188a2c7c61e8c4105ee01740f380390f7e021c36b87570dc202ec251909118e11efe0aa82cb059e0e6c62945eda39601843df8ce91a6a33c21cbc07f2252055462b8ca9188a312402e81e707820e5c62080f702ce17b40fc8c710946452a2f6c1552252311402e8c8b22a10e5e0aa8c5318ae1a6434f869b235e040461e82eb21fe0b3c4c5899503f226242f6839718e1316e07b816702a5156e0aa855b051a0a3c62d4d3183f2309a354c03f002d156e2ad86990d3607b40e380271a62006c15591290ca61974354870b1ab742448e846a985321aa2698c69b23991c2e0aa8c5a8d5305546348c530bd6326463c455b82aa1aa434d870b01d6156c1cd830705920cec01390ff14e3033426646f594e2337a2adc70b0532326414a8d3101d6356c0b28d912252335c1558cf103ce34ec0ac86f50e9a1c3488e855a9abf194c54191290cba040487f81f91986065c2964d5b99862a0e02386990d364572538c46114e22a0a66bc05d00be335a385c2ab02aa1a6c6348c9918f217ac62983070592009c87f81f90e1535460f780d09a93037c06b8c929a6b12f48fb4d1b88ca486268bc04b211533f6189862094e30eac5384cd180be09da665c69f0d36455c1624cc581d2330e031807894fb19dc35646e58dca02ea538c6990d3629f453a846114e132ce0798cab895e0342613c0f3164312c4068470b8d5631c2377d1ad01151aa63778c5e8ab7479c68d43978d520e5c2ad46ef853236222e7c4bd01a10d5619880d084fb0ccc068415582aa461c34d8355077a05561aa86990d36173c0e380291abe173c57986990d360d540e38101197e05a413e8d9723620aac03f81551a7a472c6ad8d690bd610dc3778dc503d207849028da68ddf127c25091f71b4105562e78af302aa07a40f092091b4d055613e85cf15e61a6434d8355038e040465f81691b2e1b0436487550dde03d402d81548b9f173c34c90d306aa194c34d865d2252071c014847d096e14ca2e7c2ab0b9e1c2c8e59129245a173c38591cb0d321a6c1aa81c7020209f46cb912905564434613805b1642442c6758cc51ac200cc0b4807d1afe183c05d4b218b9e1c2c8e586990d360d540e3810104fa365c89482ab1986443402d806b0d3a01fc6788b210176372425184a508ca33446ef8169212214441f18d17034a0f0443e4b218556472c678805b0dbe1d543648b210bd648a465a4b218dbe1d54364805b24523342385c699225232ac13e85cf1a621a6434d8355038e04046cb9129219a173c698827d0556332c385918b09461294232921a8e170e6c03f86990d360d540e3810101ea365c894805b01761b7c37187550ea61b24379921f16421c2c8f98cd7244e32ca385c07f00b602ec37187530e161b7c3aa871b05960aac193860704f52c8602d8cdb164232e2665c6990d360d540e3810101ea44a467e8d50984f173c13e82ab184e472c8948d97245a44346654cf787820832665c6990d360d540e3810101ea44a42198dc90556016c665807f01761b8c3a986f319e233dc2f5917099ef016c5908cb499e348ac67b4ccb80b635846758cc500fa05a48a54cc39af235542f58d84984f309c90e84b11b6d309e13e85cf1a62)))) (q (q (ReplayFast.packedGroup 6 0x1692409c40309ed204626b8500900f153c910476d8d3201fc03e88110eda480c409476d8eda205c33486b3100e1a9a91ac3f7089148ce34c86a6a4631acc353522f80f601f416bc24d05ad10c6321859c884f109c00f8430a45b039c051522b80a2124c914c3f10851489e33185aaa44b15bc2bd522189ae140a90fc4d70a0d0e761d5839ca37f02748df521d883e141a90dc5430d09486635b83450c71483629c8684a41319cc8d747d384ce0df23b6c6730fa61db434247e98cc2169c2d2805707e610a23b6c76d0a6a14f43f4920789aa140a902c41f0b551db63b687fca40718242f9476d8eda1fa48fcc53923bd1df62c585a48edb043c03d876d03a21df2841c4030a011db6339813521061db28f9c34d06d147be2c6802ca3cf01fc2b0c56f0ac1478603f9168a3bf19cc34251d58d6e0d141f251d186220ee28e6c6b70d4d4726278863d0d094716105857ea38704fc2834cbf8b1a32fa8dfc1dd040215fa8dec4d70ad546e6197920ca363192435351af8a6a1a128d6c14106f5468e09a8502a343046c0e8519d8cda1a9a8cac2370585464603f807b0909462e03f807d22e1460e19b83dea30301ec8bec207039d201e03f807d0bee201c40891718b0a17d28b6c1410a0545a62698562a2cb0c441d19168a2bb017c39a9193226a467c0068cd0a2ab01fc252874aa2a3471c397514987da11548a2c43b227b488c038513783e603c4590512d80ba315c861815aa247459c36a511d8396021a88dc03701ba116c038510f806e113c21d910da44601ba885cef90b6e3baa884c0450141433e259861a8ae715cc866c4dd0ad5432e0fa8107037d42fe300849ca0f3159483c50b78186030430e50b383ea42be0c0816299a7199c11d8cd2a1170f040f186a8a0f7079c0a94d05859a08c46825073a0e6076c112507387aa443c0ed804d05c60b846c2866d07b5377e185834a9ba70fec1fc86669b9f448c6684dcd99be10a21edc3db0d4d372625784489b7f1354280449985c612626ded1dd011136de02980ff06e606040a24db183fa058a6a8c0651aa136ae0bf8cc29b4f11fc0444da38c6e18d43534da181aa00c40364d9f876203426cbc30b03fe309a6c8c5f90d4d35b60ff8d6c9b0b051c0a7810306e9360e1f484389aff015c21446df83f6019436f4d79841e02248e386fc9aef337c2164d6f85ea16cc31286109adb0c648594d698dda1b626afd14704f5356e0a990c10d85355625784c69a930d3c1cc4d458d9217b2172c2e50d4d34f61f784289a6f00ac2154d3588ba01d2699c2f50b6618948678cd09a5313b408f4d2587160eea691c23b04e5347e33786690725346e396811c9a23012466144998932028a685c0ff02c5342618c85ce9a0b0bcc8ea82b699ff0c641dc4cfb872a0efc1d94cf98d9a01b267ac3ef085533c61f7842c99d701b4674c6c922ce1d4a672d1c500d933868ba81528dbb01f416682310db9337e1fa83f30ccd336e18c83ba8e0b1acc851424f849e1c1438b4cd581e2131a669c273197f162c0164cb989a6102c2774cb58e1a43040ad4cb384f632c68c7843a84ef017c13b46dd85e61b72656c07b2301324e02f8d109917017c6844c8580be360a63cc047198531d603f8dce98e30bd48d046c780c21b1a636c1e122c914ae295852c98d315b467a4c6585ee338262fc07f2235316e0f8910898af128c8ca4c5380f6477a4c7c669216d1d5e0f08c5a8eab01a4659475383c244b23a8c1e1131d1d3e03d91c88e9b0bec8dc407180b601c2036c05b00d901ce02d807280df016c037427580be09d2045c07b0115023e03d808e856f01f415b443d80c210f221dc0610875021e03d808688d701fc235443980c210e2220c061088110fe030843e84f3017c13c427b80be09ea0adc05d02b5055e02e815682b301740ac415380ba054a234c07f08d1022603d8088811b01ec046446d80fe11b215cc07d05711d1e3a987468e831d4c3a047058ea61c12376c7530dd91d2e3aa8db08d771d5435d47398eaa1ce2391c7230ea11d26391874a8e571c8c39547458e8a1d3a3a1c7450e911c9e3a687428e031d3438046bf8eae1afa381c7570e4d1b163ab8702802f1b1400b46c38d86005a35fc6bf002d1aee35d80168d53036c02d86a8848319ec1204c4f8cd242ba34bc6690d2d31260769092988b03c485045a78cd6169a1bcc66f06f10dee337837a9883019c83d428580ce0a12281c66d0a0515ae34c856a889301a4224416380ca058a2d2c66b0b4916b633585ac8b5319ac2d445ab8cd616aa284c66d0a11141633685048a0319b428045078cda141a1bbc66f06ed0df6337837c86eb19bc1ba46918cd21a4234ac6690d291a4e3348692874f1a6c1d340bb88be02ea61ec6790d1d2bce33790be9507012c8544a6d80ce41ca4eec15518f1262e0aa8c709313055463647bf82aa31a238ac15518c91c3e0aa8c568e0f055462946f582aa313a379c15518911bbe0aa8c448dcf055462046e382aa317a370c15518e91b7e18c915a8dbb432c15b46d782f2083a360c06503de061c0b146a9a3c201b20bec1ef00ca05f46de45ed81ba1b022adc06503de06140b144678c020ba2232c2f701be0f041924463a2fa1c5203cc04500c6038403c443783e6088a155c0f1099902ee8f7803f807e02ec6c84277a23a0ac469940bb8176) (ReplayFast.packedGroup 6 0x6ac2bc47c58e66464c860919f0016054a3dec20b0f7906ae93580c9018a01a403285350a8614dc3f585310aea4884935806500c615e429a85430a6e15142be87eb0ee2080409a81ab07161f129bac60500d2019c2d885c90ed6082c90c87bca6e72034990936e9cef3a2c2268e76a6df19b49b253158ee21a1487a86870ce21dac2f09314a6cf16242d348058bb61784402532d8cc21954297531d80420064955814a8f8b1e0410387c4a0d7455436450678cfa4cb2829c0c9017a113c229905b20d6131c23f848b2686419a2e6c5cd101a49ac06480bd00ca14d49a381990aae19b498e844f26ce1334990936920a63eb298ed26b0aae19b4034880d019202f40328f77099a4c849b48faf20a705b41db87708b9b019c03485c924d6019422e845b08aa4dbc83093470332414c7b7851302da4c4c2e6506180d2418433e931ca6df203406480bd00d24dbc6e084cd26424d929b8d1cd04514dbe406926b019202f403493471b5e3eac266936da6424da29b5c6b725ed4da68e69344a6cf3dec9a38f709dfb016477e81e122c54d0e1f684a1019203142d785750ab24d0c22053658c5e1a9a2e6c7710bc21da22e4c5cd0caa17229a2c0c5017a4d129b1c025003219b4335842d19814d860189162a6bf114c816535da4d601a42ab84ff26b74d6c22d844f20594d6e8118455204d4d660078440a6af203406480bd099a01a40338d8d00c64d566d182a29fe33fc416790049ad3072c6b4535380d201947a381691e1d4d4601980f719d5487626a921ca69f19f4989534d8ce61ab29a5c5670ae94d2601280190bf217dc2155347833213fc2ab5345833e08a29a1d21308d14d061f68468a67f134c277480d8192031403186990aea262a3c3c7870f320934406533d849a167a6b4c0891ad2047a8a2c015000a451299dc5f70b494c96032806326494ce6364915308714cde2ff86a6a66b19ec9735333823213da994c06900ca4ca4298510f87d2443a998c67b26594cbe03480631d1216dc73d5319993a0c9a935d26b0cf64c6498ec0c9018a01a4032931d0ae94cb6034806509aa14ba935c065263249aa995c6770c161ab2994c0c9018a01a403285750cf64c7626e852e9c2739940b78e12a6334c7498c53259e024c94700806500c64c9e0b38e12a64b019478080631c493c06992816d02e63c02992cf0b02d23d1265accb519a14c7606480c50aea144c334931d0d1a1a64991c6a72643032405e84cd263f17e426353198cf64c6498ec0c9017a1a4498dc6b309994c66031898b262f19a406480bd0d1a13346c884c69dfb01a4033806502da05cc77e8f030b6a3c1a98ad3130ed1489e9138374a62701a403393118b12172a987c439000e01ba986c2f519251b1e3638cd0848f19843328246a6170fa42258438a61308bc983c30319a14c1685d8448a60712f422453018186030431045658aca071a39ec46b0c221d1439e52ff89be0ffc33352fd83ce056a97dc4710ae51bae37581dca5f312e41ff847690a7214c97c882b023224e297cc1150236229a429c85311da045c51d52f78d361a9a97ac5dd076d13ce20784f30c821672979c40f25e316142cc52ef89ba15ac91a8532a5db10342f08598a5d707c493052e9a5b619042f746818ce61a02275c64109d61672973c38d25894b962c485a4a5c71754970c5830b3148a62d385a500ae48a296fc60922654b761ad812f06f54b6e2b7855ca5b3180404e82eaa5af014405252d59c7e3f2c2278fcca5a73efc7e785eb1fad4b4612f82e6a59f097c1be4dcf9b9e01c2966cff71dc20b3c8044ec985a63b22965c6b5259319ec34852c78cf21a42962c6b50d214b0e20884eea58317dc35352bf82320da295ec11b06d14aee2c2859aa57314e48e452b789a614ec08c84f0a56b0e3c85152b3806245262509148a563162433352af856217c2840c4d30ade4202956c29507c94aae33786a6a55315bc2af52a7806201bc8ee874ea54b177434046938cf6154c35a8692a28746348a18152a547183488152a185620e62121c243048a199a236c4a107da1104909846c899703cc265529f80be08bc35d529d894a0fb42db8440a53716dc21f529980fe128c3a55297860207ac8cf529581b2037c6f4529387024a4609b837c81cb039416e80a2a51f07dc1d181bea51b03bc92e528b860e0b6c944c23705814a1e77080391e594a162f085dd17594a0e33a8682974f175c2ed85d3174d4a063058bb4a4ff14f4342527d80ca49aa8b6c4d522d949ee29984d109dd49e62c2859ca4ef015c6bb527589a613c2939c323078549c62c1858715b549be8868438a4db3a8c0b88e8ca4d701a42985269a27a10fa933c053029549962e082849eb30a347ac5263a3ba021a6d3c0d5006243c426381c91b4d34a60208d28a4c30c44068525f8216071a92ec1f101a1496e02e914aa4b30b3c11982b4a4af08c416882b488c70bcc1928463056949561798231059a0ada929c4a90b6210ea928d17f064d48d625a9234a49f07dc1d191d0a1af0e8c86b524d810a1222925c5f124930ea415383a6a48f0b8c922c0e50145490e15886092001490604e81dca47f160c2cd523d871a1a5a91dc13306ed48e612f8374a46f04ec1c083768ffb1ad4353414f820206fa0a4c14f003605223f9c6090d5d1db63fe807f0eda15843f948178cc2)) (q (ReplayFast.packedGroup 6 0xbd406f83269c07072c7014e1588fe471c031806900ca385c71580f700ce391408780c700b2008c0e492411c0a37d424b848f1cde39e402083eb1c0e0b0c7294e0780fa08cc35f4e058072380e06b80888dd301a403186e91cf6318c6eac7150ff74d143f3c3d926451ba6374853d0a6e14d499488008dd3018c03480651c2e05ac29a810f018a00843f386e91bea07040eb81a5240e1d8a374c03900c601a40328e1701ee031401081c1038e072408f86e90dda459c36c907b02a639ac05483a3010e375472947e78a6a01a403292210a6215b493587bd8fce150c3f547678b9a1a9a3afc03901ae35a2373c5a50413198428341ab819202f4034806303564e1c373875f099a4c8470387670412381403180690e2a4da47158e7d0332019c7228e030ff618bc73f85b30f791fee03180690e2a1a9a3dec06900ce172431c87fb0ed61adc3de4e0380d2018c38a86370d4d08263b39321019202f4266806900ce019403184a70ede08247018e431c2a39d40cc936903d216d47148e611cae18cc2e48e7726ea1fea730c5b505ea037c8ae8441001e005498642098ede129c3b380c9017a4c84266806700ca018c1f4844d1c16386c0cc936903d238c4725936500d2019c03185c91cee016418185b70ff61dac3ad8441232608248cf4e39a6f2155a703c75f0dce01a40318e611cc5375616782d11cb20a4c71c480d80d2019c33e85ca8edf15b403480651ba91d9e0318021003219bc3368c3f0332052a3b2ce15089a386a3afd3210ede116c3b28155270e032405e8069099a1d7c7038dc726d23eba3afd3210ede116c3b286e7270e01a49ad80691e76032405e84cd02aa01a403281991eee05b43af868d0a9e4c723afc1990ece20342ab91cd0ebe081c3ae81410725381e3738e069dfb1b24036477185a6022a3b7c0690dce1d9481193871e6201947b78daf02aa032405e84cd26421dbc0b693691f551dbe0349055033236bc3b787710d1a1a9a3b7c5db0bc617843b5876f0ed23a062fb92e48ecb1d940b28455089e0554373938700ca381c79a8e8102da3dc2740c80d019202f4266932126d23eb2703c06926b51d96373806926b64e1c373844f08aa1d940cc8f348ecb06ac373844f08aa1d940f484a71bfa1d64034806700b23f749c1900f0c6617249ab905c9bfb032462bc0bd09991d960328f708dcf4ddc9c793871d0206ac3b2938f270e315c22a86e687af0f5c35346e798ae018c373847f094e419c06480bd00ce019478e8f072692122c24b84cd03d23cf4753807f07da00c406a8dfd08824a747a086331e4e0bd477e93691e2537f606a807f00ce3c74063805900461cbc8c991c7233e1d3c17d82cb05863c8a62bc0630dce11fc25390670192031405e806700b200846fe93490916125c2668e0707da382c2da8c570e5e1cec234855903824da40ee4e81835615b40128021003213fc7408199085a052c1b98f1b8b4e3c0e03480650cc219542994765a69201a40318715271e419c9c381ab0ada032405e8065099a131c2458f3f1e063ce40f484a31e3613e42b5855100d2019478180631c0a1c549b48f0f02da1d942b787669e37018c0348715019202f42638f3f092e3a7c03d934920ce1a9c03480651e06019c78d80631c0a032405e84cd00b21a3431b85571e4a05949c14f3f83324d1c3468f3ea71f419c06480bd00ce018c385938da6aa13329c5c66527131964299538783564e162b6927ca707037417a93818e96496c364800300d9453622884571cdd418e06480c7004a47fc8a6803ea0a3418c828845d20a9418e22c9062a0b7113c22a845320b54df61198c92a6e709341b6536da0ce36ca9b1c5b3261146ce17d91b2a693032405e8495269213229aec1e724014d5e2db876aa69f39f42258e74a6873a1473d5067804a0064336866b08593cfe27f931d1d0313fc2e6480d80420064337866d029502ee05d87be8b9b009400c842d0bfa10a20d5c1ab24d6200474085350b9a43d43fd45cd9d0220340d58f3f0b9a49ac06480bd00d2019c03185c920ce39840cc855726e61332730ce67089a3982833c80100c64d1c9b18e668b9b01a401280190b9a4d6c27f934f08593a0674081ab24d6200483387fb0bb64df2740c80d035649ac40080630fce14f49ab8e811d0b39cc2268e869d0306ac93588010fce14f403193571d0a20340128019085211fc031848b1d02019c0318e491d0e4d0c2da87faa6af06ac93588010fce14f4406906188aa1a1a406c1ab24d6200479f806900c6418440687e70a7a4d5c73d905120c7116c8315357a4d6155c0cc9356901b41840d5926b10023cfc0349381270620342ed935b0b9a1fea406d3831e7e4e0433681ab0aa24d7406480bd099a1d9c406806900ca3ddc0b6936d1f5d4e0e0d5926b100201a403193631cf94e066df9061835649ac4008f3f27021f9c29e9061268e4d5a830d26b100201a483190610bb61fea9c0c1ab24d620049bb841f0ff217849be537f8c7e0da29bec1ab24d60edc4005377819202f42634f3f9e7e06ac9bb537989aa141a9bbc0691e7649ac40093638bb64dda79fc0630dce06ac06480bd00ce4de4227845526c63cd478e8f3f099a131c990847f09163cf49a187fb0b6e4d947a0537b99d232029bcd26b00c6019c6fe81ab1002382c2da93778bc21fec9a787f88357) (q (ReplayFast.packedGroup 6 0x18c3f347bd83c238ea1e7c01901162c7c21a9321018e031403187bd0d4e0f3c1dd4b1f818e031489c803e8f0f1e1c03f806326ee123c3f3ce71089a3a0a3c3c07b00c637cc2268dfa8eb71bc40a94635886a022c00c81ab00c637f43198e7700ce01a42e486350722018c07b806700b20cec14983850b5a1e1c7258e751c7a16dc1f48041045e1d6c58f93088f0f018c22688050f0e38da3decc73089a31822f6c0631c52113471844358eba022c0cf8019089e11543de843519ce3eb221ac7bd003211543ae808b033e019c7c487bd003206ac019875d011603dc2f68455033e059475f843505263e0a2f6c7bd0eba022c0cf8019035617b406a80dd1d6d17b60cf8165019202f43f385ed19d7188c26647e788aa3e522f6c4550bda0bd43688721064e3afc16580f70bda1b248b3907b08aa008c1678fa921ae3e3a3dec1ab02ca1ef221ac22f00f6035464086c922ce457c94f8153086a02d466847bd81ee33aa3aed38500321ef43ae926b08a6113c9b6845502aa032405e8067264213343538fe520a618bc40a85b720d91ef600c875d08a641823aec1ab0eba043c03480650a62481c2b6926b0f7a14dc29e88008ebb1f9c03181ab021e01946ea81a51c5e0064743844d1ce6339c6fc81cb0eb938ee06f925a9bab018c6358989019202f42668dd50d6e4c8a6eac0c9017a06ac00c87e7098e11fc266806700c6392407b808b018a089c0e48dd51bf200e472986f10dee471c89a808901b2396c3198e89265e0a4c9848e3a9ca7018c06380c520f60eec7364dd580c6339c74247e780c631ac4c4808b0356031405e816502ce38bc3f38228811706ac087808b264a0594031870b00ca394c66e8dd49ca7018c04581ab02d21c2c0b2810f264a31646eac0c9018a02f499093710999022e031808b00ce316438580c9017a4e326d7c1e11c06369e67086d899cf032405e87148117006406480bd00d2115404580d526b63b8438ac497098d022e0d5803300da006422a81ab0066032406380bd00d2019c032805900461b2c8e3935b1faa3db407b84c708fe122c24b90351dc20fb40458e0705960b0c7fb46e9a07a40cc2f58ff4845703dc0a9401980d21ba438a935b0dd206ac03280690e2a3da40b48d8d003200cc06480c5017a00849a484c7099a11fc24b8edb01aa01b436591c70112072411586b725ee06fa38ac6e900d236bc38a8ce7202211748094ce78e2a00640d586e91b4e01a406480bd19ce131a6d3cdd501ee05a406480c5017a01a40338e6b1ca611747f085ed0d921b2c8b391c720f6411c1e68da69ca705a406480c5017a01a40338fdf1ca617b41e686cb238e369a737c48b211248842144e6b9dde11747764dd580d201947ba845d1eed1c5638a9067003201a40318dd49cc70b4c0434ce583d2054a38ac0190dd201a4031871519ca1fec8284e5986460f22729c0dd00d2019c0328f751fbe411417a935c9b5f33946d74df58526169a6d7c06900c61c5467cc0c9017a368c2664ce7892e4142672c06920ce37d2202c45b1b5d006637481ab00d2339c7cd8e531f2600649bb80691cb23eba00cc06900ca3d1c07b80671f0e043c9a9803300b2009400c8ebb00f603546728cf90db2022423f82931f02320411786cb0d7e44fc202811f1f56139c2144cf980d23aec06a810f26a633e2672c0691d7603540328f4700ce3e1c0879353006607246728fa51cc3079c6524ce5804203140df839500d24a3c7c58ce505a20a4c7c04ce580ce01a47c3823305f6035467282b49ca706ac034806519ce3d1c07b80671f0e043c3749353018a00842f682f50d9232248b3907b1f4a394c0e48e611d764a3c0df8f8b072a4962730c1ab0dd2339c0348e53039201947a380f7021e4d4c0338f870bda1b248b3907b0da21c8417a80dd017a006404f82cb078a0c9272cc45b092e3eaa729c06900ca3d1c07b810f26a6019c7c385ed0d9644fc8e380dd0066047c2738e531f56116c7d74e5380d2009400c842908fe125c0448eba9a8b03dc6a24e1789ce047a70ac0f702e633ae06d803319d533a607b8ce89a8b33a42f64ce799ce07843748d4503551d760ee875c9a8b0194034817301b600cc06480bd098e11fc7bb845b1ede01b424b86cb1d62471c7014ce78dd206ac0b980db0066032405e84c72642133423f8e151a8a339c70b4cf9806633e270bc47f02e6036c019806900c61c5402c86a71b4618bc70b845b00da1b2436591c71c063b547788ee705ea122c8aa8eea9c2f05cc0198eef2026380c8ee85ec99cf043c03480650cd6419c6738daf1936077407b81cb1ad2103c3bc4d45819202f42669321098e01a424b848f1a8a37d66d7845b1b8d35160b980db006601a4031871500b21a9c6d1862f1bea0c0c6a2845b209e41ac0364d45860605cc06d806900b2417c80991551a89385606480bd098e1ba403481ab00ce385476284971fb6116c7f04e1580ca01a40338f5501ee032405e84c708fe00cc70186d922ea1d4a6fad05708b64192374c06300d2019470b81ab1cc61ba471581e101ee059c0a986f70e421bc403180691c56032405e84c7099a188c70a8e53007201046fa84971cdd394e23f91c700c601a40328e1701ee019c72280591c0637d424b8e6f091e396473c8e5307d6381a72cc0bd0032027c165806700d2018c72282dd1cb2) (ReplayFast.packedGroup 6 0x11c423982a708be1adc2618e6300ca14ac3bc8e3d0f753b1620792789d7f23c45098a5b1446081c2078fac9d77098c2d34eb78c8217d275ac26305dd3ac63388a67144643e45344e89840a21fa743d18916491dfe08d84f68ef31de48b8877e8f9700643e54e538bbe4bca3e0c20703991eee3dd91710f812bb68c48aec9c83394c238848f0d3246c473c84cd21961a64353864d23824bbc72086330b8d390617782371c8114ae29a852a9c833a14164482184162082507ca05141e285c2f08e409d0b0c4c31c4e7b803a006c16480cb037d39e606080bf0592009c0df4e778202053273ac20716f139ce0f682269ca7123c2b4847108e61a640de82bf0d4e394c7318e71805a03cc13082ee9cdb0ce41774e538c92394a486d189121939ae527917114a5398e15e81bb01a13976188928f03ee00840684a3b947645c451f4e5b89e2395e32283689ca7019403485329c930c4c30e4a018bea190c2c2839f1401391e29b8539144d390e535920314d139063408a169c7b081c2bf473d894a1cf2656c0d9195938ee2e99282886b037c21a4e37881a4b8a716c05f252d1b5e06d86d69c4f07a48964e2181da31e23b8c03b0ee1387e82d90509c1f18249744e0d89524a6a703c5d325093816185928c9c0700e488e4c6982a231a2632c0df18c9317e2508c5e98b703c462d4c538062314a30cc1f90c3137ee01c8e029bf307ec8a04df38ba248fa6f6c31724c9336e0ff8cda9bd3154c95a4de7820e42ca3e9c37f0fa5126607384988eaf01743ab474f81aa1d3a0e1c6990d36071401481c3019a11f40fb803e9bab1a6c06380c5004a1a64064847d077a00fa6d7c357074d15960fc85649b4f153c9984693871e1a4a6b4c1f920f135361f88506901716dc3634809895a11da3f1c07d23111f8625f831301a11e362c385f48f0b1e143c647dd8cb20e9a3c2d19100fe01f43c285f70bfa1e5e3f092030fc51e163c287dd0bf2202c404807f00fa480a3c2d22f0f0a18043cb4785a3161e123cbd18b0fc11e368c8878c8f2b1774343478d8f1a17f43cb918b0f29351633c92e68e631cc4000800f24dd33e607f801b0052481c2164ce782da32925d3c0dd0d8d2e8e1f4843c963f0b342324a218626186a363d1450d8d273e81a903f0bd63fda493c41124f123662ef85d90bc630aa40ac60b0c122eaa402ca211716046c49347fb8ba2177c2ee8bae8fcf2ea45d38ba28ebb00c43ae4565821a15923c3d14702b11dee0c680788edf0384884476b91ae237420888d88ed3273c20889ba8ecf199c66f87658b2200b2267c23d099d1d7606a926300d91d660868569038d186625b934a8c2f041c6a645cd81fe42ba0d5c67d0b89055611a82848117185c067861880b316dc983401980ca006402c808b02aa114c22a8f7a82ab01940318e1908a2386a045c06500c60164377808b003206ac0aa8c430ff638320aac44f02aa115403280630dde1fec7a541ab80b200640d5810f04021734227845502aa1d640ee806500c61bbc06480bd00d2019c99084cd0d4e18bc75a8f571efa17240e585b70ef51d66227845500ca339c7b845cd8356016403280630b9a379c0e582010032043c06480bd03ba4c84266806300ca019c7078c430dde01a4353862f1c3617242da877a8b9b016400c806300ca339c3b244358396398a0aac06520ce338a02cc5cd02aa01643ae808b086a1fec2f6c66d0cd2155a21ac059035617340b487590032115422784350eba03dc08780c9017a019c26693790aae49ac7d68fdd03d2129c06d8d4524b6403c181863320b9173621a80590eba06ac04585cd02ce17b23b1c1d701411d6e0eb81c08bdb043c71c8767262d173621a80590eba06ac2f6855724d617342b68f028bdb043c9bc45cd80c6153c406876326421dac2d28769081e175473a4435a0ce01643ae808b003206ac06480bd00ce018c21a85ed02d21d9c3ad85cd0a9e1dbc3c38e1f0b6a2054402841f098d1e1e83387fa8edf01a403385c90f0e4d243b74787819202f431784cc8edf1d9c83386a68b9b1d9c83385cd0d4e1a342ab476780c6418c379475b80c61fec71845ed8eba17b42a7808b0eba17b4345840300b214d403480650ec649ac2b6927a8bdb01643ae8535262910d602c875d0a6a06ac0b3931520ce1d74045868d24d61dbc2a78766879f0f649a24059803206ac045875d086a0f3c2f6875b163e419c201819f02ca4ddc23f8cf9007214d407b806700c6016470f8e4701ae380c25083ed1ad21b5439c933f08d1016601c808101ee018c3c38e231c5a4a5417a84a107da1f9c0f38e2700b21cbc22085b51c61016603180590042471c70380891c42072494747e780b201ec07b914a8f0f00e407b8dae8eb72c7c0cf816501ee019c0318ce71bee37a46f6807f09421e1c3ad8df08f0f419c67c45ed8bda0f3a3adc2f50f7917b62459376879f10d43ae808b033e05940d580f70032032405e8063079e17b40f084c708fe123c3ad8df30396369c702475b819202f4263848f08fe078407b8063008211343ad91c71c0637ea31ac64f0c9214ca1e7c0190eba10d43c386350116067c0b281ab01ee019c0318059079e1f9c2508dd51c8638a472b82f503c2037c8a54dd580c61134718844d00c6397407b806700c6375472082f70f79375606f81e101ee016417a914a8fcf))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c16d82bf057a0a9c22f8b051e662f6c6058b971eaa2f8433986852027150c5c54f55854e45c25cbc673172e434c22f878d1e6a45c43428c170a6a19f429486610355302e34d8f6908be302c8b88bf098171a6c22f91711ed2117c79a8c1c97b70afc58282a708be302c7aa917117b53d5633982a708be45c49068bfe98171a6c7b4845f22e2302a799c39f08be3d547999013208b19cc44a8684a027134c34d8f6908be4b6c6114f558d363da45ee8ebf982619cc9068c009d0b0cec1774bf594d6404c52b4bad842603425cbc4b908fa00945a4c4c3036203423eac2bf160a1f52586c67324fd2c16583841b160a2c2e064847c960f12b42d283ff08f92c1620d8423148f06d401647d5854e117c51d87d5148e45c479a8a4e948f117c15387d5125b3cd452947d5949245c452342db873e0b6c49687d4928b19f429449438cf614a2496c2a708be24b44a29171128646245824943925a251422f82a722e22bc45ed8943144a2c2a4a2c2a7128a46245834945928a2bc622f9168928b2c344a28bdd144b046c38947d5873e0b6c3ea892d8fae0b24067847d123f0ffc75f481b860e3a123ebc245046e169a3eac2a708be28ec5008f548f2b0b24015847c85b70af448f839f05b61e54153845f0faa1f5c40d92030ce62e3c2f186829037480c5fd47d79812434c153845f17f21e348228bf48fab289448f839f05b61e5415f82a708be206c3eb92030ce624b42c48af10d0a434c29a853d0a822e5449588930faa2d22496c6730d0a14f45d585d7076d225629c853d17391f5e869845f208e2eb42c48af123be14d429e8541125a2e5c3eb88951693046c2698b48975b19cc342853d0f1a2eb2823cfdd1841206e15f82a708be206c9018ae8a08b16240d5503d8cc219542944c1587521aba40dd0d308be30e460a896109a6046c3c68c3709e214d440d858915e22ed429f88d1169314c40ae867d169200b2512c91f054e117c5128a3f24062902512c45f054e247c16d8e43207a480c8ef853d144940f622f82a71c8640d68ef853d1445403e32284f096930ff45a44ed58a6a13c275fc3f10b491e5616d891f073e0a9c22f8794981312e430e4b49969213c23cad00f0f2a2fbc3ddced5240645c460447958f2a2fe45fd92f517d91e5675f8fdd0f2a257c3dd89548f2b046c819853924ea1e5460350339e6a304a807ca5d201d404e7078a4ca01f29a452d8a6714a628fc3ddc6730f753fd68b885f512ae18ec90642db895a0b6a7f2c5891f253f8610381d29fbf160c2e885989fbb3cd46084eb5866e3ad2604cf3518113f6e79a8b949f173e2c5fc42db873e247c23e83ff1c920afc15e90d31f26133405f80ed050a0b6c1c88f7a9f53081c2be4fa594da0a727cac66925ed0b6e15182db05413e4e33c85c49f1f19ec3334f8b8c162fca7c3c95d02362fe27c1c6090c1a2eb27c0c6090c1a2fd27bdc3fd005219ec7bbc1630a65247e260891e9eeb00b41af8f7189c2199a7b7c5330a5205742ab4825823604644124f57840e14e42bf4f47840e15ea79ac4d325b52d2629a8528923f0cec1cf8f350d36123c177891f04c60a9c22f8f69169245c47a38be10ac22f6a7a3cf4722d22ffa7a3ceed1c7a3d1a5a4c2a708be3d5c8b88b489eaf45c48b48b52923f3d5c1778f350d36098c23e8029003e05341f8845f1ed2247c5ee8f338ac22f9248fc91f1e663d068b48c009e673b9c71e8f40923f247c5b08b6916962d5c59a811b0ade103c7994f5788fa0fc41ff82a708be3d5c2d2917113e93da633492309eaf117c51f8f55a2d229227a3d16912853d068b489449e7f134c9544f358d6e0cfc260847d00520e8c0e081ed07c50e7e79a839e9e7b08dc1378f229e7745c49018b1a9e7345c458e4f35837211c423981b70366027479a82ef1e6e0ce49084f378046031c1644f35846e3cd219ec33d05dd3cd61308f228ffb19a43fe4f3180a60bba797c0cb04513c9e304934c94bb45c452e4f25866e0bba40ac81517613c8e16480c700593bc68b892031861397608d84f094bb17cc3048a5c95e3108c4ffc26f0b55243600c87d48fff190c1b447f992c2046c5fe47a78c16440a295c1ed01a10e7e153845f091e14ac3d3839f15e224348c485f50ffe2c0a1cfc45f054e27fc52985f50c860e7a3d3c47108e61fe43d38ef08ff311c4153845f1cba1fe473184c31daa2f944a6811b1cda3c76124836c9dab45c49018c1a9d7f30646118e79a5ea308272ec2a708be39aa3ffc64325791fe63ff91710ff13906302863895e3462458a4779a3122c4a295c48f08e239043bc8e790a563c742664aed82360db2507c2630b5514ae3bc8e7b1cee11c473c8e5d2196122c2b48473054e117c26686b70c5e18dc3598e7305de09242958a3b15da283c8b88b05122224e2507cb07127a2446103890f87560f12295c45f0a56283c488917115e21cb44874af19c7a462457849119daa244471e8ebf081e2da2488c72d12213afe08d8f2f1e6e1aac7994a0f941e3afc8b88e3d11d93afe52d8a231d7e17845344eb79d6e13c278ec6371d693bc615f81bd1cc600b4079826f05dd1de63bc848b1ce13bbe33a86849ce3098c2d64befa2e2480c5f74779857e06f423884730ef2133405e8e709ddb14dc29c8ba89dcf14dc29c8bb29dab24ac71e8b348f7714e495247798ad2) (ReplayFast.packedGroup 6 0x17ce6a681b9129617cc7aa90510ad23ce467e8f0d128133f66a681b9129617cc7aa89ef1e462d3c67e8be89e4706e482885691e723c363398f230d0933f61038f0d07920d3418e8cfd06cd415675d836aa0a7092418e82e89e4714d43ee494b9a9a06e42f98f5512951f76791852907761f724a5d0351295414606080cf065e11dc175801f01413d5619f8f54a09f09242d6503586763cca786c207074e0ea48be83c701020c74175494b8be6353479c81b908be40d44a58c19129a2f1c52984111d6d3aee32284f49297252c60e8ebb1795252e827894923be14d471d8f0d1295413e827811b06da092417680812341413e5278ebb145540d66a6845f206a47e46178beb17a940d62f98d4d0372117c8fc903512ae3aec49b5035a06a2db475d8b42a06b40d4823c11b0f8140d652f8a351d7710442438ebb24f13d5617482eb04c22cf607380a096772cec5c68b3c9d77092404082ec99fb09241744a2f945a28bc5c6c60d2265201661e878d8a6a396a2f9cd4d057e17cc67e8805054e06f475d878d17f62f945f98b8f0a8643d23c6c45f171a1e345fb4b8d88be1e342fa8be30c76486c5c64cfd8d6633f2402c805206a2ba267ecf55067633f2822c11b257140d640290449feb09241b34f559d7600a44044ebb8b12169c2d2826f07e242ec23b48058be60a9c22f85f50b023aea2f9c8050be62af4153845f22e120162f982a71a9a117c8b88beb155d17ce56d8805054e17ca787c5351e1917ce19f86b708be17ca786c4dd1289390604082ee99fb18e42568cfc97d7104424145f39c8217ca5e1ce3b14c120be34d8f68900b0a9c6a68f3908be1374402882f22e22eec5c78a59881a120a417cbed0f1a2fac2fa85f30cfa160431d86050a523e4c29a868517e1201626e8a59054e353479c81b908be20148b8882f0a6a14a433d8bc308223adc4af853912993ade08d8c2b9cae13d25e1cbd50a722f1a417d171178619ec29484270aa60524112882f1856104427b4c2b926a2cfc5c18bc7081e3c325e1d1711786104427b811b23be257a5e1cbd51fea24d2402c4dd14b20a9c6a68f390372117c40285350a5219ec33e8bc3185e14e460c4bc39eaa1e3408d8c2b2572305a402c8050cf614a42138553029208944298bc31d6e2da44aa8ba51832102c786c2071e192f0e112893116762dfc5e182071e1a3c3c2268f12900b40d44028c2f1fea2552402c5f50c8213bc278840b100940d65e889311feb046c8e44f559fea252252cc69b1ed2296279ec11710913cee2f0868094b3117c6a682a71e6e28ec79c90350be617d48b886050b02161c0d58a589e730fdc25a84769e6f297c8b88a68922b246c20789149e67098c1744f2383ee3c8a172cd4d05ca0b6c0fb80cd08fa0ff48698f23874e19640fa853285cb0b6c6a682e5038200a41af847d074e033c1dd42e58d361adc19f82e905d61304172847d0ca200a41d381f703813bc600c87ce9cf31a6c7784d4d85b606ec6a68e79018e3c8c798c3bb074d3c8e03480650ad24e22778c48f1b460baa73cc2db08e206ec0de847323720ba4175809b04aa00b26a6c33f091e0baa507c07b2341124e0be8530848b12b42664025848a283c73187d51cf2009426a85511a9a051411b937909263a12758c207040622da73dc337053a0a7c1c58cc29cc713545854a0f848a39e401282bf1cc639ec256847d07fe283c1228e63004a39e415f809d1d6212b423e866d0d3614d4153845f0a9e2d2426680f305de0e9412492ff0ce219f479186851de13c8e3428c2f187237cc61a4eb1a0ee140428183f11d1304b40164b49804a0af42568b489cf70fc45234e63857e091473180251cf241dc20f8e7b0a01398e15f8245004a39e483b90d31cc639ee2a88e7b1a993a1e50086869cf700a48f14e79803e478a735c2050afd353601681451a99398e280853108420fc467c802c9c873a2448d4d158a86151c4474bef898211f25edc0cd07752c2e245850095fb15440a24a5d9a2a0702500c5dd0bbe2eca15dc5df0b3d091626b847308e22c2c79b8245013a06dc0d987791e4608dc15d91f105dd1de621091c2848b135c58584731cf61de420f850702023c8c79e82450b551de652e8b0b14021de4153845f15fa462479d4a019616280252ec77909ae2c2c2398699140239ec153845f14ba3c8c08085030a6a477c7214a5d8cda0a9c1228237048648147358a5d14d2288c2a18eb0962b1404283855515f704040a24a019cf611cc33d84d70d3219b41218f230202201a3bcc4d70ef2040424585068ef31a6433684d7161639ec23982a708be3c8c1228237048648143388b190d66280457e91710ef245c458a921b15f52c568c48f3895fb3a1c57e91891629280622f8a0113f12c66336923295f7462457d4b1596322c542f08bda95fb462457e4b0b88e211cc3d18b0a97b7150c34047a380321e8a3ecc0190fb11ede00c87b6972f043c3e04b0b837a0afc26b8e63005a0254210850701e63cc21cfc0cd02c50b6e1cf82db15e31e540e387d5804e00a416480cf08f91e5606580cd0f291eee014801f02950b6e16d839f054e117c5cb87d516161f541538af108be1eea585caf117dd2c1673c8c1895e30afc5824025804a2c2a3eac7d517b62bc455e4c0b89be00b25edcbdd18022f6c8df810f1cb52f6e29b8b94972f)) (q (ReplayFast.packedGroup 6 0x13ca2f9c5f312e2046c9b989848be72f3c52d905113b1020e22f85f3010626d412785f703722414041878f0be5204e3a187348f1f02142fac45f0909020e2f98083049e06e42fa85f70bf224c4126836d1262117c08c88290f1e275c47589368f1f2e3449945f5810617cc12785f90bee416c08d845f140e26cc3398b7e8be717cc2fa845f17d51dde2088c2a8beb093c2fd85f912f117ce12785fb0bee2602041c083049e17e42fb845f13da26d44fa40838372093c2fd845f072a17dc2fc88d312de020c4b3424f849e06f42f9869b0bea1e3c47481b90eee19ac239881291d31a6c7b485f50f1e06e449c89410ce61a0c2f089248f1f17d4127878f0be606f434d866b08e61f2c409c8090916169433086630caa09a466948098b5a169c21191ee8fd719cc90d478f8d363da42f9824f0bea20243c7847108be204c47489930fd62fea4c9cabd1326093495d85e11529264e8098be091d323a45f68bfb0d0217845c748e988e2117c8ef87eb97e21fac8078b4e90930d141ef4813937a26fc47489928f1f117c2f9824f0bea2024238878f14124dac51d8651054e0e9c0dd83af22ed20264048abd102621247878bf1049a4aec93c845717213c3e3398683122a150c54a491597c217845c44849938226ec2a189a09027477c71e8be8901328e452182070afe20162a18a1a8ed7081c1e445f5905e06e42fa8805121517d63b5866b26d6117c2fa8849023624544048b6116ca281c5af8c3d25ca14d440948098ed619ac9b585f51092046c48a845f105e2ddc59b853709e2281c3228b7310120daa4c7c553131d2456424869b0bea411c7b48ad691b719ec34748498bea1dac335936b08be236c5028a13141a285c29b857f040a21245038a1111d7154c61e48db8d36093c2fa81bd0ed619ac239845f11b6295c5298793140e29449b38c3d0cf24b9429a8403084613bc01684d10475236e71e85351c8e30f426e867b104348d4294478189e213dc3228403209e0daa2fac5f308be1e0408d9045239214f444a85f51349207e33185a48f0347e44f9476b9e7a1dac12785f3103e236c41081b911b611c44758f0f049a1e04334936b122a49e23c0c45f0f02248c807c6b7226618148304f0f8d363da447148eb8d363da447a48db8372246c7ca8956903f3cf43b585f3103e403c410c1b911e223844af824d1e1e103c495481f9e7a1dac2f990570372117c41088db103d237e29a834891b7093493c840f11f5207e47188db0d6644cc30688d511be103c29b867909ee1a4408c8391103d208647a88eb0d6644cc302860d11de19e431c8691063a0e4441083c8a0af06e44824f3d8ed606e4402d1df0a72240a3b5c24f0be61dac4028f3d20ad416e1268aeca0af046c80793730d363da44f1500f8d363da46174f3da08a2b4a4add00f06d520162f9824f0ed6046c22f8f3d100a4dcc08d905712ee281c207898312b613da402c11b08be2b7c503880515b1415e4d7840f09ee14dc4ea45f582360db41b486430bea0b448d04f3d8be6093c3b5811b1e7a415c9b989769e7b046c8e48539159d1dae3b58a5b1e7a20bc5344f3d944614f479d476b88be1dac82d8f3d13e93d5618983a69e7b11c434d845f20be44cc3028f551e7a3da43cc906183760cd431c4f3d940a285c2078c3d0a6a13dc2a98f3c9f2b19a49b54f559f2a3d5282fd05713d5416e4fa91330c0a18e418e83c9040e27ca7aac60d14c91dae35b86b30ed627a213ec34704f91dae22f876b22e244cc4fe8f5513e614e410386ab0af53d564b18f5513e5415e2f092f29eab081c8be82cf078d1dae52f91f9149d093e0dc824f11fe093c2f9845f0ed523a67ab91328ed725ec7868aa4849f06e479c85f3049e23a43b5893511c22374791895491bb093420888dd12be3c3e2ce86410b0613bc4ac895b8a6a30f246ec59f0ba616744ac86411e1e13ba3b5cf230ed5235e503895a8ed717cc0dc824f11d23ce422f88dd0ed6117c46b89b51209235e79c845f126e24c42569133140e11dc302893307fe3e4a3b5c45f11ae1dac24148dd837223744eb89b5140e477c787895293af24c4126937323be13b493c48dd8372235c5f588dc91d3234c791845f11e223a447689b5882245c424382d1124d093e79185f3049e26d422f811b130a275c042848708222b6a4ebd373179d26d622f8f2312e1093e791824e901309249b3424f849e17cc7aa88090236117c786845f140e4dcc4d9cbd1100a2f32404c11b08be20245f589db140e20144eb48099e72117c4d989b72266281c30289b51f260ffc4044f559eaa19cc5bf9051810a46825bfc11b0d0a0db429e824d16fd3d56339811b1eaa1a141b4853d0c8a13d420889a69eab26cc75dc3b706da0da42cb8eba849f093c791c91f101128be33e92b0940f161c30685ee849f093c34d8f3908be281c899860517d628d451786b30cf21724348828d0c71281e7b48a5e8107020c8b8424f9e7217cc1ca845f1eaa093c35b92f71e4619343248083140d3d5e3029218940f28bc89986050b89093e22f8f55072a41445038083882244cc17f8487124e02140418231049e495a503ca071eae28aa828c45f1e453d568b88f23945a25bc786c0850909206e40d82c292e325c452d8a3108223536042848699fb25c45188085039d17ce34d8f690be5252e8288f550775) (q (ReplayFast.packedGroup 6 0x81c67e4e6389ae411c403890894b7296c3ee4bc3821e04549108b698aaa2102403c80709ae2da47318999049a2f0a731c10f022a48842aa8880978707341b582050c8622042ce85552105201e3e0810f100d1f7604180251cc61f7426b866d26d617ec0dc845f17862f544af8f7b13c52f0e26b845f23be14d4280840309062aba4acc5fb25ed1f7601280830372398c4ac87dd12be2ddc61187c1021e2f0c91047dd9e72135c0de91df0a6a4884280805507e211dc06790bb057e1f724acc083004a06e426b8e6308be411c4ac8bd512be2ddc82b89e292b3117c041802509ae06e47318b97208e3ce48ef85352442043c827894512b1413e3e081d1167e02144cc5047978e25347bd89d09e7b2efc2d6495992b238ec4aa4a8f951e1f044844f0f8cfa1d9a73cc543174a38ec5d54e63810600940dc81bd09ae122c2838a2d121a11c40dd84c301a2398c2a88145177e011c1c9833305492dce2c685a4804b2dcc041802517fe11ec1fe90d312852ffe359866d0bf24bda46bc08511ad2dce041802516e62fbe2a78c3c96e7020c01284d7246a250a5a4c24d24f1250e2a7894296770a3c2e44b07849a239a47ec24d130d0096012878f004a23f40158bee95fb076490e48fd810600942fc866d15fa23f45a48e7895fb020c51680250d3623f4499866d095a42242618da308fa007c1fe82730a0e04d41c98a5d99860a9247ec083004a23f404184ad2112398c23e85070052007c57e4a2d8cda17e49b5498188f60fc41fe88ec92cf191496d496588f60fc41fe88ed01051b9e09a86e6929713544764905883e2c1a47ec4d909b62972476c5010a0e14d40878ebe91ab19cc34285f58a6a36fa012c8d50372242c46a8083004a17d4476866d26d617ec2fc89b708be29644d748ed8106009446a866d26d617e422f8f0d1565239e1b58f0f0b3917d6336936b0bf217dc2fd89db17a202142fa8bd091af04540e848d581060094336936b0bf217dc0dc88d511ae23b482388fd11cd235e46a80250106135c336936b0bf217dc2fd845f11ae1614482896725da2592482c45f0106135c336936b0bf617dc2fc88d71ef6411c50c88fd8a6a3cea46bc94b1e7a28b246ac025010619b49b585f90bee17ec0dc88d7120a23f446a866d26d6135c0dc85f7120a1614339824d0b3a100c4bcd1af0a01235e01280830cda4dac2fc85f70bf6135c22f88d70b0a25e478692ed12ed25e64bc88eb0bc22a4a46bc9811ef62aaa46ac8d50bc210349784025804a2e5c0418bff004a107c74081b908be2dcc59d88d696e7107c7408a0716e52cee20f84d70a0e043c22f87c11d022cea79bc58d1e4709642d34bff804a020c5ff841f09ae48242804ebfa6fe1a125ffc025172f17dc7914b0b8b1a096c2d341cf977e334a012c0830372009426b8b0b039e2e5c75f89511246238c497824d17fe49e420184570a0215fc105855110653afe26b8ebf16ca267459b824d11d649e420184570a0215fc102855111093afe26b8ebf13aa093426b904e972f020c0dc802509ae2c2c0e78b6d0372255c26b8c1d0f82043c08a8b970a05073e22f897311ea297c50b8a571e6e081c0e681cf021e0b4482dc507080649e282bc08522f9414633e8666a09f49e4787836c9617020c82784d723be14d4585504f81064824823c4d70a0248841f8904580aa10aa807c5350afd3dee0428f3d890e0744787c40312df043c283494b945a02144b74025929617ec04181b9004a17ec3368e789297020c0dc894b1522135c56b890b1d7f1f040878503178714d471e4b978aa2231259dca07183d252e5e181b9172e2a2c0dd858508be17ec79c913322e2181430682a712960e9c32c86630b8a2cec9768b32972f17ec04181bb0372117c5cb917123be0a9c29a894b24420e9c08791f2972f241456786730d0a14d45cb9220978706e40dd89f51e7217ec22f913322e2181430682a712960e9c32c86630b8a27da5dfc4d714c3015c48fc0530a0d23a62fb891e810723a40418a5b8d36275a48ac38d068a0a7216dc65125ed020e041893305b6020c5608a5b08be158448a83b694b72f648ef8543170d28c652d8bc314d124ce2fb893293af17e47b4497187fa25c24d9c411267d0b6e16d80830bf21e3a3a2c7450e6920be5e38f35177d0b6e41782da92e33dec2a98528925b10442078b8289d3296c5188a611c6e288a16dc4e901060b6c4eb845f12e23afc4968f351846274433989b3049a1a14276843188620d9a603c537180d13a641784e8980f103c2774bff91c623ac4ab4bed80ae10b2274c08313ae13a25e7ca0714a129f63068a7c9777102c5c6c537267d2dfe79a8ad689d3020c22f8b7f22d22b343398b8d0b0a3aec8ef84e90c8e0d96276836524f12e368fc8bfe96ff45a452291f9149928ee126907485cb0d341d342db81061e3c17282db06764b624ecc2a705d9275e48f847d098211ea4decf35159126ce9b9899393923cd44e84971980e3cd460c4933923e478a492c2c3074d23ae12692ba91d3020c3c748dd8d560f0a469c6490c9a1712414c66b26d51e3e25684788be7196433185c4849f2eec49e8f0d137d020e0dc808311fe093c041845f0be63c342fc8aa48be717ec4bd4083849e17e479c85f70bf6117c0dc80830be6255447888e111ba24d22f9c5f90bee17ec2f944f38a7e) (ReplayFast.packedGroup 6 0x2f2a268c80709a2255449a481788c2383a403c8170fb6073c3fa88d50d2e121c403481788e2205c49e84d11825205e34b881718451fd620f881f21391f7e14486908fb724ac20f87db12ca1f7c262866b0d3617dc3f7936b0fea2e645ad88ed116b439445a48ed8a8a47123fac56108c22aca3efc96512561f6c3ef8c130fea23b23efc4030ade1f7c244857d010208040ee810f1cae157a3efc41f0fbe23b45ea49659256107c3ed893d1297252c4aad1df0a8e150c872888a929b161c306924b2205252e2b0846123be250e2a3854321ca221a49ec6730d0a151c2a190e5112524ae495894b126b11c4566492b89a21f6a322c63d0abd13462b7855f09a219144b2481f8bee207a484c34d06cd1fbe2fb8f688fb71a5c3ed8c030fde23545c983fd11da301246ac8d508e23012478c6610b1a20be2c58e890a0d1f6e417841f15a6121c34b8ad511ae2f2c3ed88ed884a1074335869b09aa25bc2a79207025a238433d802d06ba199a470c58d0b124c12417cad3090e1a5c0e7882f100f201c46b84711795235e30484610bde190483e482f8bfa207e57e849c900f11c461244878d2e201c201841f11ae207c230882f24060edc1a685e306ce121c16889a491af2f2445cc461090520be2309203054e0e9c1d4824e903f0ff45be447189aa11c240bcc21173a178c40b8680900f477c47685350cc214242d487fd821e3c7234bcac3039e1ff440f869708c22aa234bc69b0bee3da456b85f7100e100c417936704921a5c8ef482f940e120c5e248078bee201a3fec3631de21ff240fc69b0bee3da461191df173a205e2a490e511711ff62fb841f103e1ff2403c81711d91ff62fb866b0d36107c24e80990b4a16b43308655036a334a0e7c61906c6073a2b1c66b0bfa4bda1fec5e3076d073e01281cf0ac606e422f85611596182446b85ef08f6160432183fd07e2141c08787fd06d5158e01281b9039e117c56a8ac30c1217bc32085628c77172c25c83170c3915763218366849f18242f7863b0d5d073e4c281cf049e157455e8adb049a242408d9055081e2a7a3c0c553189d15760dc845f039e2b4c4de802517f206e422f90d317ba15bc4a1855d09a219f429486938a6a15e2127c82f039e117c127882f0f02100c0e785fd11e2009440388e10a7614dc773892b11261a4c08d87c11669238620188e109ed201e34d8bf9137e24f45c790fb17f61dac40348f197ca3adc4a6482f8f020fc424581b908f51dae191876a8ffb09242d44781905e073c22f8781049f093c22f87fd155e120c786840b13551ff649a8955081624aa3c0c025039e20bc56985fd0f021a6c47887fd15d123c656981cf105e2af454788e182362422403c7fd16951e062fe88070a721e042fe89670d011e067c38780900f201c5fc489f8b1216a2417c1b9004a073c22f90d3113e23c44bc8479097223844c0882f0906102c7ed498197f63f944a14979913e19ac34d85fd0d4e117c4bc86b520662fea4bcc45f25ca23844a189931e6a30345ab860b12bb0c8c315494397ba28c45f948f1839e227c8ef85390a862e3a403c5fd100d23867ee8bf8913f117c7a08be4900f259c1db47dd8d3600b41ae8766839f23c40dc866d004a117c3ee81cf113e250c20188e10c062554241880717a92556241893491c3100c336849111c225e4403c981100d2386470895d12aa24ac2ef933c93031ad497b494391e2135c2808507021e073c3ee854f13c64dcc617489f839e1f744788025184227446118c19173a177c44f84032679227e26b84718a9e14020e7c7dd11e2135c22f81cf0806107c79c848312862f520e7c8f10372135c3ee898108be141c280810f039e27840e6820508e23dec5b489e288e32f542aa889e839f23c42388025037a1a6c2fe84d70cda133405e85a50b5a198c32a81ce94b70b4c1b649e18a9e257a4c0c4d708be308c82385fd083e3cf458a47dd804a260458289050fba1a024c0c02511e206e426b845f1302411c5e1840313c2296c2418543170527865e989e1249a25725e1c8f109ae23b252dc6810bc62e0c4d58f7b1255260626b841f11d9259e2f185d70b4a16245d548f192ce100c01288f11302434c26a894312f330e44f18c2f049a28042cf496791e22604869897909aa141c52d810f08be250c4f18c2f049a259c1b5497991e225e24c0c981083e2e961f8847a930326043c74a5b9286304a518c56f265526064bc90d3130225bc60949819302141c087845f1cae4b6a4c0c5fd102d25e661190d312df13544a14905920a17742f18ba4920b30b42f08bb091e3009456988f10cfe434c26a890515ce3a1c56d49058a6a251473c48f19302235e2fe890489d3107c1ff866112f10ffe20f838f8bfa1692012c02511e20e3c46b847b07fe11e425c90d311d225bc5348f9309d125be4788025071e235c23d88e908f20ffc25c90d30cfe06ac51848f1871e235c23d83fd21a6009404188f112862ba24b2c96f06d123c646b838f12c9235e012808317fe215e5748ad323be1f762a18a9e8d2f0db429a810f240d0e3e04181b9004a19b422f87dd0d66296c4ac8e63071e1a5c42b88f114a6081467e469792121a5c26b8aaf1ef62f0c420820503991a5e5e389d111ae22e21c7c555071e1a5a731c0830cda1f74359895914b606e4012845f172e398c50988f114a6)))) (q (q (ReplayFast.packedGroup 6 0x9721e7c3cf0132032404181cf0efb1f2c12e43cf8132020c0648f3f079e006412ec3570bfa06d44518a670b4a169c20d90848193026404183571146073c34d825d0efa2f944a68be3036a03223bec25d01321e943be8c23178e2e7444a8cb88f4b2e4c5868c048efb026412e877d17862c345e5477d97862df212ec1cf0132020c1ab88a3036a09745e2877d0ade2e3c5fd85430af11df61ab869b0efa1e943f58bbc8f4b15bc2308a070af2150c0648bf68efb24d45bd425d839e02640418357036a228c12e85f70efa3b9c56484d306ae228c27784030b4a2434533477d8132020c0e78f3f06ae228c0da869b0192020c1ab894d158d0f3e8fc8b9884bb097479f8c13172a43ec608425d86ae1a6c3d280c98b1219ac33e880d0cce137c46f4099879e1a6c99a80c901321fbc3be841b04ba23745298a0d12da306452a48dda66a032404c869b0fde1df420d825d079e073c46e8969147e290460c8a0891bb4cd406480990d361fbc3be841b04ba0f3c79f8a4912d6292c60c8a0a84bb17f44aa8daf03ee06d412e88f11011097612e80c6819323741e789ed266a032246ed335079e073c23f84f101930d5c45181cf036206d406488dd11be23c601180c691bf10a484285a891bb137c46e40c7805a23c406383bb1b5d2376335869b0cf6032433348a3827a09c41bd455f870e1a42278c4f1143e294c51c8a450816118499f8bcf0a6a235c61e8a5489e311fc2af8a4912d6282c27886b31832259a2afc47f0abe28a451f455f977624d451144f1943a282c476898f109d0f3e1b18c03266a0f3a268cb8711da228a1e7c1b909a2073c278855f079e237446f49d187221a4246fc8df156a2b2c30489c7132a2cb459c8b050a6e1224277862b0c820b3c2f849c792ba25f21e7c55f079e13123d2c7a517ea25346078c19138d1e962b0856f1e7e118453e8bb8879f157c27884d1039e02643be89d1083606d40d883cf0f4a23521e7c5fd013225541d383bb018e0f3a4e8c56f1e7e29f455d477d813217f43be455f8abe300a46fc5611e7e118455244f189a2073c27848dd980619e42c485fd013223722afc69b0fdd13c655e8f3f15910c86190831f0dc9134660181cf0372134435a856315a6274456186b50cf637a446f84f089a306e460181cf0abe2b4c4e88ac309a61342278c4d320fa13c408c889a93a32f645db907d08c2235c3208a0717ce17bc5f185f70c0a16247c98e8126ce11146bf455f98061a6c2fe8f69168e157c56a8609151225744bf48dd94664b922afc69b0bfa3da40dc8c0113a22d8461084d30646157c46e862a968f300c34d85fd1ed2073c4dd8be5168e30645f343cf879e291a616c6a307c9306619186090c55303625b8476980706e40414bff8ada15e2514c93514512fe614085ca97eb25345aa4bf38bee4d9a5efc5f70b592f4e1c581ac955f082c1e440838106073c5578bd323f22b345598bbb21022eca5eac56f0af12f4e0e78aaf15ae25e45548a9919722b0a557cab7155e2f165c387eb17bd2abe5578bfb126a2ef25e1c4d320f92e0e304862696d300740158428962b012c14f4b05965a102c59c4afd8d0a18f42774aafa3be150c5bd8b87126a2e3a547c2690b59299e2c6858b148d28ce20d93131e46291a4c0c98112c928c629c853d1433150444649e18a862f8a3becdfd16e61df452340838cd617f4041936b037206d404c80c90b4e169420d82592176315c52340998bfa007c04c8423100d260629d853f17411f3656b8537154503260da81b1037216342c590bb1302291a041c5630d72020c211841b0806073c0dc81b1036a03244f08259148e49f400c87cb0a6a4cfc3e649e18bfa3c6c40440c98bfa15d406483cf217520164028a2714ae14dc5214805937a391c40249bd943e14f451c4979956e14f454c4965917a225c29b88ae8107073c0dc81b1211e06d42fe866b0d36020c24e80990b4a16b433086630caa3c0c66949558fae23c2495c8d5074d23c64b28a46879f096440441cf91e2073c20e842509aa369c33d881f148d073e4788425083a107c335869b039e0d5c0a0837706f6168c12e86a71256291c1e79206839f06e40e749438a8e150c42541cf839e23c420f90e512f226f44a189550a86151442d4943928628d24dec9790af215bc4f8497994ae25e44d5c8510a92287a4aaca23126a28724a5c5870c0e17c2478c1b911e124f62e585c505061872478c471039e135428085070a6a05044d588f1127a1a044aa894b13f6178c50c8817143923c62fe88f10b4926ae99d88f189aa141c09f812d0b1a162c47890bb132703144c0c5751e0525e68ef8a5692cf28cc525893514cd259606382c292ab299c2f18a229297287c2f18a54927b29a45268a3508c22fd2495c1dd235206d405e802c91ab0d741af802c916b08640ee80e103490e7e8698479073e14ca403d1e309391fd624e87db81ce133234bc30705851346561907d1551073e0dc81ce890f0fc423b41cf839e1f6c3fa90e50ada134446a8487100e252c495893517321a5c45a493588c21582495c8a10d2e2e12403c93d119e2ecc34bc5450af1121e3ed84d111aa15b434b8ad3090e300c7938c04890f2b4c0e787db0fea134446a8403090e201a46ac425083a13542b6867b24d6153c281812d005a207e335869b06ba163433348079172) (q (ReplayFast.packedGroup 6 0x212a476c8eb071205d440248eb91ae0e2479d89ea909f477c46b48498d6e21222afc8d70712213c0dc88eb0abe47e44dc455f8abe14e455a484f91ae0e240dc896b11da28dc872884e91db14e42af48eb92fa135446f484f92d6213c2a3855e91bf093446648dd8ade285c42d820b0af6151451348d78ed213540ba838913fa23f4466c36d06ce043c3218a230a0d22c630689ec871322c43b491f90711031e466825704ca031a466c4d9116746bc28148b1916219cc0a088b30d09231e12484d520b522ce29a9206916305041bb837f02ea05041bd81b1049206d412b8265018e1364283840324f22ba2449c25704ca00b21c4c76923be151c1c4488182ea020c56f4841871647523b4c1750ed22b5a41dc4df0b1e41423b4c1750ed206e479f8acc8ed305d4560455f947627c2278c24924f10e2612e8864857749e4276836c82eb0aec0ba8083159d0aee15d817515a50aee1c482bb037205d404184f10abe270c4d884612266210c30486b313a5157e238840310861acc93c824d148a28ac46b8a5489e319ec27889c313621da44dd88d7267e274c29a868e89e32adc5548927108209345224389857606e40ba838921ce13c44e189b1107a26ec4d9853f134913c65618ab71082226c5be840f09a314fc99f42bb82ea1a6c4eb82bb09e21344440855f107623ac2ef8a98907728e47298a1e89e7046427944f182ea25fc0ba84f10d36275c56a44f1857605d454484f1107522064e989bb1ca626922afca5517ce09342af42bb837205d415d897f21ce0d5c34d89d70cf62b0c4408be709a60e1c1bb88dd0d29220646f92bb0bbe2cbc41dc95d25bd157e93c840f173d13c612689f289a31ad450643cf821e0e0a0bad33502e90e0e2a79206857719ec1c192c482eb020c0dc82bb02ea2b14555893515b505d615d8175079e134449a8ae70d6619ec47884f1157913462b7867b15621acc3498348879f0f3c0ba82bb037219ec2af84d113961acc4d188ed13a220ea268c1b9159206e415d8175079e157c5538acb0d66210c4c784d0908719ec278c54f069113462688927049a13c22afca0b16722d5c4968b2c879f0aec1c483cf0abe439c2b78881108624d44558bbb1125210e33d820b0ade210a440c8811132134c6038886910319ec10588438af614d451f484188c226d2322c14106ed157e0dc8ac903720aec0ba83890cf6439c2af83cf06ae219c26884110a7613dc493810f04920dea2afc55f17810f3e1c4817505760f3c8738645167e2d2c5dd8b348c8b19ec3228461108226cc29a853b0d1e220a420ca591655191633d8b410abf1acc2af43cf83720aec59c8b5721ce2d1420888df24f105d604182bb03720f3c0ba88410d5a26144fc824d20e20a9c484856f074e0ea432286b09083020c0dc82bb079e05d45648609138d05d642088430ade19ec3568a13049a15f42bc853502ea28a4440417582ea0db2420cb57141625b42ef8b2c879f0aec0dc8389079e439c45988b1118e210410590ac918f18247078a0908c2267a458c6ad1cb2082c43743cf8712439c1e78a489087264440b8998879f292c4218b3f079e2202421c6091c1e28242308b28879f14ec4d942bb81061a6c4eb82bb15ba0aec04181b9079e43945628f3f15710f3e04181b905762a2c4d38083079e19ec1918f3f108613542a79207025a06c40b1880090872abc45343cf938a0f3c45842bb8d36275c0dc82bb1596210c87288c6908725d40dc869b13ae0aec565856f1336210c466820b0af615145d8484383721a6c4eb82bb159625d44cd856f24d63cfc2b7869b13ae2814421820b0af615144d64a058ade19ec34d89d70cd229f450284d50a9e11c4903812d027e100c20c92790fba09345314a05915a082c2be499b910628545ba899b049a49e42018471256e2d324bac69b13ae439c0dc82bb1596231e79f8abe85770aec4c286ad12e90aee4ba82bb06461ab446390e51e7e2af2463c56f265649ac4638f3f1409231e33d866909aa153c2389207025a04fc20c87dd118e23b45d54a05955e22aa356c56f0c1219143564975837225d44be49c98a7626fe08c8e5a92eb25d415d81b915921824899895d049a27c24bac2bb21ce06e41c488b312ea3cfc4df8609141226824bac3891cb2082c79f8864916722cc4e486091412268a459c9751cb2082c4598e53111525d65ee860914122e1a15dc9750372294c524856f24d63cfc5028a13169609342388b3508060aea502c67b0cd2182454284d50a9e11c4903812d027e10643ee8a09140a2ccc2e888ea94cf04641b64a53a1ce06e45248f3f14972d2c3048a09165529265ab860914122cb251fc3870d2928ce2a9867b1451257683885eb12b928a61c8869491bf092446f4a238806167250ec60913d928361c68240934f269c476883e9413177c31349ed8b0a17c24b6c99511d62d4a2e7c0690b9d25a6126836692cf04649b949558baa48fa496c40d24f209340dc899491e323c44968b8d153d23c64788a93082222e2478c537081e4cfa46fc38715e523760878ed4900314b429784bb0ae9020e0dc80828f9f15145c847a5819a131a3bec53f143d0f3e1918aae84bb0e1491d41cf86ae4402064c3812475026625b84788107026404183572202026404181cf01921df41e780990192020c3d2867304ba49fc3e747a59002) (ReplayFast.packedGroup 6 0x1e8c9148361007e1f3478785f70426020c10c85a124521fa43358a55076a00fc86a825906c2199c134842907de0b1c12484030c461ac453185130a4a22d4803903120563fcc80e8f6b00fe018425082fd03ce25fc069911501ce299245ac5250a2609241c9897f116a043c8ef84f7138d086633585f714aa4d9c2d3865b0cc619542c68dcd00a2012c02a82a5053e07741c982850432469a52ac6b7130202fc10e80e714a9084e86a85f70fd2020c3358345068e0ccc109824904d2168412c829505261e8c3e6922906c21c2c78787a30d622cb62b5857303f20342109c083068e46a41a2833321aa17dc3f4866b26ce169c32d86630caa16346e6828500960154150821312fe15ac595c4ad098d084e10983928d63477c358497981da0a8a3e6c9790f9925962128964965307dc8e84b2581823cba591c1ed038d2c5e0ee810124cd2c464768cd4961b01540a54b07836e00b2582c2c9160703048d34af989be100257bc75d1cbd270e17682ef065e0b22138c27113852ac691a86190a612aae7de8ee105a23fda554cf011c4a4c9c7004a239aba1c3a4a1c41d09b2141a473c67d1ee11ac64738943142a288c1d586b0954f17dc2d34a699fd63b247da4a659fe6401c1678ede94c717dc3f48b970ad5264e2c6899294b31c3c6ae803e94af0c1c1624a55a3b21a9a529c0bf0f4929464c093010c71250e5848943267e2c42526c0570b49292e1ab8376949307d40838162948b07dc0e34a3f90ea233c42d884514770ac48c4476191e21d8251bc357019128ae6ea81dd143e04046b38055007e284e1f8802c936326c457c853d160526c629c89b091e323c47888e0902da3c124e6c33f05dd23c64788e1902e63d22478c16702d238ba358c9cd0ade23c4358863f0cee4a8461a49cd936e273450989c0856f17ac15b4a2394ae1cb458b4a1f8056009c34c81c72222033450cd1ff007d1ba65268a570dd229a250aca4d0e5a2c424bcc9790a86272a509cbbb135d249e49386b0941b12ec22449938caa19847b78992940f42ec2634993a176264c0164a05a06e1aac81d49cb952a2a6429c8aa29303260431c49c796121cb452149c3a10a266c4e148fd91fa2a424e2c3090b8d270e0958376937b0eac537473da07640e47f9902b20620fb42d885eb0e7926e61f7899a936b0eac1a792a09363150c57b43b9818202fc1dc49ad87564a8a285c50b0a2608ea374c56f0dd126ae2d3866306e9269e2d386630b1616341bd89a3825600b24d0c9a50a7226824cfc4bf03f206dc2ba499b86b20d6c0164965883a25924ccc9af13aa14dc4e049919322068c0af81c6932305740d149818966131a4bfc4b1098d25d687e803e8a8315044448547171115062a08539111925b602f938292cb05044b647d78fae25d23e7c98112ca1f3c5f44975a34e0b224b6d2dd06f60d64016496b964a1834591496982820df24aed077005a04b428148e791ce2d92109c1dd0426071a4a1cb091602102c57f4935962e3cfc588492d82660df23e6c7cd1581249e33b8ae49213401c1e08f9e8e63018439848fd875629fa478cb0916222c0458b8bbb15fd0e661d583988207040c082866691db030c066822891d708645d648e796862d6c5a78bbb166d23760ff83ba91af290c79f8a56918f0ebc6cf4881891a1a9a41cc67d0b8d1e661f787698a5e36c4294476582fa14ba2c3c0c1017e0eea1cfc2a31a220a721c4c5d5186d0d7e1bf91d485770c2c1dd417591260dd2063c411018d04d64f2824d14d5031e2078b848107031c0418acf026a031c041817521ca34548ef813484bb161c2f84175826a031c04191df0a72404a09ac881018f0d7c569835f018e199412e8175057614d42818501026a100c1c48b49107a15244d2438984ba031c33282bb0a6a140c09a817506be0d5c4d542bba3be05d60ba835f018e0d5c52b866504ba27541a6838884bb0e7c12e835f12fe0aec55b439f86be031c1ab89f286bf031c1af839f069a0d9c1268984873f0d7c063835713f1026604c839e86bf0d7c06386650eca43943b488df23be150c2a388388ed30d5c8ef90e512851d961af876523be14e44bd47658eca031c1a689688ecb031c1ab835f23be14e44f74365843621021afc35f0ed2031c1a6866502ea0e244c3435f818e0d5c0ba81b9149a1e641b287690b0a19943b28a3508c2281c53285ef0c0a0d7c283840309050d7e1af835d0cc6196409f802d0f2711142e24765945a1ab453543898b0a2c1a1b2c76921ca031c1a6866502ea0d941c4824d133a21141058369021e403c90343898b0a239a1b2c0c70ed206e4872835702ea237452640c7871225fc1b284d511be031a323c67d0cce134e2c7876486cb0e241b28ad28577093415d43658712031c3b481b904ba19cc2c287931586134c32383651d751e4e1c48ab68abf16445fc425da3be1da2063c389018e1e4c12e866d0abe06d434d88d70a6a13549038501027e3c3c46340c784ba05041bb837f0abe09740a0867306f606c40da80c684bb0e2412e855f137a235a12ec25d0abe19cc1c488d70d06178450c8b8891af477c2af48c79c762942427c4190a0d157e1c4817514ae0e240ba876918460504463837a8713235c42785390a8e150c1c4855f0ade23ac41c90e512f523ae12690f706cd0e2646b88eb0a8e150c1c488ed21ca))) (q (ReplayFast.packedGroup 6 0x194034852e9b63185439e4dab8c2a18e26d3c37f1091367e1c691829aff02441774d37803a34da6aec24d0e5909b62ff826d26cd34562ff82ee99fb098c670c5ff0b4d334e1a8836892570bfc17d82f31f8d008e0158023003a24aa5f3cbe7190132e62b7934c905f01144174cb394320fc401f4cb180aa140264ec6090be11f5e2ff87d698af17f42d64c2186261cf260cc30104f5304e8c78ba2982303b40248daa981f16d41808cb2901712a4405490d846612a44864c0786321872602ce1302f205b47b54c03804e0512600c1ff07792fe618a829e97eb06046d842c184860b02192c2cf05e60c925f3cc9d06492f96180874a97c70fb4250843a97bb00c40374487895a121a5ecc01b17b128560fc81be8a2728542898dfe88c708c416684628dbb3a5c74886dd1d292f66014842a979f00ac014836119bd2f1e0b38e98978b0bcc1954bc1892e1dba5dbc5ff0b49052e023814a976303a41144bad8b664c2438887490bcd2e9e8ae843b0e8b003c00a8c928c231d143084b9f8d460ba25cec5fb05d12e5606e931900e12e4e02b8272971b0e1c13383750cb2198c34886a30b4d0de61c28378970f0a0c0684b7d933600b4093837696f7163c22285ca86f317dc1338f372136169c1bc83f500aa049c0164b758cca19642964b73854e35225b0c3450d6e2fcc31c85ad096618849808317053a0a7c1c58b4d8096330a5a5cd45071a3e925a4c6b707c52d1e34c92aa968b015c5094b418bf64daa374c0650dd12cfe2db85b320592ce617a8ba6966b44dc257852896670af40414b2f83da03c48bd4b0b80b644ba583d31b21452ac60f4822a951f129c98541218de244fc0904a63861e034252ec4a107da10e252dc57703ca1b5a52ac0a1003e11da1e9c3d30d4d29460f4815a943f03b44bf4a1582e605b477f4a0781ba01c2502c4a9045e24324e3c16902ce38c24d8c5fb0d6e0cfc31c4435807210d24d6c09d217d26ae2ff8e70933f17f4902477181b21dc24c9c0d71c0525762ff8b0a926b1a6c50f42b382d6338213bc2b304ed1f1602e87c4926744f421c490d8b6e32c402c48eb8e1a1b3c036800519a1238602490ec91af296c1e448958676097c15247d980aa43540a347d784c64d9a3e5c05508511d861ad83768e7b03c48ad43c786460f1a338c895171e150c5f2433d81220cf2109c0cb019a187200cc5f70032426c13389ab0b4e0e1433086630caa162c451837b268e04ac4708768803317dc1098019013a098c74240198426108c2fb8f370032107c3db85a50cc2141c09681258f4600b200cc1250426020c3eb84230aae19c4010806300ca02f4062814b04521f2c3ec801914621d82338c1250426108c2fb8f370ce23a042d2858b1b92155c99686e9820e00b2373ce1f268519c6092821301061f5c21185f71e6e19c42c485a107261b9c060833314b91b9e1c9828514c60d1c14e46718ce2084c2fb8f370846106c58346718bee169c1248125010619c440287cf0e5a26c2338c0830bee3cdc163821308461f5c092841b005a11fc311810d020e06bc2ab88010cfa0e4c1da8ab11fe6407417e8671141a267c39e46718a624c0c5024125842617dc092841f0dcd04963d18213084617dc79b81250b4a162c58385f7024a16942c58f370426108c01685f70b4a108c0d7858b1d0213046e48670824b084c21185f71e6e106c58385f7042604942d0841b1012162421184c1212e06bc338c575132506ae22386130355049610984230bee3cdc20d802d036e084c21185f71e6e106c2d380830fae19ac499802d02ba138412482c7076a00fc3538125098218bc0d785750216426433385350ce21a144e386e9126904961da803f0d4e0494124829305120a5c47581d702ba04940d2853523be271c49a8a150e5a235a475c1dd098218bc18d88ea884717dc2118a8e8faf17dc33586b72432436435385a5092e122c5158c5b007d084e2fb8f370426098c19d90350b5a169c177858b00a202445038021148e1f5a417c0e101451ede2c5841d0b4908662d685a70b1610a2109c5f70432084c740841d0d623cdc3db87e98f4625723dbc2190f6e3a02289c17302ce384210cc5f71e6e020c33585f70426086452a851314a21a7435890770fd216b42d285070cc619540968cd28fd3020c33585f70426086452a85130d6210743db895c8a27006428947b78432084c33585f714aa1ac427f90e50f6d1ba639686e88f6f48b43d5cb1103b91ac62fb8631884a2a3a10cc5f704324d9c14a82930e160a1c2c4866b0d4e18c441c45138f6e24343d589ad0fa10866597825904d2084c2fb87a304321694330882e84332cbc1a287a305260a1c14a825904d2020c52b8333068e084c20e86b1043214d44ae42198f46028c10c812d09fe4c14509851284331e8c05187e911da0862597c333068e0d1410985f70b5a169c212858d050a1ac4531c39319860a82358d0e50427020c2fb821316e62a3c74085ad0b4a162c5318a6504921ac2532c6b714a11fa652487e894c717dc1098a8f0b5a0d142d2858b0492020c5b98e810d631f343d18b070d6128fe2df8666916b06640cb82a28fd32aa48ef8a3e8a4b0eac42e4513a07240ac7f98edf1cca40c47e884a108aa16d406a82fb0d8d08668eb80d0842743542fb87e9010619ac1098a55076a086413485a104b2) (q (ReplayFast.packedGroup 6 0x7f40ff81f31d1a339c74d427ba2be02e411e8e93181e16bc13d4c0f815a08f474981df03ee3a6c6078ea503fa07cc7468ce799ce3a3a607c4a3246a3a8211ecbe7181e08f40b681f51d19342606f80dd1d1e09e46f2423d9d320a440fb823c92670be44994cb59d4649b40bc81ef1d1d304e25484ab1d3e14447524c0f8e6a379211ec23d17cf07b47474bad94a23a5a11eca5101963a5c6f28e9b07820bdc06d8f6f1d222f9c16582cd1d2a08f41614a51851a3a62499c62506551d2602d83030b66324c3a580051df91c8e03480d124c20bc418a830b1d2a3a4c74b8233196a334406e87110e4635bc2f58f8d1d411cf622a80b901560bc41f6873d0b5e0554748803512651cf60559149006a419a2f3ce9d07d2179a13cc2790e6b0a4474c42799d4e03a47498749175a3a8c0ce8a8304f23a7c68490a91a223a5400f802f1d2238cc1198e4e84f32eb4751902d1d4a2a0c74e87491d263a9c03185b5089a0fa4253843b0e6a44d48d98e95062609e474681ef0e7909e67498ea70b6a2eb47518a831d3a11341f4902d1d4a129c21d8735226a1ccc8608279002229425d6c7491d263a9c0748063175a3a7422b84b31fe63a7c1f48c131d2a4bac1898e9b226e3a942538c0e98273a4c7538ff31d3e16d45d68e9d08ae304c8d94ff39d261d246848e9504663a9c5d680e91fe634446618e911c66007c0178e4fa60616bc8d987090d8a3a6412882991c9d1d263a48bad9fe6012c66247499d4e3a4c7548e9d21461d2475184571f0e2eb23a4cea921463a9c74985b3033a42b47488e3326121c443a485e50cfe38e2856c19d1cf1428e75386251fe12eb67488e331759357e6af8158a107116c840c44907de3a72684c4bd01d2018c189852a996b16d42d98e9f1a123aa2338c1e700ba19c48cf8221192e4152338c00b001a32d2307cea9018212a42558e9f1d4a14447518511240e428461e860f0ce22ecc611853717f541f683e80ed1bc941f611882490b823a7c75385af01a6030c01a845500e245243658ea101e61b1474b82cd04a238cc1f8848b08ed336e1e58cda99f705940b681631d190ad617982cd17ce33ec15a507988aa3a9a835c0f11d1d419e74c82891d21418e3c390630b663a9a831d30920c33e1c748505f802600540a9914719a1416e24584c6a0af1ccc39a90c1226a054c82ac01119a1413e0f182f70e95411e03e82fd233d40de0c38e98a0670bd417d8e97242a3a52816cc7d01d206745418a1f2142275c71c4fb583c23ed2809c5b51d4d403e0088274a00f0f5474c4ff383363a627f8ce971fcb0a6474c4813859a0c9a2f3c5b11d3a38cc22692531026179a7eec18d1a2d3f6e03e937c9f8f493c74a4fb58a2a3a327d2ce9d090f122c2434f9f80c603b46b64f938ace434a6a7c5b31b9e353a7c6c4b500d216cc9308e95046646cc699915f059a1b247488f3909163a7488d8de51f0f0a5c74c4f7b9d1a148c7524dcf800200346e74f719d1a49b49004f6f85123a62706cea308a23a9a486ce990e2f062c0c78de508a63a8a1d9c3b31d1e041c36043b383be07940f18ea51d3629240b2818b031e148c6f28ea31d3e114c1d991930d9a4c3a1d9d1651d2a292438b871f121a3a4c18a8289051a0e2c7488e97076608c416683950569243629191651d2a3a7c524818b1bca063c751845302ca01944868ea91ada336c1df83cb1d2e0cac31190b6921b24347068007221928c60c58e98914b16dc1f484a908811f3e1a380ed054915063e78541146215242a188a49d7717ec19d8eba9ed70f047c64f6995160eac53c4a7b951a0eac53d4f4f8a2e14343334f498a3a148411f4f4582aa0a92757cf9f1c4a05c47a246bd81b61af2755ceab05a20b347574eab9d560b3c7a74b4f969e248c08d8a169e83057c0d44f3d9c0234aa79dc1e102b13cd66f08dc70b6e352a797c51902d23372217c057085d3ca606a92a69b9701540a64d4f8606483a6a0cd410b6616d46e54d419a9e16c46a04f2780a237f2477c1f7074d20b6416893b023223ba292c52510bd3c8e08581be9e3b13b422588889717165c5c54f1b8416243a78bc02b08593c4626a905083a7021408d81d29d7f045475f4eb58bfe3ad2787c2b113d93c3616882cf1e2d3c1619d86389e071acc9644edb84920b9a73fcf9702da3d9a71ac1691e5137c62da8e7e9bdf3fc476d4deb9bde38d46f582cd1be138d616782d11c691f7e2c486790b961f7c9b34e4f859a3a5a719ce910b2e3a726f7cdef1c660b4c7274f018cf61a52404c5fd10113bfe015802906c13bc603c82ee9ddb097c4964edf8bf63da2104c41f0412267a76ac02909c6285650a856a93ff17fc21289fe9d93163412d899e9d77097c174411186a604441b44e87a3ba1d3a73cc0e91a2139c642388650236208a732d1530e7d398e039922314b9395e22c8db89c8f08bc17a8cd09c5f125c2134e19892e482a52fc66b0cd219bc52f811b12ad384e0f3822a9c2300942b54dd58c92193c2964dcd92a2046c5f44b359baa3734324864f166a0342707c22b19e5382633786690cda20143358999049a380e5f88eed18393806334866d0f992f8629e8be097372e6c7768b8a97c3150c5f04dff809633c26fec66b0cda33c26f4c5df18493756324864f03e607bc29649419282046447a4bd384362f4a6e6c6490c9e) (ReplayFast.packedGroup 6 0xecc752815b0f0e041c746834700421d140f091371d1d056e3988e9302ae3a7c0838e8d068e08840ad846d1d5216dc3388e9b06223a548d987110e6e4a744528ea121123a720adc7311d26055c74f81071d1a03d40548d091d2e0c34183815b1d523a5437b85b704a111b60838e8d068e03d418c83131d363a540f38dac84430ecc75281071d1a0d1c07a85671d4201fc51f846d1d520c6474d81e7044111b651f83b31d4a159c75085590e623a4c0ab8e9f020e3a341a385b70ce211b474d85eb06223a5251fc3b31d4a041c74680f50152342474b830d060e056c7548e950de21cec58547318e620c3c74a807d068e0c2474b8d09020e3a3402e83151d36079c8cf917501ea28fc747925b0ea62f1c1488de49617055c74f85590ace317c7504a3f8e620c2474b8d09020e3a3418a8e9b03ce0c3c74a807d01820ecc752834701ea496c0b28437036e4242398c3b31d4a1e1c0838e8d0042001489b84b11d1e03440f080ed1bca05b41d98ea502ae3a7c0838e8d068e03d492d873100fe113c7508e9d0ace42223c3c021000a034c59043b38f0e3a4c0838e8d03d2055c74f834714a23a5c74c8d0905220a2451f8de51d2200d403886d307662c2c39b85af26b128fe1488ea708aa37923c3c7871d522e9c74b8a3f06161aac74d4a3f82ae3a7c3c38ea90b6e28fc5c34787974e3a5c0838e8d03d20d1c07a830d0f0e0884531c029004e01f403f8e9514c63a825f3c5b70e892e9e6848b87820e3a340f481571d3e0d1c598d0130e89298e25c82c9037a11f23a2d15d0e8a110251fc1571d3e041c74680f50042001406980d1096212b47528e271d4128c6184828493531cd474943d9a1821b3c03943b3868e29b474a807d1615055e25781071d1a0d1c014801b000a11242d781571bca09e41d980ed1d1e330c0f0828302ca357c749415793523a5c01484e10892041c74680f5000a31f463d81570a223a940f4815b218228c40b2816d1d323a3c0789161099a131c1ec8d90946334242d7834718fa31ec4758e9302161d220abc9a91d2e342401484e1218e041c751852d24da055c86086cf1a6a3a9a0abc1071d1a03d4288926d02ad287e6e78c849353041c74680f5005226a4184830b060e3a4c74d8e95089216bc97e9147236526a600287549123294474947c5a32629723c3c021000a034c8ad47498b7a170c33343b3804203b4655434787660d1c75482f917590d1e25983b305e20084013800501a21d241648e9505e63a5c1a3907d20cd0d1e1a3861a8e930bc401083b30052006c0138c7d18f6235427082850e1316ec51f43b39d2600840a8c3031d5200142599032816b02d41d940599d2608bc74f80590e1a1c448608737095216dc0b28441087e004c38481511d491c260b28ce51d1a063470645b9861a456a17dc0db02f201ba15bc18922c1056617f82b682a33fc475381511d3e16e475485b10952018c25880ed000a034417882fb1d46287c13c8e8f1f6a0c7406f8159089a3a7424585151d423a341f687c5088116e603184b101da001406882fb1d4609e47478fb502a23a7c18b83131d263a542da91b30a2a16e217dc0ed0962054474f82791d1e018c0028ea708a203447f28e9701be05647cf831706263a6c7498e95078216d48d98c970e3e33ac5e241599d4e3a7c75485b11d2e018c076800501a20bc40ac8a6305160a0c74a82e71d220b344d441599d4e3a7c75485b1095209e47478e9701be3a4c2e48f87174e224414e81e103163a320a8cea702b2007c0768cc302a228c4746415182b20fbc74e85111d46115c076801f19860fec13c8e8f02a2069c14b8299071638cc2d48e9716620f0474d8f9f1d5209e474781e105220a5c7498e910f0e4d8a0acc4bb00c6001450681591d2603b45c3423d8f0e30620acc2791d1e12ec2918e8d03c228342d78063000a03b411e8ea901a2056418986f71d2a094689a91b2847b09e47478e8d03c2418a002c23d1d2e00147f28de4847b00146f28ea70e92094417d86251d521c2411e8e9305ea3a6411e8e93019a032c14b8e91045e33442d7861e8e1305940ef8e99031616e63c38e8c84a302fc11e8e9305ea3a9c0028de50196345c6618d111c66007400f802f1d2208bc2dc8cd10e121b1412882cb059a0b0c74a45b98b5e16d42dc47498c460bea2dcd08d1d3d0bee11e8e93000a37947c38e91045e09e474782fb0e3e319472742fb847a3a4c17a8c9704e909ee8608752800b3a9c00280db17cd001613d823d1d26077c0028e9f0b6a11545d383011c9d001611e8e93181e3a9413d81df19ce3a8403f8005196a0bec74d8e2d192e16e428c8e8c8b730c0413a801104410bee0f881fb1d1e05b4746400599ce3a8403f823d1d26303c752827b03be031463e8c7b0e923aa477e8ea31f1a4634640806d1d3a3a44017800507de425c33e850d0b5e16e43338c93261a235417d8e9725163a527c6c23d1d26017c0ef80cd017e1b2494c82f51d2e18cc2664efd847a3a4c6078ea508ba01d43668e2d1c9f07dc74d4ce787ee08f474980cd019631f463d9235218e16bc6738e9d006e116c03886c922be46cc74a90d309ba06ec6b7c2430591339e2458f3884f702b46078ea509463a8413d845b19cd09ee0568c0f1d4a129c74f827b0d92128c7508071006e339e74e848b14a5303e11e8e9303be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1960b2800701a601646f280650d9241e403a406582ca3a5c00380d300b237948a98e990e2e0a2452e8e911d42320439885af17463e92007c4a722a6001c06980591bca016c220800f01e21d143a5400780ca001c74f806900e6019c74982f500b23794684805b000a12bc05a8ea701a20c4c74a807d030e467c7ed86cd0b5e446c84b8e9c830f02d40038e9f00d212bc00280d10632061a05acea7016a3a8403f8ea9000e3a7c257806500e6019c74982f500b2379468480050b661c8c64281879d36079c0f58f7a816b001c74f92350b5e019c0038e9f00e63aa405a8e9b00ca3a4c17a80591bca34243388e8d0a32148c7518ea503d63a9c22e8d4e816b001c74f84af00ca01646f280050e463a9a032c0071d3e01a403980671d260bd402c8de51a12001424f8065016a10ec9368e9b24c23a540c3823d1d52425c74e803700da1b24753915f0b6646ca11ec005000e3a7c03481871d521294750860f22f5061e0c38ea500e6019c74982f51a1201646f28065016a10ec74d80071d3e01a46b6418780e6019c74982f51a1201646f28065016a10ec74d80071d3e01a400284ab09463aa4750831922f502d624f80071d3e01a40028c131d5202d475284a31d4245ec91a8615099902d600388a480cb00840028163016e001c74f80591bca01cc68481650a32148c7518ea509563aa4753845d0dbe16e474d86ff1d32061c1a38e8e800f019405b800680cb01646f280731a12019c74982f52026118c7534007816a019411e84a1094e3a840038ea4847b01cc0338e9305ea34245984007896201646f2800522f6001c227823c800f01cc0338e9305ea01646f28d0910163aa475383130b6a3a548d9871122be1cdc364843d000e281a05ac43300e6019c74982f500b237946848e8d1d3202d42d783091d523a9c22a8463094e3a940ab830b1d3635b41e69345265a2032185cc190e1a457c86086c925fa000c503430980e6019c74982f51a120c2205ac07300ce3a4c17a8d09016a3aa4184c4a917cd02d6746807300ce3a4c17a80591bca001475384b30b6a11543b68b3918ea31c47508ea502ae02d474a91b322be1b2488d823da0b63a7205ac7d11841019e033830f1d2a0c5c75480731a1201646f28ea70c4a3dbc7488d05047a17ac38f8ea10d9a121c88d8e9c80cf019c002917b1d420c2405a8e9e8613019c0028caa816b019c00280b516423a9205ac0671d4e12840398d0900b2379400280d109663aa42d882f918ea02d474c42798596133a11ec2f3102502d605a81e91d1901ce0398e96845f122c264407380e63a9a055ccfb1d1d01ce4488073000a16cc2da8ea91d3e0c342e7407380b23794039806500ce01a40558e931d3e115474c82931d2208bc01a80710d92454c8af8cd1017210fa039c2791d5201646f280050bce01cc74985c906060f5490880d11d2a08f4185807d23663a6c64b915f0d920c4403a816506123a3493681e71826287a188c0591bca11747518511182638b475240738bce09e475480591bca008400291fd088e3a7c22a84ad1d420fb423687370da60a1c74880350d8e01cc18880aa8bcf179c44846c780b2379422a8035093e49a22f3c2791d5201646f2800506060f5490880d11d2a08f48d9915f0d92179c74f84a908c5179e02c8de5210601646f28071006e42021eac30300b2379400280cf093e0f5423187551d3d118e22a86c687ab01646f283d501550c460b2816284f30014110427785f2467a02ccff11f0e09dc754806301da001402c84af01a23a444d48ea70c4a0bc468482791d1e16cc1178cd11a66325c166871f1d2a31941888e9a84ef018c076800500b212bc0688d09063a09e4747831706260c647498e951d360f047c38e910dba09dc231405981da09e47478063000a3a7c51f80591d5212cc068831706260c647498e951d3646cc64b871f163e418202cce9f1d4e18947c38e910bce345c39a8058947f03b47538063000a16d42d88e931d520c5c8ad48a58a223a7a3c3d16507b91d160f28e8e8e631b2464487311d360a2474886d10e4229b474a80f1163e3a3a398c0c105123a440698005050a29b411682b51d2916e66848021000a1b3403a816502c649b221dce8d03ce3dc21eac0db07aa3a3a055c7311d1a342474b800500d608f43aa8e9f08aa02b405480ab0b723a9461380671d2616d482f9057087516e63988e8d1a123a5c002806b047a1d5474f8455015a1d142dc843f00ce16d4749474588aa1ccc39b90c10da6339400180728e63036c7478d091d2e00140b2900722c108f66f280db1d1e08f41ead037061300840028162847b036c7478d091d2e00147468e9907aa08f40b29160847b342474b83091d260c2c74d830d1d5216cc054823c8b7300140698d091d2e16e4754875501a23a7c256846d07da3a82236c45524a50ece0f29298868f15dc1e08210844303cc2dc41579d1e37940b6822102ae3a5c74c834719b63a6a1a3c0ad016e019c128cca51d2508860028221061a309a0abc06702ad088674b8e8f1bca1d44749822118fa31ec30c8ea109423a7c2e08f490509088618b81578ea23a4a010c1571d3e00840adc4a709423a9430c8ea08043041c746834701ea008400283b31d4a056c1108ea914c612fc06880f11a6203b47478e971bca05b43de422182ae3a7c3988e930b6e) (ReplayFast.packedGroup 6 0x27362fd89cc8877076c21d443d83aa10f2605c1f522313016329865b0116172c25e869921a6301c01f4b0581ce3862470c06311c108de11b8b04856703dc1594b2d89ba2cb2493d0f3124d270e2fd89c292e30fdc4b84bf58bfe40d25f3c4af19a92f1e7a282a29783038c9054bb589aa43942b581c08ec7038c3b14bad80a643b25d3c21707b92e1e0ca8e2096d345d464b900f20f508be256822e967b012c68b8bc1092e46ac131842b084e0fcc8d14b3983ee49821e8c3d10d4d2cc62b390b896430c4c8ca4b1f81b249440434b19827e04b42694b0b8276055a120c54f0e7a0902531c3b5203d29462fd919c922f245c0414a418bfa107c3db933b0cc2163428387791d1128fe1a1821d07c91f9e3f389b0947b19ac9604a1f846e453a503c67926ce0a2498849b98d66263a4d4c601233925b62c4899e927f19e41a449338c16189a48bc60125ed2436335933691e712cc010430b84b20c2a46cc41f1d0122a62ff83371e65084635b8210914b1d1453683a69123015c78b8272839b046c0e6485590aa30dc3068c3890ab18243058c34905b39fc72f481380f6016c06a9360901b19f4297480b8b220b223f3c4b31092475407880208e1b1c347558eac81df03bc11447d18a5e03fc3b447938aa61a523aacf851ea605b471f4745862a0a123a0c1f707751cfe14386388e7b1354903850100aa10ac01483ef0a522fd4297455d8aba166a39ac40f09ed1cc619a8b488e4712fc30e4717822a046448b47118d663c12034c06913711c360408eab1e9a0b4c7ad46df803a009c0a346dd804e00ac5b4880908591b4609e812b09a51b1e02a8d768d7b20b435e81170236215235ec8a9022a28f221cc54b0e7e1d048a986ff087202dc056820e8c1f129c2bb84391cca152a2f3d13d14b9173e0828c0a8b731acc1204527847e00b2278c5fb1631118e08081c0887f013459e443d820207b40e0443b81c60f5602680a0871319bc4cd8a190ccd001600288d9071217842ed8c2887132364618859511b20e221a3c02b058d0c460cb8e20861f0e14496430b997e16a2184c5fb04c23a1215ac5a90cc60dea13dc4210a0d09de2c7879284eb1804177426b8052007c0a2425184a2045c08c88f284a324fc08a8a40847b12b4892400d801a3b5c76082cd1da108d635183de84230cfc1ef418781e642820adcc051d5d055e2a8920682a31adc95540bd8806117c4d640b985de100c27840b584d6050c1bd40ab805a41dc42740738c02020a033c6a300cb485c24e40598d364672010c31924b9005606f8276801f1d5c8a38c18801b00347f782d11f71003616982cf1f6d001e1868633069500163f38e070ff62ed2001c5411e5500060068e9314a20034749800f1d1a01646f280051d1e05b400080b9000e034c74b82f300063a5474f8ea714da1cf42d78ea1221e3e92006c001000e02f40a8400581e2001a001c00105e63a5417c8ea905ea31047494001800e03c40008059001a3a84747815b1d3e003c7468de5000a3a4c00186c922ce457c91a85af20aa1d4a006c00f1d1a016425284a30019000e74780051d26003c74680591bca05b4003800102b63a7c069806d00ca000c74e90970b5e09ec4754005a0ce003c74680591bca05b40338e97000e034c060800519021b243688c890e42005474a8b1f00423a6a00ac6d10e42019c74b800102b63a7c00380d318823aa47538625126631941df801480cf03cc003400d9d52055c7524001801a003c746800700b23794000816d1d323a3c1e68586805f0d5c1bd4001830e0002010c2310569000600680011d2601cc0338e97000e034c02c8de500b6458c0178037006a008474e407380fa3a541d191c08003003c746800700b23794000816d20d50006006800f1d1a01646f28073077e000436780b50e023a3c0f081d10d79000600380d300b237940368187000202aa05ac3cd1d3101ce006800f1d1a001c03980b50155061e003800f1d1a02d60f0906a815702ac74b800f1d1a01644b68de48157003474c83cb00ce01ce03e8fc680cf003c746800701de3a3c0f080d300b2379402d9380801b003c746800701a601646f28e9b03ce003474b80ef1d1e05b41288bad001b001c06980591bca016c0078e8d1d36079c006919f192e45d40338e9304ea004497e4067801e3a3474d81e700b2379402d800701a600343a586c900ca3a74033802f006a00867488235000e030405e80591bca008414285af005a284c1f78ea11d3e31d47534067801e3a3474d81e700b2379402d800701a60034010800500ce458a032c0591bca00dc039400d800200340328e9100e61b248af82751ede3a4a039c00701a601646f28021000a01b4033c0f101550196003906b00b23794005800f1d1a001c069816d26f5003e00380f3001e3a7c28c8ea300b23794032845d1d4d01960078e9f0a3201646f28e970b721bfc0078e9f0a463a9428c8ea31d2e01646f2800701a603c4747817903ca15dc10883bf078200562c38e9a801f3a5c0328e9305ea019c364915322be003c8098cd1002a10f2007c0670d923a5c0328e9305ea01646f284531d46404c28a800f1d49019e02c8de5000e034c010800502c60594486807480cb00840028163000e030402c800518fa31ec0328e9f0a32147c2938523047e3a946f68ea90d5603c474d8d250359)) (q (ReplayFast.packedGroup 6 0x16942c68c7891f3162c47c505184fa0a7a826c3450d6e23cc1f2504989aa14ca6d5c6b7046a18e219ac6b7066a36ac0684a2380a2077205dc0bb144540de6588124a06b0afc17450338cc2163c2818ff182863fc2816d02d0a06140420c8c78a05b136476a8c790842142280fc11504063c2a809c9a303b9403e33085bd0a6532c66588502a00f345c14f5003975a141a58ac05716293fbe26b8fee9fe707fc0684ff1825e04927f7c66d0d322efc6914fd986fe292c1ab90d104ae0994337869b0b9e3f9432386d1025e049c7ec4fe58b9e41427edc4df0c8d3f661ab90d106fe3f1e1328a4b1f7304040a34fb7812e10aa7dac38b0aad3e9612f80829f3f272c5514f8da43217e466a49cb9d4e272c54d8a6f1f3e2a648ef854710c239d44f5838b0fce3e327cfc7cd23bd272e4e589bd11f62a048718a989397272c8ef8ec19532151c7cf49cb9d4e272c76091de939729bc54089cb15323c6c7cfd0e510c1272e4e591de9d4f2a8c2eec5dd076d0cf61bf8c19259e097c19b8ea7027a0a94351833d198517762ee8a9a937b26f45404f8d9aba25da7c4c38b0fcd3e1e52880829ef70e2c8c14f7589aa191a7b8ced50a050ce6196833901a13dbe060831719860a7a7afca4507c53d167a288609e9b05045254f4b88de28e27a4c3571d253d168e28a989e772f3c21542478502091a799c2a11e460a72795c2a1053a012c791c0eb19853c5e05f91a885c701e4171829e8dbf1b7c1bd435586860d5261cc33b1d1d1e8e3d18c389c6b1e8c71a47e18f461f82295c7a30a5539963d18e6489cb1e8c272402d8f4600b2716c7a31c59207e3d1881e975b1e8c5d648518f462142682c7a31a0931e63d18c7896331e8c58c48f38f4623ca59cc7a3167129063d18a408fcf1e8c3f3427d8f4609f236ec7a30db9173e3d185ce89a71e8c26946478f46191a368c7a30da10e263d183888e631e8c3984f118f4645ea5a2c7a3168908863d1822080431e8c01040ab8f4602aa65fc7a3197d3c363d18f7486ab1e8c1aa4db18f4636c2610c7a318410de63d1837896fb1e8c5be4b2d8f462cb24d3c7a3134d291e3d18a4694271e8c50942718f4609c2463c7a3118d266e3d1899a92cb1e8c4b248938f46224a46ac7a311a91f763d187dc90131e8c40447678f461d9a782c7a324213bf63d192609c0b1e8c7024eed8f4646e26b6c7a31ad9365e3d18d96866b1e8c19a4edb8f46421276bc7a3210d03463d180d09dab1e8c83b48878822221a768c357070a48e2597c7a324822cbc4d64ec186ca1502757c2a723113ab6126855c9d4f0dfc19b825f1d4d3aae337907e9d53180404e82ec8bbb2a842ee8aa28e2317ec3884ea7a59e0a9486283e49753029496b804d0a0d031e5c880c717513a96103888c9d4715449104ea1824e05d63d1817486171e8c1854e9f9646077274ec4190a01268e3d1813d13453a6e1f484149d3317e48ce41518bf2054274bc1410a0d3a562ff919c9d27097c8d64e91823230aa0d2c55103493a3e04e8274815302a40374e8d8282141c744c66506ed3a162fb909a8c0f181c31342c18cce0e941604e758aa239d26f4cde9174139fe42a904c9ceb04ec91b86650a05399626091769cbf413482485eb1ffd207e335869b103e3dd261cc66d020613f45d64a01964e177c57f4905920a30bc5008c388a4f1a841f2406387de423468b804b0516018c22383ef1cbe170c6fe84d50aa23994094852722d632ca732d2071cbf10b42148e4f8bfa4d9a71ad0770a0d38ce208848889530184254919a9c5b31e42824e2789da010420b4e199ece0f047af44e58d32199c016c4e509c600b2706cfb11f5e16dc7c44b6988ca0bdc5b4871e9c0f38d472f4de5897211da5e6d0b110712ee60fb83a11e452e065c08bb9081e2f326e7c0dd2632446a538c0bf14e136b601291bc934b417480185eb20b123e647c90b08a7314f429c89a49b2313742964b3f800a40e242cd03f167e3f52418c2511062046c42c4d259e1a000263dc06f1a4a1b22062cf2318f60314620899a9aef00cc06d817300d9357e03e82f3233d28e607984cc943730a49098a5c90a3199426c84db112646b2426c1f9096e43fc01491fe9097027430088068efb212c50d877d1471212e42588510a6e213250dc5450a76286a6a7c0811db534d63b8917f234934ce12182e69a6312cc2664d25a2ce1d5a684c26306762f7c58282ee91f3283499648f791f223da682c25504c200b247cc3ab11f1250611f83610e91216e42d8941022e0454521485b915e20cc08d885a93cf0eac4f34cfb8cc620e23a6cfd90e9a3ffa675c6090bdd339e205853709ee15fc0e5848899b70d3c95f4cd19e26271c7a54b6b983e29f46114b1b96d63c6c58d4cb597b2141a655ca35022a24da652c30105fa3efa441c8bb1106081c4184c97984a39d44b04c9384c62f7a642c3ab2309320632c86510cbe19946b74c7d8cc6196432f8665048647048a785c698f7042c0e24c79825204e401648f381e223ca63ac16f1e7531c60f091f498bf19b47884c4188e63b52192c0d9064901d606e8074986f07cc1144b618bee2d82515c69b145530a6250934089e31adc278478187221e0213bc67d04ed309e0cb8c78800f03cc00342b783de0ada60cc3851dd92f7606a8bdc98270cfc5ce4b7b8cfa2dea607c16b1561) (q (ReplayFast.packedGroup 6 0x176a13dc3591fe209ec4cd49079f8e2bca45dc0b5076d228e1c2899b114522e61bf866509b613640ba48b38506084c3918f7691472df401381748fd7163c57c42e185c249123a0c3851d42292a37ac2652525091e1238ed48dbf043c90f4247857e091a368c4b30c391ac63688fe48d0b025c1844675868a0a941518155062e0c546d545478bae099412b85468c63137c3b445db8cca0d6c3b445d786ea0df409e899a8ba7268c1bd45479346266c1bb44e9818202fc061821d077a1cc2242c74106f30d5c5799195074d08ce06582c3046509861ac86de84670ec46d740b5816a08cc13040b5816a08cc2f185db15c508ce05a8233090a0de42a385f71e6e099c55386610b162a7433a909b09d23fc445944e98b16198c3e5837a86f308cc2a384e9090a02d433f8a9d0cea099c553866306f1151e2a38485846612143f585f704ce269c5538663114515262fd8ebb04be0cec53682ef053e0a741c28078890b121411987eb04ce17dc96e905889d317e420f921d17be04bc8014485816a12142ed8abb120e2ab46738ad086f30de485644858bf21fac2ed8233016a19fc3e68abb2122426a119c4850466098605a82608467121405a867f046600642744547816a13a62a48a9c846713a413684e9090a22ec11944e9890a13a42e986310cea25dc47d85f71e6e12145498a9f04661edc54c86850a6a151c4308c791d4638b42eb8a9689d3174c318867509d1174e31885d3090a2a6a318c485016a2a722ebc46108063532242c0b5090a176c4fb44858bb6178c05a8ae30466121405a86f50bee290431887b70bb63cdc092812d036e38d42018ae1155a22e45634485890a09b43f544858fd608cc05a848489d313a411944858bee1edc2ed890715a22b844c185430d623cdc75f812510da04a482a8aad010a4934242840308c2487c56342198bfe08622a4c5d3153509b62fd8d0884333a3c17780970431098654e85d7154108ce33f87cd046602d47778a9c846702d42ed89e10bb602d411989f70bb6178c05a8abb15c641d457e824908062f7a119c5db0bc22b6205ac2610a92428c119867f04da272c1ab80b50d36097c96e8a7884c308cc851854913a62a2c5e48a4f049209541308ed5153623344f54a4f8466428c2a489d316262a2c5e4867f0bba0cec2fd82ef21ca293a545c2330cfe15244e5858919c209245454b13a146274c2a48233162619b433f8b410bba2f262ff895d0c621edc5234b138a9208cc33f87d71395274e2a487d713a5226e44d8980951727ac3968a6e93a7428c1198549117719fc2ee89cb11f62a6445d8a81040e15f42b6856f1b5a2a5a45dc4f113622a5c3028cb88a9308cc2a488bb214643945408ec11e89152685182330cfe15242ee89d3117608cc4f58977153e020c51d8a6e9177428c119867f0a9217741ff8a9f12ee23ec5498085090a49342308403152e487c08781d08a9319fc2a480190466428c1ff8e81080625dc47d924d1525152611990a30a92477a41ec35718be164481945498cfe272c54d89771532151c26a886121c2237c4f543ff8b120ffa119c7eb0fae1fac851858907fe08cc2f191df08ae15242a1883d11752596133896520c50c3e133830e93a7418c3e99101083a0d647f8483d93a62f24872924d129d08ce41e87d70465226e07382ea846720f4119825f107a08cc85192dd11361a6c1ab80b514f319b47ba489b907a08cc2fd833b1d76423417791c100f20a7a119c89b107a08cc8518a79107a428c34d85fb26dd29e633e8a7904c2095426a869b067619b433f82771a0a3c3445b8393151610ac08085069517421433e84c31cca0e7c0b081f9201d29e619d85fb0cfe0ba417782bf149e43942a889cd0ede1cf41524a4f872601e4152489b8bc220f4119833b0bf6428c33f889b049229e42a18a4f0e5a2c4a53cc67f2146226c12a83b51ed229e42a8901d05122dec63c9206939b154481648b798f2055a44dc2e923820a7414f83930e0f06840ca9206846720f435b90a30cda256441e87e71362428c44d82890c2613c45bd847d04661bd645b91de846720f43f389b10c2a0a24309833f0d6e428c1df85fb04aa0a5c13082c905d6039c05083351d321c1c01f8c5b0dea1c3c1198ca91915226e4d886131826273407384c7145a026c8e08e7a907b1fac7408403214616241ff867f00322a2c8ef85490a8620f444d924d12052a2e3f590a317e613542a885030bee1edc094907694f32a2c567886b1e3629e23f5c5e10fd62b3a45bc5430a92178487288b6a15b15043424e4f84ce393a851d1df0cfe1f32848c40315f94236337825f1da20e1475d8c7d06e9421e449802ea10b0304141839ea1070e14337869b06ae2bcc525825704ca049c2698fe4a103134c2e3507f8c26111c2e4507d883a1fa282fc66b0b42417a83dc0c3069541e620d838e9ffb040c0a34fed809e014c0ee4f6b9ffa3dac7f648098bfa2022831c26720c500b6016856aa0ef09a412c8124a0d74d9c79b82690249419e0828b0ca0c716a415a858b0b1a3fc2698d0b71a61400e3db866b0b4a198432d8655200502ee05d803ea0c314b40ff880093c314f44f0505f89f2199a67fc1f719fd30366068024a0b7294c8784e2d8f6e1694330858d1c5941662d685a7084a32fa82bc6b7147920262d6841b101141563db841f243a) (ReplayFast.packedGroup 6 0xd5c1ad8659024e0dfc198834304ca4b1410f821b0346057c0ee80d105c24bec0e3427b824e0dfc0a08e8d1e9a0ddc4f088b908560fc4198834306b60b845968e9e84670d141bf812706ea19644b4892d06fa04ac962821f8cb219947a2887a82eb276c2ef89e482a3280458e412786fe1c2c1bf92cb043e05440938175043e08cc13d83788b7b48d425790971d42133435180e709390de691a837f2122099c12f825704ca33c40338e8284f7049c1bf844504f60df41bb835b112509ee093823306fe19bc152805306e2095c83385bd054508ce7a28127843e05d409386b70bf22d1c1bf835f1b4e07c413d8a4b06ee199432c835b10f608cc842427b911a130485e42339d2e15d2093c175024e087c1bf827b06ee0dd4880805304ae00142f988a30d8e08cc1518bc7114a1d140678c4107ba42f4842423386fe09ec1ba837700a6440400285f31146095c2e7923906620d0c37a837904664bec46346f586860cc432a800506fe3e7c9458a7119323c4420084031dde043c29a8681139e3f92363c37f043e05d4093827b06ea0ddc0299101000a17cc45182570b9e48e433786c7211a4bfc03381871d0517ce2ab8541207109ee1bf86650cb20d6c1ab835910f61bd44518c410be60a8c5e387450196033c13d45f38cb219942f98267000a0dfc0c38c990a5214d4340876590aa40fa2f9c37f1e964242093c37f024e0d7c1a28da71fb207c48a082a284f70f742ba9084824f05d41bf827b04ae099409383771a6217ca093c67d0cde0dc42e78647024e155c3e8427b9fb219f41bf837d06ea19941ad876510f6423413d83310e4617ca13dc29b07ba0a0c600417584f6087c26a8e7506fe19bc0ba8d090a2e38e409789c31d122eb41b88dd29d1339d41bf837506b23a247a5c3312149270e22290a284f7087c0a88e7506fe05d46848e39025e270c13d825711263a24198834314e242840b18f112092195457c427b86fe05d468484d51cea0dd4331835904f610047a58e88938739d410f837f02ea34240a884d51fb2428c75f840108de28e44e18f86843f087c2625055941a112482a852ca11b423429950a586ea0a841ac8284a1473afc62f835b06b2269a848c37f05491d968538764a11b060c294421f868a087a842c88d06ee199432c91b4911b05f48538530843f1adc1bf83e5111a0f7c10f8e9719a9087e35b83e5043e292c0c9817d20f3355483ac97f0a61223635b837f07be0f940f88f75111a0ef23b0c17d0ec2058a446c37f1fb219d2445c88b0ade2232377c1e122521bba786d16d0a82262204cc099005211ea783d3470aae272c1bd4e1f89fe1f62668ccd102e605b478346e78dce387c8a68f0ca0cf239c7ed8124824303dc090822aa0ab0334685504f805210b27c6ce791f1940d60d380789c372bcc1de48b9828222e22d4ca3105490ad62d482b50b1a162c4d14bd382662f4a479c3e511e60f7a4e3cda30549118e4e38e1a846708cc2314eef9dde40e2819c6a3224e08d2744c2a3178e1d14744500f921639ac56b4f8391a2177c4624e899eea0f7240acf83102935ce4cd8d729c9b3a2428241719fa205c47a94e459c8a16cc2da902e9c8b3f342d88fd69be337c472285b11c993e36862837c9cdb0154216438187021adc14a8e6d07ca0f7c525821711e63e3406783bc9be316cc6f850039f663b0c1688fbe9f0f3e1c1ee4fe589ee2fea7e3c029003e051a7bac0c11ee93e1e74b8a71220a13327bac0cb04453d462fe841b244d3d162578a389e63270497989da9e3700cc01880009d070a8c3a283de9cab3a0c72a85eb1d153c3670f934e9ddf4d7c7334ec99a22330c0a1837c9a1313fc45cc4191a1105d645c85010a061064097827b02e93b0620f84c489f719bc1ab8a4b09f63afe331858f0b2235ce7f8837693bf35cc4ef4eb1953a174454d4ea385622702750ca3905560f9274bc0cf225539ee1ba837700a64292736c1912559270e86482aa89f713ec3334641881e166627786410b31250e1e087571ea10826104841f0bfa250c403804f1c6a3b2490b43419d1e3aa41838d6e81430d0405089c29c8715446df4bc1978206b26bfceed1afe0342716ccbf176d10962128cbf154d36be20f921e9b5700ac19d8d050bf640d26cfc9a11db62022684c27b06ed339e2c48c5e9903080c49048ad888a21ee2ab876890633a3420e8270904b42e40124717904a1c5c43d43418bf603041a08c8105d109464188251115932e604880d09917214474b4c7d84923caa4a7c41f18ad2486490820b129d246e48d8eb11c862d7213dc66504f51d061ab874091f3162447c45dd8cfe177263cc69b1f0d30de32a900e9827194463e4bc989fa419a59ac6b51b3d26ee0788c369343162c83c484f89b2213a120c67b0481266620584828dbb007436e497181be413a338c3010ce125260788b348a7314e44cc45d78cf625c2138c2710bad246e48d882b0416252229cc9a10a72150c4dd4b138c0202547364a79828629e257ec8ef1e612b86300825f259e48e41ac8ad11b0a026c556c2ef155a0bb2568cea91d1e2ab619682c8939719941b789ca9133103c2068898951709949484a4f94ae0a7241ec69b1079290612b826506e63dc2034c66f00d2191a4f0c26500aa0df24e9c6651397213c13d49a79fe2224c1be4631805211143184983888a)))) (q (q (ReplayFast.packedGroup 6 0x19c32a867b15f2100c3e688bb09ee2b0209bc077014203143a080291da20124239848501960702033ca4b0056173c1ab869b0cde4bfc66f908d00ce121406086a70bf2428203bc1370142292c062817f00ee065c83c4137814203143a0802b06ae131484188a500923b441518333090902860628137247219643c98137259e031412f923906b219643328a8b01421a5432f833b1d764704164829b0196065c0bf88008cbf04dc91c865f0142012435c8eaa8e6b001473f46f59ed216f43cc87348143031409b825f24720d6454580a1098917ce2f986f517e120b645d8ade8fa722ec42a88fd22060dd23ccc8fd0a7a16f23b4c59f24f224122deca85075629ca09bc1370b7a3c023b0c2a514620a822dec1370aa603121bac8bb15c904de09b8267049216f47cf88bb06e91a566208b7c86eb2ba456f8ec51581087e4aa9279186904de1ba8663069a0df408780490b7a04dc5538f9f117623f410f8ae90d2a1f3439a46f58816103c5e845f3881a103c5de413786ea0d641a680c506fa04dc2de88bb0be613147a88b7c8be7012447e85f28d2b2c7495089da843f087c4e045f39f3e2bac5748adf0bbe3cc4979821e8b7b2c2c0624593919e21d44689243108911be102820316c90f1e7ff900d059e3b92198c8bd040e2212095c12b1f05087e5fd92a1161107160f78760828f22ec47e412b8bc6178446140c9889e3e6a062c0c504be04ac91c865f0cca0d5c32c80c9112a2b84262412b818a48e432f825f0cca0d5c32c80c906b24b3c0a18ff102560d641988659130504ae06292390cbe097c33283570cb2032444a854f2472197c02486b91d561312062c12b120e04ac062814706ee19640248695117607120a3ce21009222ec0a38705038b15041da88fd2039051e02483b51176089433781c502b6149443986e3171a313c10f8265028e164c33d8102843f0dd46c286650cb20d6c00f846e818b04ac1e3837d06ee0994062821e8b73190495d88aa878f0c4409583c704ca3ee21e3c3810aae071433d83750cca0f1c2998f4505490f1e0c382a4843f0e0426241c5809239ec6858371067a0a92095c04911760894095821f149612140878a4901823b240e2870502b620cc45e87c1110907160248357090a2bcc0608ec90666095c0e288a50545087e10f83c706fa0ddc72682650cca19641ad879913350f1e0a1812f0256087c3828049044a38840e183c704ae224c76a8e9d0b7213ea1e3ce21078d16e6529816302b513ee45d8872843f0124095822509f6095c1328d730052087c1bb884f069a196487785b914a6058c0938aa88b7322ec292884510ea4a84467421f89f60dc412b82651ae6099c0958049044a19bc71081c31b4617cc2de8029076a22ec2dc8fdb043e20b44228875118a233c46582b1116117ce01481631fb6032c5e3421f8a4a0d0c10f44fb8256049c1ba865f078f19bc4e3412b809204ac24281cf818247b20e2c69b0cfa13ea095c12b024f03b4093412b8256095c1328d73038a00a412b82651daa012411286f502b617cc33d83c6838b04ac12b82651ae600a476a81cf038a487c5098a14839f0124095826704ae09943b481cf0cfa1f4a0e7c12b06e20124133825704ca1da476a81cf0fa7153c11283c7000a087a0e7c66f1d7e073a3b4cd730deb00a4538816282570dd496e86650cb20d644d3812b0be71e6428043c78a4a22ec422883311a222f44428207078d04ae1ba835925ba269c1be81430256049c85b835904ee17ca363cea510ed17ce06082851e6504ae1ba835925ba04ac4d345bd8a9e3e7a095c37d06ea0a9433284ff0cc604aa2d4c0cf20f504ae2628f45025628e2237c769141a2dd2064c66f024e01e407580c101910e06781855686ff19ec3e8435f937a40721a1ca7b0baa3da219ec0cb017e0d2a198c5a91e650b866fc8315223d076e0ed849c84f72b045bf8acc84e322cc13b4233986e419a10fce671f4205b47b641cf8e16199a095c46f0801049e6888cc3008e0df2024c37f009103266b782e68093049c0248127019204ac10d8a37125a0a547c3412b8a8e007c0648f8d1986030405f834307ba386c7d283bc824f0d7c06490c51f1a0e041be40498192049c14a80490256292c1bb86650cb231247c390ab215214ba095c0c91c4201dc0cb817f18924284298412786ea03241be804713360d6432c8665218a2bcc093829d07ba1d1418a8df9077a11146ac412786ea03241be804701d6330c0cb817f21422dd2064c37f024e04ac32f80c906ee050496585571e1904ae095833d024d04ae093837f0256073c9658018839f04ac0e7812b171a049c095821f03aa1f4a10fc37f1f0e049c1bf812b04e2007c0148ed71b3e087c099892d05c2077210fc12706fe20c409e833104ce429209ec0290cfa22b2095c12706fe04ac09e86b707be0f9410e80831d2e008498f8638827b049c041812706fe04f41bb814102564b2c7c382ab188a12bc446413d8256049c1bf8357027a086c099892d17a6068c1ee81dd02be145402783bd1336264406090cd08e6028a09ec35906b61964332812706fe04f4965887b098a12bc2de84cd055611140739012827b049c1bf8e8d11721312095c345046609ec10f812706fe0ddc09e812b019219bc2a38fdb259615042ab8b3e843f08cc13d821e86f3381c7b3421f86e2) (q (ReplayFast.packedGroup 6 0x99c01788bb00ce0e141c380a100aa3ee420e92dd06ee0a6c1ac890a85370afc1ad40a180d2418c03380a106ae01a4133838504c22294033838500d2099c130802f06ae012484d85ff1f72011c14d40a180d2099c017835700ce0e140248e4f0b12227c3eb87d9061e4b74050883886f7012445d8067070e2a421adc25f005e0d5c0248afd01820cb423382e703b20f521acc873130e080c72c434784fe2bf2198c8bb15210a6e14f869705360e9a050c0a10426302439191bd03810c3e14184cf15f90b8e09b88c48537161c6ef4127819e049c492427b85020a7a138c70d02d237aa114cf731ef2113c70e4175918a103c457406980ce0e1c024806902ea0a5c0a1829a82eb019c1c3806900920a6c03383870cde012435c8175122e13120bac04900ce0e141c38069000a292445d8225011621547d88e8b1efa05b40a8c331106501a60338385009201a414b829102a201e45c3837b19f607741098bb082a301240338387070a01a414b82910286054496e8b8706f619941ac8b7b024a012c2834151844a3e7c1da85410aae09ec7d3904b12360d1c2424143970e00ba034c067070e012435c83850cde0c3c20083b51f3e050c0a08c8b10a245b4524867d117623f437186a702a22f6469b86031d26304c03481dd25a223b40f6833880d3097c0338385012e0b8c092806904e10546337838700921ae437186a7070a19f44288c8b028216bc3bc8f0713a63aac248849b0ece0a4c14483e103ba06bc11490b70b260d6c482815102ea0ac47908f5d02d239421adce5f06b50dbe66884631c150d1e09585e30bc22c6c60d414380ce0e1c1c2830f0802050c45d834706de14d47cf937907f2403c09544858bbe325a1a3c049076a019c1c388bb11fa1b8c7cf8c5f0b0216442c78ff106f6092441683470b35050e26280490802019c1c3830f1482050a200c30f08023d24041440186ae1a6c1878067070e01241c284010a6a317c2c8858f11763fc40178249090a4de42018768890b246c2bf8c1c880320f418743779fe2421a187c067070e01241c28377076a3e7c45d8adf11fa2bac2ef830e86ef019c1c38385098a012435c866f122e0ddc1b98249044a155c2a088bb14923a9c478812b0b7223121bbc067070e012435c83850a82155c262866f122e0d5c4c4802f1f8e0ddc5248ea70dce3d1453884af053e431c3a48101038235a46c8414393960dec26a83b50cde0dbc0978143117623f4371864687f3100c1e3c8bb15be4bc4574437f8aaa1c121bec889110e223a1bbcfc71cd90d7e3e78cc28537022c45d83b505350d6e1e3874c84f723dc2de827b0de90d1e2f085df15d50d0e58e82b113b50916122849c861f155c2a0904a853723f439a427b822e149209ec13d1d3d032671280c91f3104f605180bf038d02860678c071ea9019e050835700ce48e40414127819e2f6a062c4df1f1d02860338547018a028491c8ebb18261522050c067018a049c00c8f9f014222ec09e840304ee2b7c9718ae4824f43bc09386590c8904f601582c7009222ec1da8e8d1d0a049c7cf88fd15be04f413b827b081e2b942ea9040824f1c148778127070109ee5fd860d17ed04f68219001081e0d7a062c0a100920ed403384c5117604f44d0829b080622e41f783f304f61cd41bb830f102a03142ef85d515c509ee53d8f6904f617544de430f86b62b7214dc0a1098a019c1a1813d00920ed44d0829b15ba0d6c810429b9d1a00ac14d834700920ed41be8815061e103c8208ffb0baa177c4ef8c3286fb01241bbc3b520410d0e0338e8d098a268409e8049137a3da42de8a7b081e0d0c97040c5902a0c3c2cf8641049214d4062435f97f63a8c584435b8c122b6a187cf811f150a6e12f8ad084f73da49708a7a827b028413b41278cb248ea062c37d125a0dfa050c049076a019c05080c5007e09ec2a3813d024d09ee0338547014211149808d54824f111404540c587ee151a050c049076a0284062803f024e04f62fc862f255504de27b84eb09dd049e0338127011619e404585470966163c49e412780920ed4062803f00ce028435c92ab0116049c24d8137247604cc33286590cc60d6c74f856b097e24f209bc067014222e42a383f30279049e03387eb0a8d031605080c5024e275c32990ee824f019c050854711760fc4746847308be09ea062c0670a8e11cc0148213038d02860628f03018a2e340508067024e151c3f5808a824f439c21340c38182030c30f40c580ce0314187923b0142049c33186650802151a093d0e5084d03160248067026e13148b685410032031421381270dcd0716186834a826f019c2a3813704be25a42ab4137826e00a403380490aae0504746885106ee071432c8533260207e48d4822903b904de26286050b1e04da0e2c1c502c63c5c0ee41378092019c45d88fd076a155c33e8019028225a42e58a4905160de4467884510ea3c3c46240a180ce02840998c190a8e007c25c922d19aa0772050c66f25f212e40338547014204dc329867d011618bc31686a6826f007c01584e508f1028632c80a10bb503161da835e81434be4033854707e23a341c0808b0cb218ea033c0a106ae1a6c33780c50e82019c6e983f9026e00a47688049090a032c0e085210ad501de5cd8be11c05019e05080c51516292c3a0813700ee043c86f8ed10092) (ReplayFast.packedGroup 6 0x446c7ea48a785960b3c1698fbf0e823eca2f3c1791f0a07540bc8f8502d638fc69c8d3b1e3205a47a982b70bce335415585f92399179e0b58e3f11463b0c01880d5095e12b47e68fcf1126179a32bce39020e195a0b5c1791f0a05944438d391a2e05ac18890a91a22006c4538e390caf195c32290a1099a29c426286b5095a245c86681c68caf0e0487786570a0d229e111822514e2245471c416b82ca05ac7108f18820b05240a281050a0105ae0b28fd102d629247a948a382f23e140eb81791f0a0594443822302f207b47c248859c0a0a8a2cdc0ff0b3505e64428f5302ce3c640bc8e3f110e05bc6138fd0910b0594524475580963ccc14a839e82f3080403581790eaa3f4428c806b040205e47e888850c063f340b98f190eaa03fc06d8165005e166c7e592d5006e44f46c140718da601c20bec17d1e3122762918f5291333f2c44bc45b1fa9225671f8fcd112711547ea488f88ba3f52446cf290ee20b2c1678fb316423efa443c0f312f1221628a875491070e8c7df487b8a2a3d4a133c267154d21de6678ccd0d4d02f62c280bc90eb171c2e584bd1c9113462688e8f143e4b62404c9a120ee202226dc4db110521460b482e2907b1fe453546f382ca0b8a377c6ef0de5178e41e809d0bfe098c4ae85e3036a2ab241ec41b0b162eda419c7231dbd1e5634d879521fd091e10383c9048e3f82172c2a705c920c639682490786352418e82a717391ffe15e82ea8be31ffc2f846db9176216a360c5290a62138436043219216046c56042a98db6128c03f80d713261b94106824b05520c8416a480789623fca2cdc4ff161909c627c842c824f09c42cd81269003007460147eb88661fac14782951c8a3ef47ea8a05207d1fae73485b11ccd1f6645d8aea8fa732fc1c740038aae000a3e7c0051e5916fe2df89728e631cc410e80d08f3313542a7867b08e2140c20e90550fa11e4e9408bae8ed30e343f3476793d609344bb426f84de096c092474d9e3601ba3a4c06100fe12848cf414b83ba04040a544db924208146408b6280cf4884281850909b6019a162c08305891d0604183e08cbf197c226845b1c551cd648687238cb633f2384c24d0e111c361da803e8e1300bc4fe46f5821e4dca371c2ef1b4628e2290c5210a3a08ea1b8c10324ce3b6c1b880c48d630e841b046958066452232fcfab08aa38a2077c0ef03b9196600d904e88eb4bfc23a464591da0aaa187c30f0381190659b892f112e407c513463b87c2293a30fc027003609ca301cfcd094e3f4a128c2510c161af22f9d1d123b60baa26fc4df15f247ec29945e392ba0494137880881df07b407744238bee3cdc21189a10249176e1398b93123d174e0978a788b9f022c42a90188b7f270408d88e28b73182450440bda5e202f42f74245848a13122cdc0011a4a0b4c78f459384d6213a2c8c34514c9163e3bc8a468b1b118c3f48421027e14220e2c0c30389160e6d5812482eb05d45d0454980a609ca011c2bf0045151e95d89f88a2718dc15244e589ca4902277d187077913ae25782aa86b70cdc1ad44e582022c3226ccc2113611346109822089733fb4139435b87160d6a24dc24d05a912462c18485849a166a237c89d114e102c447437d91320df2062c66901890c2e00e830a86ff0e441bf446389b23a72200c02f12810fe61868f6e873700bc69142c187360b021eac38b174d0e1e0ee810114890e1635b8c78805b284c016437b8262288a1bbc8f9154d0d6e10d83e4868f27fc83e4009866e0022075c0eb05dd0d0e5c18a9e85c73a1c6d0429b831e14ca133c6630b1616342e942658aa21422130c5fb1afd08266d7820884bf30744ab820716d9095e07984c680cf019c74f4247863a3902063c5f3018d08ce1a18c2e843f135465a41758baa307a0a1c5131e12388c0b48f42827b201c0269216824f349478a406780a204f2017c067070e22ec56b837b0092019c1c3802f117623f48748067070e0e1427d40a188de05d4105895080d32ddc4af87c1184500be0508069005e1522050c083005e0d5c03480670092050c05082670bee3cdc09340a180ce0e1c02488bb028600bc1c28a49046609241b9825704ca028471a8403154622ec10f8ade814308942a08557158223c405082e28467019c0248069028600bc1ab866f024e08cc14f869b1b4508ce5368346824f2294093830f20a1050e14b814282eb22142378922805f0d5c34d80690cde05d4119825f0d0a0a6c358802e8467020c0bac06906ae1a6c03383850cde05d4119825f067617ec177802f00f2013414f85bf0e1216ec1238ffc846701241ab806902ea185457e8067070a1a6c8ca82c321ba317c130417580d2019c1c2835714921a6c337817504be0cec2fd8ebb053600bc17782bd00f2013421f829f1cca07e4119430f81960b0c477417582ea019c1c3804906ae0c3c45d869b16f620e426a8ce70b0216447f8802f0492141c201859d15bd05d60248067070a0e1c0348357061e29242ab907f16f620e45e6859103f209f42ba81bd112604940178047053d02860ba889680d3019c1c388bb15d601240508067070e1f4c034804900ce0e1c45d80a111fa1f5c1989273130d0ad6153894a8143019c1c3806904ce02844b282b5080622ec1c281b9154621cc56084d115990d665d98b8508c22e62050c37b00d2))) (q (ReplayFast.packedGroup 6 0x152a249cc0f21862a3a1e9c45f01fa023478c80391fa205a444380d703ca072c2bb8d79041e11fc24986ff1f96464c54783d31f9912d644383d309160fdc25a90c7246a159c6c886c7099903f671f80d501f91b1e7e9808d1e323f447e584ed240e30f42a088bb17222fa422c85771c7e06147c243d3896a131a07ecfcf1fa238fc44384ad098e023478c803302d2221c69c8d3b08fe123c245848d1d863f2c22c806f01fa1b2c0e481cb238e3e1473983db07a63f0c7e4888d09971aac7eb4307831a1f2a117cfd5011a3c6401c846d1f663f5c2658fc3010208bc8018307059602344438d391a761b1c7a284c506961724722849507b60774494422f811a3c6401c846d1f663f5c2658fc30d8e023478c803908da3ecc7eb84cb1f86221c7a284c5045e3f34722847f1f9e2f8c8a8808e8d8f34e469d8da289970b4c17c8625163d11b60468f19007211b471f82951f86132c7eb82f90c4a2c7c45388fa899712cc69c8d3b099612549b288870999132e25986c688db023478c803902d201ac07e8bdd08fe1b243659153227e44c47e18057011a3c640b484cb1fae226467a8fcd08da0f9c0098e17085d22667eb85a1090e3f3c44c8fcd1072425a44cc3ed08d9132e25986330995222e29181a6855b023478c81690a320ab2440c48b03b5209e7228fd48a5701ec0468f1902d2221c07b81e924b608ac17886f10a56471c6fd8f848f9707847a942a98d664b1a0f0c1e1011a3c6407b805d039600e403f8169110e1d5c37891752182471c89f86ff1bf6047c08e847f0902139c7e5804b085225fc1f38fd305521b0a2f3c08d1e32123c2f38ec30db2471c03d80d722ea1f2c28c87cc8f97023478c87cb0a2a1f363ab8f528f973f34030808d1e3205a44438fd30c0607948f2822b05e23d4c0fa8f108ea702346bb8f188d8f221c263460f89263f2a2f3c08d1e3211fc2478dfb1d85124e1f8804b1cdd10ee06f8cf6855b2ac47a942679fa2064e22b8fd4832300dc17d41778e9e3f420b8cb051d8504ce7eb82f91f8503f65ee80d51b790236099816b02ee03f47c28193011a3f2c4438c271c7e00dc69c8d3b04ce3f340c886c922a6360c52e849f0c063f3c2638171110106460b48d3b0321099e2578381099904ce0bb8887184e099a07ec88702ee309c71f808d1f96225c0bb816902660ab4024843b0aa603f221dc6c7104d0ab6099817701fa05ac2a98148826705dc1888e3f01b602347e58177062238fc01b81c902d20764761813301121b64366817da31a3f52099c88708fe12045298b031e223f3a07ec1770a6a02347e5816b02d234e469d8557214e065c0c18f851c7e3d4c06d803702fa0ab403786c922ce1d4c07e8133087607240ec8da31d863f0c4538c52887722ec5c88a271cba24ba099c133009222ec59b8ba11c7a24ba156c17702d6155c0cb82679c7e023444c417d811a3f2c0bb816b0aae065c71f8037214e3e1406d81831ea605a40be806f0d92459c638417d811a221c84992d482ef05ac78087cd1fa10236080816b110e02340be8177084e099c2a984c50032124a133c16b110e02340be81770f960fd421381011a7234ec70f8b0d0aae19ec1b88267098905f60cb875482ef05dc7e681691c7e125c2458ec31f9e0536449817c811b05dc7e68fd1011a38fc0a68169092e122c76182111f9d05360bb8fcd08a605ac0b488870f960fc47e7821114ba3b0c399843b24161c047c281c914b625fc7e9408d82ee015444390c5198605fc7c28f530a6225fc02a816b020200bc0a6847f03c23f440bb8fcd092e122c7618fcf01ae31d425083ed03921bc48ba873b238e1d24235808d05e20ab416582c51f7d124e0178dca82ef05ac02a8cf102020fbc21485fd20d637220b5c169110e05ac0bb8fcb0bce3f3c1f58d5512fe3f4c8de849306224b542a8888a89273f4c7e684e702d23f44225860f09263e12382ca5d1f99179e0b581db910e2caa0bbc16b110e355427f84c5098e12cc7ea87050b92391405a8ae482d734ec0b581771b7e12548ce417985a60b8a0bbc16b08fe139c0b48d3b062213fc71f8fcb006e15440bb81791f9a4b5474d872b0da606465ee806f1d8603748398fc282f312bc74c82aa82ef3f2c1888e3f02ee3e120b5c47f02d606440c981791f0906460b58e4308c63f440b58129027211fc273849709163f3c0ed81911f0a179c2578c49212e431c31790808bcf3f447e685e70e9f11447ea45e79fa23f341f681690c1e286c7e98559096207e42ba41db9d8605a44438d391a7638fc0ed8fcd0423114c0bec3ed09424ce45ee416b88fe221c69c8d3b02d63e140bc8fd11b7e345c24b848b1c7e3b0c7e7803102fa3f340edc4af271905f622983ed09424ce417d417989ce0c4427f8e3f1f9605de44b80db006e05a403786c90d96459c3818e9b082a3f3400985190ea63d4a0b5c16b091605c427e856b087905c64dd86b7188905ae71086a31a7234ec0b59355055505ae25681db219105a60bc8f8502d638fc0b48fd102e205dc0be416982d638fc0bc8f85110e05942f3822303e208947ba88a31d8634e469d8a5314e211fc2fc821107b64dac7e181690e9e1dc41678fb325123efa0b4c1791f0a221c0b285e7044634e41128d3b02d638fc0f78f5302d23c640248a7114a617e41ed8fc3029213fc7e586d90d9a) (q (ReplayFast.packedGroup 6 0x3f4427685090326021c7e885771711027e0598f53010e15b405b81f5013e433460540b381660bc405b8fcf00de3f2c1f5808d1e32010404381e500fe05a407b87571ab603f471f81e11d86041c7e182f31f7e0a7416f87412241041e11682951f6608c47df82dd058503f686086cf0ea501be0468f1900de3d4c3ab90c10d9e03f46bb8e3e81fb01bc7a980fd016e3f3c44381e11d86125c8d584c5098e0cec259813281fb021c0378f53011a3c6407b80b71f9e128c0f2807f02d2496c3de80d71f863b0c24b91ab0676131204fc88705e203442598fd7060a0bfc4418fc880df01bc04f8e3f1faa117422a8fd10a323f3204fcd170096021c2b680b71a7234ec0fa8107013e3f3425783ef218e04945da851f11c21b7204fcd17031a3f443a7806f813e3f4407e81f500de3f7471f406f816e3f3c043808d1e3205a4443805b0066036c03786c922a60ecc17880d1095e1c1207ec08d1e3205a47a980fd1c7e00cc06d8c7a81fb027c7e880b71f9e345c3e58ec3160a125c2a88553084e039600c84c4813f027c04381e5011a3c640b488870a6a15dc07e8e3f0096056410780d71d86125c59e91ab0f4a03920acc6fd238e05644438497011a3c6404381e5013e15dc07e8e3f23561e940258535167a039605b8fd5053a088419c80e5095e4b4c59d8e4517550566100808d0a6a3c6404381e5013e15dc07e8e3f1a2e069c76181f5060e023478c809f1f6608bc21a82211f8503f601982fb11921b5a04fc08d1e3207240e58170810f080405b8fcf011a3c647e980fd1fa2021c2508fcd02b2027c71f803305f61b248b385230f99027e1008fd301fa02dc7e7808709423f34046809f1f96148c0468f191fa213b410080b71f9e05a47a981a701ee01e40c88ec282b33f44046888f1c7e027c0c98fca813f222c68b408781fa3f44043888f1c7e3f4c100808d013e0f9c7e5409f84ce021e0ac8fd7010e3f240f180fd1fa23f4c05b8fcf00fe023478c8887013e38fc01980db05660f4a04fc1591fae021c7e48fd3110e07f4106809f056732940fc87e0841b3f4c0308fcd00ba22720fecfd301fa080404680d701be3b0c7e1822103fa40d204fcfd302b23f5c25f80871f92078c05b8fcf00fe221c8f28b6f0e96471c39086fb041a3b0c02282b30392027c16581f901a20c342328fc28567078c05b8fcf00fe1d2c37d8169087632647e1420d83c6023478c81690396264c21d820d05963f0c1df800682b3021c7e481e301fa3f447e98201016e3f3c03f808d1e3205a4302830502b23f2c15c8ec30072035c0e582b307a638fc68b81a70a463f3403083ed095245543f586fb08763f0a1e9c05b07a50ace0468f1905723b0c06b80871f920c140f180fd1fa23f4c05b8fcf00fe0fa471f805b08a6467c7e682b311390fa604681591f9603f47e88fd304020f9e443804b1986069c291874f1f990f4e88982fa857305647e58fd3110e12c438a415981fa3f440468f19080613b40ac82670a121f22133c0fd04cd0646240875e82b303f47e88193016e3f3c03f80fd1fa2021c7e481e3060a064471f808d1e3213b4201815901ae037c7618fc3008a12647ea82951f6616b42848b8a82b302dc7e7807f03c60c140c88e3f07d6023478c84ed008205a48cf91e522aa1bb439491b70df6105423f84811d8601143b7882f03920b2c21d8d291f86004407281591f7d064602d845901b6444c0c840879fa6221c0438d6d1fad021e0438fd303fe221c2588efd01fa3efc05b8fcf0bd6023478c8fd11f9613b47ea84570a122e3a043cfd303fe221c2588efd1f7e03f47e88201016e3f3c04680871c7e345c0d385231f9a0fb47ea84511ada365c7eb92d3125639147e192530c4a1842043c0fd1fa2223c06d808d1e3200cc7e981ff110e12c477e80fd1fa20bec36591c705723b0c0e5808720060c1e2368fd485731b2c89f86c91912023478c803303fe221c2588efd1f7e02dc7e7816923562c146b688071b2e0b2c0e48fd725a60bc47e18159057249540088d1a83b731944b8871a81fb03f47e985111f9a076c7e5844d1fa9076e7e984b1110e131c07e80b71f9e14447e684971d86076c183875483b7224c71f40fd9fa614447e680b71f9e023478c851514ba0f4c7a940b7816e3e1407e85e703b50f4e8618756816f02dc76184ad091e335205bc88101fa023405b819d095a0aac0bed379070102de04088811f9603f40b48e3f01aa02dc2888fd3055a4304367817c816f38fc4408fcb01fa023478c81691f9a4b543a686c922a6459c6c180b70c0608ac43d412199ca1be439b8d8281fb03f47618887095a123c09081c914a9048644380fd1d86123c2568a5501fa3b0c0908fd3091e12b47e881d71f0a11dc2bb808d1e3205a41f383f107ee3f2c7e684ed089610e2090c567047903f607e8f8507a618647e940fd824238fc0b48fd109263f342298bdd0d9e1c9c36587030d92454c22f80fd1fa6023478c856721123f2c27683e91746153471d8e268927117c09080fd1f263f4a090c121096a434a090c08d0c1e3f347e884931ea6112c0908fd489273f440468f1902d2221c0c28cc300963f2c2848f1c82433f341f4808d1e3213b40308201007201ec0b4888701ee124c7e981f30a964c2c5d180b71c8a04846ad87e106a23efc11883668a9713b439987270afa) (ReplayFast.packedGroup 6 0x22ec03480250376127431b8e652242013c14f84cf062a0a0c08b83a6804b01a40178025003e2cc2034c02f00d10576017809b005a487c35b86b300d204e40238bbf0726144a034c02d012a020c2fc815d00c900b6016809b0832107c210802f1b5a07e404a86b7010606f409284030d661a8434c86371cca09fc034829f053a1c1c8034069917609242858068805b026c359802f012a1adc04186a10d3206ec016801d1b46399458a82831176229408bc665022e15b4708402d813602540de84230d661adc041862f085a00ac45d802d0ada09dc08b41699c8a21620aec02508e62cc204dc1b90135054e3358a2e813705740a9809b012a1a642fc92ab029a023c598415382ba02540a6809b0d3217e4955808f0492054c3368a2d09ae2efc0328fef0bb6100c285867b117601a6903810f00d249e456f415d8136025434c85f92556053404780251b5a054e2fc8bed237612720a6c6991479052e0c1859a820f1a9c32883a68137026c199814c813702542fc809b0106041c0a58639037639940de8615062e0a7414f8b872242127402590070722068445d92210dba045c2b6802c829b06ec732414b8bf24dac0dd8651074e0ebc73241338e122b7a090c463206d045e5728b6b14fa045a083c6990bf2041a08bc95f17f62ddc7738f46813717e404d8699020f159c353866f0049026e2fc86990d4e193c2b581bb0982130c78287e10bf218e204ac5f90d32026c35381bb020e048419d86510bf20bac1d380951ada18e204dc6a1022e02540dd8107029a034404e809b1ad206f434c81330c8e185413b88d4826700bc0a586a10266045c0dd8107029a3bb4233809d013606f434c89d704aa34140ac8e77013a3bb4233825502b21adc04a80d1044e15b449383a9074e198c3178b0506362be414582890a2206b40a94159939a164a0a9c6db000505360998572829704cc35081170376025415e857301a104ce2b3810682430af47324107820e06f42b5864f09c6045c04d8582822f06ec2fc86991b461ffc7324107805e009205ec609017904062fb882881fb459417540f5805e27ea06dd0c919a9036608b811513dd02de03c814a809b013408081d9028902a610d838b066e1e1c96c409f9d5e3aa2047c02b003e09ca046c6230989021e391905680df055418b873e808b15742a34033810e38fc0478fcb112e027c7e9808d1e32021c71f8033008a05a403783d9055901be022888700de11fc6aa406f82d2023404785091e323f2c7e884ed1112021c0d4815d1e8202dc7e7809f1fa6128c1f58e3f006601bc7c284150e4a1cac39c86d308d22f742ac875b1d85027e0478fcb010e38fc022808d1e3205a429185110a3a06a47e8850509da1164444408f810e38fc022806f1f0a02dc7e788871faa12bc0478f53013e3b0c06a80a908ba3f442888be71fa611fc251852a8153023478c80f7010e38fc0b48bdd0d92459c0a98e1303d23f247e98d970545027e24b8d54811f0114257808d1e32021c71f803300de3e1405b8fcf00fe05a444381ef0a4635447e982f10946023c7e481eb013e08847e180dd1b89027e7e484cb1fa5023e02284af010e01bc4428f84810f01140378f85011a021c0ce8a8302fa3122043c04500de3e140468d391a76021c84b804b1a2e0fbc33e8185240e10a4678849511f2171c79b906716ea07cc6d88c44810f023478c8fd11f9613b402284af110e3f5458384570a1202d45c8404580de3e1405b8fcf011a3c640b488871a723f342508045010e072404781851a2e3f2c04f8fd126161cbc89f8d2901ea156a04fc1851a2e195a047cfcd1c7e224c0468f19006602dc7e78fcd02d2398a043c06f1f0a01140f780b71f9e3f340468f1902d2221c85582231c7e06247e8821108a63b0c52e8b050e663f2c39384ed11761532022c087008a023478c8f5301ee02dc7e78fcd07da1284030806f1f0a01fc04f8a5d01521bc439d91c7185211ac2ac80db0392075c76180390112036404786bf1f860b2c11682af0d2e3efa06dc06f1f0a07b40e0801b215205da059c3a3232d02a605b8fcf1f9a3d4c022809f07da1284220808d1e3203dc0b4888719ca384c7e98fc91ada209a04fc08d1e3203dc05b8fcf07da12840b488870e5e1ccc39d90c108d633947098fd31f9235b48b292d2810f3d4c7e680b71f9e023478c81691c7e00cc44a809f14b901160468f191ea602dc7e78fcd094205a423f80871f96120476180451c7e4b540208d83013f1ccc39b90c10da602a4115404580de3e140228762810f11fc7e6806f1f0a221c0438ec3013e38fc5419074813f02dc7e781690299021e23f806f1f0a34e469d8087013e4d54262409f95062cf414e40879b461312037c0b300de3f2c04380b71f9e023478c809f1d8612046fd86d9238e45d409982ad1f99027e059809f00de021c0f280b71f9e023478c80db1f9a03f43a4815922ea048496a40db8166027c05b8fcf00de3f2c1f5808d1e32010404384a303ca01fc0b48887095e14641568f532182017407b86e50d861ef406d8fc31c7e041c19984cc82b3027c04381e5016e3f3c07e87c50e9104ce04f80b71f9e021c25181e500fe018407e91e482431dec3e640fd816601bc7e580b71f9e021c251808d1e3205a406b80db1d8638fc3bd8f531faa03dc2268120816701bc7e5808d1e32))))) (q (q (q (ReplayFast.packedGroup 6 0x6e40d888d50c62111427f84de82fb359c1da83a118bd03f61ee8c2d01f903be07780e580e2039405581d503b204b453884c502d643fc96c89a922ca0c520b5c0f3098a180412240ef81ca02ac8728a4909fe03bc84b81870a6103be05584ff00e203940ec90e5149203bc47c8d1504b60d1a077c08b000a22ec3b24071a1ca0b6419b80e500e24b642624071a1ca0b6405581d91d6a0cdc07281d5025a2924336916507c61a8c34e8f2507e63414144829701de0e942628419135a01c497f412188321312038cb7b0116001409690e509aa131409084190a6a145c0b580710bba1e4a0b5c17d0d02022c42a85cf04523fa43a88e8a81df073c16440e5867602ac2fd81d9025a0fcc17580e5249e03bc87286b305b21a74927813f025a04940a081d50cda08541d2883b114a05ac1379301073d09be45d82d9061609bc7d1430b91762b9416c85b31f4209be548887304162b5a10ac8bb054e3bfc8a788fd10760e4c81040efa33a0abc01f40e58cda13c435b833f16820fb2055c0ef015600a407284f10d6e0cfc1c283ec83af2a0c66180e103b90396055884f098902ae26a85070706075c05580e5085502ae07780ab066e1354283809714c2012c18541d781de0cdc0779241042a02ac96c84d9013a18041f992d9043a47b416440ab81de1354336869b036a075c3008779013a490405583db07e5075e0da869b01de135433681d7012e0f4c09285ff04de0afc08283d105d1075e0778337036a075c68282ee83af0774100838301de0e1426a85030a6a17fc8ef857f06bd03be26a90e51492075c1bc869b085203bc1e987aa81df439426a8601013a163c07783f286f322ec1c190e505b20ed447e8d8908520de4300809d248203bc592915725b110a61c18e9500321ae21bcc3b50706439416c84d50a0e0724165842b07a6012c76c837915ed075e1c188bb21ca0b6426a85070806292442787ab0102075c03c8aa90912228220ac2d9044a3e84050c8bb014109064d4890d0481100660e825f0af90fce8f582ee87db2c8c7af43e98d6e29421f3c8cd144d0f666cd82970dc10f4e7db850687272b944b5918901290d7e6118c25174216e460e431587ba1ae20a8c62f098903ae03c80eb19850286050815083e304ac43041058046020a068c21507c5000e148800300c70a3c35b83e501d20f7c18a81f10fce034486480831d2d000e0828063052200bc26282831a2e142491e835f000602dc36d40038a12000a1afc0e906be4324266435f81d22cbc10a80d10106330c00d92fb16450bce65d8cbd0d4d08d633e8630820b0a3c1458a6d020a01e41734105917608d4082801d14da018c1478291005e0a2c91e83bf06be01e400287cf001a3b848048ff7250e21144b982f3022a32b211ac105003a0a3c1488f37198a30b2082c28f05220a2c91e8745050a08d442480c11986012c2d68227167d018e1478291218a30b41458ef111760a44147802f218a0f748f480470726052408288011792018c4068744872700bc087923d13fa0da41a7808314fd0d6645d8986868735a46588afb0a0509d6213842d00a209d202fc05f17c9036673880d911fe0464472432f8cc6253218dc10911cd0c362e885d515410c2e17391c1053d0c1e017826685ff1c4c53b42fb935e17544ed40ad89aa1f42044c057073501c682e82fb09aa139c43082ff08fe4de42808e211d1600dc05690651d36022439580d300e102b617d93791c423a2c26a85011bc614647be816d1f6240fc2758e990d6e0b62044c03708fe3a6c392872922a61b646c18a5d015a129c834906f091e145477d8f7d011205b40e484371f610bfe17d84d510c22c0c52982ff1d160c1c4bf8f1120d246f445d8358860f13540788fb10a0e05b46858f7c85ff388428342fb8aae1504836401583ca12ac00a42d9805e0e4a09ec0250b26082420f813c820b041428442b987861cb418e824916e60ba20bec65f02f905c60b88c0c8567078c21d42af8d321e52138c3f304e10ab608586b0853703c44bf427f8b123382139c0270615099e45d8a6a84ab0a6c2ab42318b861002113c5f50a81085e08c877684230924123420d8bee3cdc1318c93160a2ab2042ca9b04222a841188227010a2a7c10b8a6e810b23ec54c85f7046225dc45d8aa3041a3e545498a81010a081c7f081d3022a2a541bf8860846320cc117c8bb1545089e00c82271066020a113ca6f00322a7c3598735042f25dc1a7872d254209245b089bc84232a6c10b822704222a4c2f1823084232a6c1138217153e08bc54b81b7042208c60418977153e18243118a6f069e0ac495083a9137a351435a838d01160f7c52b8ff8845f205c54c4227841a023210bc343016a2a8a108ccfd04c61f5c2ff89ab197e2a7454f805113b2252a106c8fb041a2a5490e87fd129d083608d8aed185609242018c5683fb085c6d841f5866e22a41318b4a83e70cbc3ff41ef849a0c8c16c836d039639620f5cb79184a38f44b041e184860bb20d4c33f1135064e63981919b8e113c6dc4185908a25cc08c89c082fb3ebc7d6844f1c6104ce099898682ef1adc8ce4171804a2092033c08300cd0536359814c82bb353c8be41179a2e34442d6409b949a169a04ac60d13f101a619089fc809f162c2d5402d97be345c152402582ba026c359802f012a1adc041802d0bf2) (ReplayFast.packedGroup 6 0x2c0118ee307722ce2011c07f00e601ec0728023008e3be2011c0c5015e040400580e500e6302c011807f00f633fc771867b014e14cc2708a53038d029e03f807b18163acc03e8ecd193e029c76f8a20814f029c058807f00f616bc2e086711d8d0316057807f00e601ec07281010016302c011807d1d9a327c2f1860113ae26b45948ee3018a3be418990cf0cf216bc03f807b1d66327c33480a7016201c43388ec70b824e2c93b86e2818b039403f807b00e6002c03e8ecd16523b8c023c023008d02be080800b01ca01cc03f807b00fa3b3406780cd233101ce011800b0202039403980af00f601f464780c513ae1342062c07d00f6323c0a040af80160ed4072802302dd01ce005810115e1008e0fc8101001603948fd867b0cd201fc03d8c9f24be1594333857500f601fc03e8ecd019e12fc25d880b1df23bac3b685b11ded002e08080e50016008c34d89d7015e01cc05f80cd08fa0fc405540238016008c1d182bb25b1008e01181b501ca0404005869b13ae02bc03980c501822ccc7548b4501550316072810100161a6c4eb80af0cd2245c2458f1101da05ac96c83a510964bfc33c8689178d02be03f807b00fa3b3415f82bd01661b447718ef9213a011a005c1b10202423c0ab807f00f6039477a807d1d9a0afc0598ee3074a06c4005869b02023b7c057867b0aa60314523813103ba1aac77c84bd0d823b72062c0c5088640f2005c1010276002a0b7c07b00fa3b4c76786ab1d95002e072800b02de23b40ee416f81ca01ec03f807d1d9a0e8c77181b10d36040476f80af80f601fc03e8ecd1c9215d477c80478d563bd2005c1570d36039476f807f00f6040421e8ebd00fa3b340da82bf074a19a4053800b015e05d44d18a47008e01546fb8ee90f0a1a9c76e868d1bce3bcc77b8eb302de450a0bac07b00fe01f4766801f018a134c1fd876d0116442c5368ec682af040409dc479019a12dc09d4101837200bc08080e50c021a6476f81b30be601fc03d84d102fa05d477181571df105d6080856908e605d20bec07d0f5e46244fc41758d3206dc334867b1a0a0d020abc6090f860eac3d841018d323b7c080415180fa0e72072c0e50d66027408041419816427c334867b271614cc23a80cd0eb104ee2eb847a8203464403f807d0f2d0396334810101ca1a9a080c07f00f601f434d86990276323c0808c9e827724d434c869b013a04ec05982c9007e033c23c413ba25201fc03e8cd91ac231a44268d6482031f5415740c78202031c09d91e70fed04ee01791e70d6a19a43c887850fc64bdc3d64101818e200c3f8923d0a9e478455b40c7a66a031a072c02f0f09031e017879b01ca031c0dc8782818f031c07ec02f0f35031e03d80fd0f1246843f681d1018e1b7a07eca0f0fda01fc03e84f1103a480c40c40efa3121ed2072c7e30f69031e201807f00f601f416b880f1a9a107c3f240638d6e0344398400382ca000c42483b1075e47540788223070a04047328381084e48f42a090251176031a016c66d0aae15046c94003868a000c0b280ed073e000c0b280628007000c1a282a3050640cc90c904d1091000e33a8f0302ca0dd40018e7923a9000e0b280790fce03947818345077e00b414e800301de02d417d8a690466175457f82b1176503be0b290091dc23fdc96683250e3a471c7de88bb13b61dc41cb8973135e11fc0e48115081a3cb470f902681cb133c31d40c985fe27ca01dc69b0e1900a6014807120b500a6038803b05b21544014881111762b5c064856f159903265488fa9121500a601d802905b204ec03885510302032426a866d007a1cf4298880d0ca615b426285fb06761a9c17582ef14da092445d8ae501ca03f40a88e0d0afa05d420040e587ce2a6a01dc03b01de00a427f807109aa19b405080e50276050445d80fd84be03f471b8ae4828341141fa803d00aa19f4406817f0e163cec262895902a21712077c03b005201c405085510252204407740fd926e2d0c1038bca81cb22ec5d0892f040e2cda01ec3ef208900ee0648029059600ec7cd8d55098a03cc2c380ed0c4617ec7c882ef1f2e389417b805319ea3e646e78fa08077032475c8029059610cc072803b007a00c47bf8f991c4a304427f80fc81cb10cc2628a5316060eec7cb80e51c420c440bf80fd81da41d2072c66d1c4a188c6818da31f223e8417b8455172900a603892070a6a154411282d9014200a4524921f1a2e2aa42bf8868805301c4903855105b208940508f0b01923ae40728f9d005203be52981c08053028416c8225004e006c0148bd91ae63e6424088bb19562282072c071240e039426a8ba50a0d03962a880a105b2089429a8a49243e087c69b8a13009622ec554857f11790326038843f0192055c16c40c980e21dbc064855117820992064c76f044a2c1405080c91f3e292c45d8640819303240738d54815702741224071a1ca13543368a49015604fc09681d903aa01c42a7867b08e214bc51583ef048204945d686a303c101c6055814103b204b409f90e509aa19b403880ef0cfa134c07e8f230e16317c10a83610472090c1a082ed0bfe3cec07240fd815607640ea8071027e04b407784d301fa22ec0be82290d3623f46c44229815604fc09684d30cfa05040ec84d50cda317c10a8361047234ca10ac13f025a134c33e90e51492)) (q (ReplayFast.packedGroup 6 0x20543d383a9137a06cc153825d153d06ce0a085af102a2a8404283a70cc633f454d830d1be6414c314417f828208bc33486b30e2218148818959137905060bf8595005e05020bfc9771536068c0bf81b3036a183454f41b5a20606d454c822f137207065578860836b08bc1e08a99027704ec2bf417f82fe2a020d9c30d0921068e01789ea810b00bc4f5808503462a040da869f045e06cc55089d7152506ce0d98977036a1a8c1178669049a07bc3968a9314de245c47d41b5845e06d40e0824d0cfe3ab43968367153e1e84537834d06a20d4c93c894d082610242f48743002d07060d98976836b068c1b181b3036a25dc3b3927320e20d9c1d482e5137906ce54f8601152608bc34f8edf1542182431386a3045e165434f8edf15423ac43c08843036621820dac1a3150106ce10b8a94834708bc1c686a3259208ba0bfd335045d05f63eb88a9056a2b9208ec53d023905d66188135247d05ae10e80930dd505365f6827480df01bc0a6816a80df07e4037416ba11e01ba058cdf1016101be2fb806f0d664b246fa865b0fdd01be35985f700de03b44c7811680df01bc33588db0bee1acc79b86391bda0a7c0b589a11b921624972848b01763d3c085842282d709a42fb86b30c7226040b58e81260105ae2a78d3c80df05ac5cb816b091601ba0b5c5f70d661f7c0b5406f8d6617dc46d87df00de0e442d286610d1605be524853282d717dc359863900de0e344ba816a80df1acc151806f054905ae2fb86b30c7212cc4eb8b030c41055e0a8833b04c60834038821882a305442ff81f919262fd419d8263057a0bbc2588261160905464ae85ff0fae324c19d8cfd04c6198432a858b05de372402886e90a65050604289ea827714d446d41318d6617ec19d916f130103f60f182f705661c0407e4123883a013a08fc5a50f46169a08ec543156d0226336823b01121524282400b8016076a089c00b1b89041600587bc8203002c35f40fd80161b9207dc00b233d005e005801681f3002c19440ef801631b206bc00b222d031e7008d92818b2aa40d1887280bf093409b4039820a291a00ac01505a20b4c6a940159a320b3c68e40138d420f8c68f401182e6004c0058011018e00540f281cb01ae35dc36787010d96471c6fd847f14b61d7401c86a90d92204c18f83c31c2a017c062900b04ae12bc81f8455205d031607e8257095e0a347f184551fd1004e6bb86cb238e07940e586cf0e0237ec3ae80390d520044063801508fe296c89f86c922ce016c24f84a30eae266409180ef0026016c0e5875d03ca00e43548d770d921b2c89f91c71bf600442518999024603bc24f80c7002a11fc12b900a8027095c07e4011801607940e580d71aee1b3c380820f0d96471c6fd8a5b0d8a44fc3ae80390d521b34009811d0246004407d92c304a6031407c83c2818b079402d908b02260b52009c1e50396035c6bb86cf0e02083c06280c7002a1b2c8e38dfb14b644fc38186c90eba00e435486cd00b603bc1e18e150202004c089c571208d004e24d82d50496004a080c48307660c0407e8f5901ca0a347f340fda02e03947b2401381fa004c089841681fb002c07e811e81df002c06b81cb00720b4c18f80ef06ce0ecc0898351090603f620386ba818f002c0f281cb01ae35dc3678701041e1d7401c86a9018e03e618f85711b8903be08f812301f20d9a063c1e5039635dc367870114b61d7401c86a9077e0b2c10083c30752385406380c5000e242470c900908aa146480240c78072072c0f286a90eba0f0c1df82cb000e07940e580d71aee1b3c38086cb238e37ec23f8a5b0d92459c01c86a90d9a080406380ef094e128c3ab80fd20223ce480a40fd81ca3d8c79c8f6081df0ea48b3805b208e3dac55880e51eb5031e00581cb1aee1b2c8e38dfb08fe1b3c3808a5b03ca035c364805b01de0c0402f8e610766129c07e80e52022031c80a40fd9ec6031c7b040ef83ca072c6bb86cf0e02296c36491670eba0b2c01c86a901de133c7e240ef84f2250c072c18f1491005600581e5039635dc01c86a90d9a016c255801501de204a062c1e503961d7401c86a9018a0c7c07280ef860a0f0a072c2cb063e03941e1830105fa00cc2678fea81cb0c7c1df82cb000e0f0c18082fd0066133c7fc40c5801607940e580d71aee1b3c38086cb238e37ec23f8a5b0d9200e4354875d00b608040878dc5076612ac25380c5205640c481d80c787ee3792062c06b018e1464814847f077e0312063c1a310c1031616580810a3614642878d8d205e001c97c8def06260b02058ce4b1cfa16dc74540af9aba2172053c63f069a190c03fcc9d24921fca03ec01904d901ee1b9880100a6052476a8db704d613fc20f807b0ca61a6423d9061007d01ee1b981490b42014c0a2866d0206168c20f866d0cfa0b641eb8a651d8101ce329865b0dc2301405a85c710aa2772005c00b00e619cc0054073816a1a0c005404791d205c2005c02f00f601cc023800a80f71ea48c0800b80161dca039c00b018e01ec3ba80730f15011e023807b079e0742039d1a10f71011e0058783018e1f1c8c088028017002c07e800b008e1e24005807f00fa20648b8880f0bc646443f24047801601f407782cb0105002e063800a8047046455b400b8016020c3ce81510f3d002e05780e500e601ec03f807d1d9a) (q (ReplayFast.packedGroup 6 0x11fc0b680b480b7031c6808d9501f600dc007811d010a07940038d6b01ba016c33586a10cd219b4352802d030614640af82f31b1a113c6c58427091611fc0a58e651b1e37ec17892990da9047604280c7006e19ac334866d1b261164229802d1b1636340bf81ac818f003c07d811d056e031a08ec0070d421a940b9863881f7021401b80fb08b6366207dc635006e001c33586a10cda1a9466e8d6b1b163c9c1f7842717da3254736847f1a420bcc077c2d310a102d60bc8d2c806f192432780370a5a00dc6378635188619a4336855718b205940f4805d000e315401a8199188e30fc06f822b0dee45d43909135000e315400786230d421a9431c80b50b5e18542e08c4d05ea391c8d98327189631441659194816b003c00386a50d4218e462a8dc9246a00ac6338ded0946313417a80fa806f19a433680371c02155c635408f811e31ca01bcc59031e380463540338cd619a43368a5f17e1004e33586690cde00dc5b6400f816a004c0078007010a0a7c077812b023a125c019412b88ae116c635411d98c211746d940ef8026003c003866b053e021405a866d084e1b9c25784c901ce00ce3528007006502d6009800f000e19a43368085054a02d4047855703320e2c06ac4af01e21f6c29a81dd11760214335866903d6177c56f40b5801e001c009866b053e021433686a5084e125c019c2ef016a133c0958015800e00546488c87059a3232009c0d518e60214009800f000e19b4019829f0e8a00ac36e8dc900d500ce019811d18e603c400780071b0234bc68988d31bc2146417c84ab01de33ca019cc7301e214d40078032825719ac334866d13c627944e08e5313b500ce2598085000e19ac3368d811a5e0a7c8fb806b084e125c019847f02f2329a08ec013023a004c007800717f10476078811d1bba19a433681ff1f6a0eea08ec0070a4e23746ca40f18cd219b40784013802631ca078c0f10312155a01ac6690cda42d2009c11d01aa003c00386690cda0a9485a80071b0236a401a85350d4219a433686a50cde0f8c689801303c60f040b281990d5221dc0e48687169d03c60788c45099a12bc31a411d801e34ba083c0850cda047470440d59c02376203ac00701ba03546484037849a285a007c075001e0a24324864d00ae37f42e5866911762b940458d411e69003e042810700ea0214095800f18e605040998289006e19a4336851919e6155c0038d8101ba1a843528165116a067c036887719d2344a007c12b00ea0214003866b0cd2116c002845703260a242d78c6b189a146462185ed116a067c1c58c3f188e003c62e831914e20eea095c075010a19a43368c61028236cc7da812a832719ac32686490cd2001414485c68257021433586691b7205040028db3051216bc28c8ce3032604ac322816d1a0d064e0038d711a7e0bd404281411b6603740b288b5033e23ac6608d0721821d5a03ac19318b2362c02b81a31b3237f46c680750b5e16c46ce84b3062e186a03acd8b00ae37f46c68455000e35ac06e866b0d4219b4352866f036610bc1f88d8f0d2a2f8c17987370f761b4c0b280748367001c6b580dd1b16122c0a592b31b1d068e00382a2832731646cc819188b602120b9c0070d4223ca0a5cd8b092e3252035c06b011e06420a0c45d1cad04ce6d9845b1bb1041e0c9808f811e1014631408f889a11546304077994e326c22a8c3a80671a84352866f18e6344c6ec817302da21dc0a58cf2800f023c7a28007051a36640838c591b1a11540424007800e1934324803300ee0d54003808f0c9a084c41c410780ee023c003864d0c920a3c2e5844714e20d52047c34500ef001c3268077020e0a340474107917601dc19d81071a4219ac3348132820f001c03b864d050e023e319883880ef01dc003833d0c9a19240798221138a0d2a03bc077011e07fc0fd8f450c69023e19683ba80ef01dc003864d0c920a3441c85cb088e084c19c4077800e361c165864b0d4219a435288bb11fa041c16e8c9500ee316433484c5005a11fc37940778c9a192414788748067111c2e5400780ee001c0198669011621546f04077876e00ce003866b0cd20012003c08f0532001c6cc80330cda19ac334807723bd00ce2f08084800f05040478299068a19a4572833b006636642d980071b39023e0a08669011e0d140d98ae510e6068c19d81c11a3e19ac350866d0d4a19bc1508c590066187c2da92671b1a031c79782f2836706cc05a81c19a5e0a4c6cc41b3868a023c0a081a38492347c150408f8c66050419d8333011e0a4c047808502ca068c6a58c731bc234bc18181b31b72113c22c8dc71bb2144428c819f1bba33cc68984ab01dd06ce335866d084e122c24b8e651ba2329c0ef84a51025068e04286690366068c84b8d4106e906ce335845b1896313463b85970b662b620d1c6691b7634fc2d98374811f0214335866d0cde0a846cc8c59011e116c22a8dc917da408a0bfc05519e10506147828d010a31646cc845b08aa362c84b8d8c822b0eac15c4085845e05046a28a8103662a644308085152a27240d14085953221840bf807111f600bc04289eb022a06d6108836c82ff05fc5508a9912ee0c8c0e081b382821e04117417f845e050461e85350d662a6433c89d1238a21820a0ca9d028205fc33b85af045e1da459a8815182905fe2d7817f1542) (ReplayFast.packedGroup 6 0x181c5ab400b80220194005893f189e1a8c34e936725ca281c1f780010b12026c79b90770216419a005c01100ca002c007802d00b621f4037806d0b1219e426285fd0ac6268404d93670fbe2bbc12484470a1a0ed43968389141501b6000854f0b1219e403786a30d3a1a3404d936725ca0dc40eb8a490c8a2aa2032c00f005a2d4c0328b59002226e4016800f10fa00bc007802d1416004435980850016210c54284f312ce09244ca8c3902610196007802d16a60194016800f16a602142ef8a85081e4bc45ab4065801e00b4008800b21ce01c41c18a0b0dea2652016c02f13e2016c01688671586082c0328967049a1cb455a806d1cb22b2a036c01100161acc63c8a74805b219c561820b00ca004472c802c80d717640424065958625f40058071156a272443340618a8a021202ec3ab1061016e5198010808f02ac538816a808309342184035881a0212019c5df010900c62078084805b2b140378aca801700bc4f8802d0022002c56188670cf61a3c2a789c9156900b64808011001600b408d837f156900b601687c1158500b60078a86802b054402385f7027a107c104813900c9002e00a803100162c3c0078b591222251a005c033001e00b40058b5a805b003c00a802f00662bbc48c8a0b069e00b43894033806200544808207121e29d2018c02f13e6003c00a8a77190a2d42016d2bd021e0e0c54240159202003c01789f1150e2b0c565820715921dac87183c912fa0ea418e8013054e252c56387d7143a2b12009c3a7069a05741b3401191762b32007c8bb266a2b32005c3fd0109001e05e80828003380400080070d421a9431c800f0002002c33586a10cd219b4352866f0022063403c851911a600146f0831101e221dc0ee825080230004005866b0c9a19243348dd9000a171c1488d92801f003c000800b000e1a84352863901da4282007c00f0bda3752007c0110002001c00581650342066c0078ddb1af633b46eb8d0d01ee0be4255810480230054009800b0022001c29381a70002001c35286a10c7219ac32686490cd2366400280d50b89005600080070d4a1a8431c800b0cd619a46c98d9919ba0c4407881f105e6059c68040138016065c6c94011833a364a007c00b034200c2000c02d001e002c00886a5000e0004177829101c20b2c0c581a102ca016c324864f1c0234346bd8ced1a8e2da46d28d6d0a59004614b800a8003002c007802d0342021445d866b0cd219b4000801313b627042078e01002236ca009c05b0016003c016838b034222ec79e80131c02001c6bd8035059a493c6b140018016003c01681950316068402d88bb03ba010400a80011e7a002c007802d032a016c0ee88bb006606840c580410cd219bc126838b142e493c70080348003001c6578cb705a60002020c085001619ac32486690cda19bc32789db138216fc2078cc1009633c4297402d80b622ec007800b000e19a4336866f052e01e405b885b005a0a44803804080b722ec007800b000e19a433686a50cde03a40cd8297218a330c03c801d00960bbc020818521b60052020c6a5000e0bbc33586a10cd221dc6578cb7198200042cb82d313b500de08c817a806b001c6d28d7b07823432018c195198d00b6005866d0cde06540a440118cd619b4717400f9b3219a40168085001619ac350866d0d4a003c6c68451089a364c6c583111506063421382f31a02337423f814b0eae448c6fd400f8cd200b404280071ad6002c35086a5097a003c6c584571b260c44288819d031a03b462482f31b2a340466e84c70c46010406f81e500ba03dc3ab847f0de21bdc8ba91c70e4237ec64a848f1b1e31941f584a31b0e04046af822d0166355a007c00b0cd619b46ff400b9c0200c4635805b010a023c018866d0cd61a942138c6b00b6318c030800718aa004400786230d4218e424584c318ce35b42508c5d0016316401a8c4680630044003866b0cda00c401b805b1af636cc2138f2707de148c23f8ca11cda2fb46768cc701de34aa02dc511002100de018808508b600442888dd8806300c4042866b0cda109c0354031810a01ac23f80070cd619a4336866f006237046ba84970aae326c0b282e305960b4c4488d26806319a433686a5010a11546ec855702ca004428a800f000e1a84261848b092e01d431c8d8100ee33cc6e88d6d006212846d482f703ce044a008c6490c9e016c2948037010a016c008814102650046036805b016a00dc0078623000e19ac3368427092e0fbc23f8e6d17da053479e81071942331c69a801105e22524686406d80b6021401b80071af611746c0405b8cda19ac063805b0c9e1924334842704aa0fbc5f68497091633c400e8007029a19642b58651006a4d1c0ee830f058e005401b8f1b0aae059428c807508fe02d406e81e500da0b8c3648c7f0002459c11540dd85c6320a063c085006e016c063845b006a344c02d86690cda155c0cc8085006e031c22d86a10d4a21dc05a81e50cd219b42ab816500b6193c32482550a32021401b80c708b635dc36491671c1d031e01a80070c9219a4336864f1ae2341c06e82550aae14640b2819919c64d4466040b580b600dc32486690cda193c05a8cef018e375c28c8254818f021401b845d1bb902d66ee80071afa0214335866d08ba115422d8dd71b8636d401a8f2707de109c6878ca317da)))) (q (q (ReplayFast.packedGroup 6 0x12c400e800100fa19e461e8a71098a070c20c84d5070600ec0a74051800201f42a78f0109aa2fbc1c1909914e21732025cd17007f1554514403b837a023a014c91b0066136a00ec00100aa0e0a004c69b090e13bc01f400180023b0400e807d0052000426284d51d8220b4245819d01222f5426a801d000213340768a391d8220b40ce807d0a6a0184903909909f6060400482a2805319f426680ed098a28e4416819d17fe14d403084fb139a00242af807301ba0a7a00ec4af019a01f400e802909fa13fc685880c805301f425784b30b9200a4000807d098a0a042108f708053007425784b100fa13e433e816e803b01f425784b10131002626282812059000600080550096015c210801b00122c1403e8a5300b2335412b8b15054a00ec033869b003a317a00fc0870051007626a804b003e007465888b7177203945a4805080cf0a9426a801f003a32c445b83090a6a039427d84cf186e049c2b68579029900ee210803a80b319f426a84b1095e02647bb403b8036294c0df4001805e01f401d867d00b2019c32d85890001019e01d805900fa19f426a802f0356019c2158cf500022dec1708cb280cf01f40d5803b00b219f431185af0b2a10745f987d7032e294c5818cd5098e095c83b83e10e8e0ef406980ed0e3e32cc3d180e1018a0a240d280c509f60b640a183bf06562f1417a82f71f81016603e867d09aa016420e8589103d016634d84d500fa2f6421580b304ee18bc31682da807701f4245841f092a10640048b05005e19f401d82830502399445b812502c213ec68b80510d6e01b41a292191036187c52c85bb0136049c1ac405189f6089416c815b09fe031201dc07d0cfa107c416848b10ae161420c8051210218bc02c803b1d31016603e867d0012107c20c882d10ae161402890810c2a399431984d5005e01b402c838b0aa207f41ea829d22f2022202cc48b083e00bc68b81450176031c9034051905a00bc01388b700a201b41a2861f200d014620182d918fa1672004c4870012012c210807d00a204fc00d90e514a62c4416c8163018901463428051009604fc210801b0d6e0d141b2806714b22c5403a81dd010613e433e80bd02c60a6c824400980fa19f403e81d705020a0c0d4802f001210ac09281af1cc9002613b84b30c5e18b42438059015600ec6598c5b001246ac51541d789aa06a403e81d7095e0fbc8638cf500e243942458d170176004414f8c9904fa06bc84041d780fa172425986150c5e18b48b9919c83ab49e442b407d83aa063420f818f03aa0634760801900fa100c080924d06b1075684b854f14660e0c33d80ac831b0dd407d882c8317062c756818c83a307040484085889e02120e5c53f0109071e29b8084838715642ba41bb8ab2071a005c1bb001506f60de800a8383137400541b98d32002a0bec1f502f906de0378166800700bc00141a980de00620bdc5fb03e505c62ca837c811748ac71640058336022c0029064822f03b408b415982f6081c0a540d1869e04c205cd2f110ad01b635b85fb0172002403640b980923e2404385410aae1adc2fd86db02923324036409989aa15444a2408781320a9c043882d136218144f688568133026435b85fb0352070c4d4407583ee0342012c07d00e2215c416802500ea05c40158158804b00940058a2d160a390c0508227244a050203ac69b0bf6127403a80b881ef081c07b41b391763732010c8bb0041016e45d805a82fb22ec0be40c591760312034c8bb00d106b645d85be834f22ec19041a3917620f209ac8bb0269068645d87f8833b22ec6f4419b917621520ccc8bb169d065e45d85e4832b22ec57a419391762ef20c7c8bb1565063645d89b6831722ec51a418991762d0a0c2c8bb17ad060e45d8bca82ff22ec4b0417b9176238a0bcc8bb142d05d645d8a0282e722ec4fe416b9176290a0b3c8bb1581057e45d89c082bb22ec4f2414d917627520a5c8bb1339050645d8ad6827b22ec580413991762632099c8bb164d04c645d8a7e825722ec584411d91761eca089c8bb1245041e45d8912820b22ec4b94103917623d2080c8bb121503f645d8bfc81f71754042404f8bfa106c02740f9836e002a06fc601013a3a3c589833b0489035e06f80fc813300241f440918ad6002a023c40b010900865758ae9102e2aca004c69f0d3a002419b82e90042086c8b283e28043002434f833705d2472c7478021053a1a64329865d079a026401f4021866e1a7489d83e280131a741ad869d008e0a5414b83e507be28fc00484b30041011e3858699012200fc11e869d066e03441f1803f0d321a7c34d83f305d6332c3ea80cf168a11e426c804681231a6434d82cb077e0f341c383cb0512185c3778091013a0b7c3878cd722b2350c6548d6d1316035c311878f01f2128c3df40d799ae0efc603849f01ad03de46b8fe081e317e435b806c81df2eec04240e98372002a063cb15053e09c4063409f8e5a092404f400180023cea070c00106350376000852081ab000441d40c780020e6a05ec001046102d600089168167000432340ab80022f3a04dc0010205023e00087dc80f300041eb4077800208fa03ac0011b4501b600086a680cb0004333405b805e189c0ba402da39e0b341cc4011800229841cd400f80e22ada005c00f005a0044032806f16b2002c5aa80850bb2) (q (ReplayFast.packedGroup 6 0x941a7802c807f00bc4f981b30e26001453b403d806a00bc0b58c85000a04aa01ac011005e05cc2fd8035007a02640da8106807b00bc02e8172806b004401781730bf6045453b40338272052c0a68159121d009e12480258e5a02641b6401d83321c4a00ac0330b3100360008ab68017002c0178011001a0cdc008835d000e00943518015055a0072012c3a505d100767bd822307c500560088007074a2e7c17380e317720f8a006c02f001a001c008806d0002068c00a400d82e6215c00e827f105a182400389ed054e0e9c1d48001034e00340b3401f8382054a00ec857002201b41ba801d105a01ac2ff88570c1218a418e808905d100761ba87fb0c0d004601780010282001c080800702e6004400f82070039007e54281991cb500760e681668023071c0b3400d8d5e18f401884f4801300bc004800102cd002600381730202046c02a8368800b020c002808f0d360004004810102ce050400680f1031d00361ac81d30402081442084fa80130004047836300d204040a0833101ee0d62002c7d90012001442b4009811e00040d34005814e0da40474001807a00940b980450aa200f4006801f000228b416c869b001200140c683570ba6292a000c01f007a01142a8800100e2021c00e4001804a003400f85f9007a00244168001009204140ba8f571e1e215a000c03d008a15440048005031a19f441684d505b20ed40a38d8900223eec2cb80012035009600f800d007a01142a884fb001200140c6867d105a13540128071001e009c16c83b5028e36240088fbb049a0534874814a804f17e40bb84e923a60cd406583452276018a012c01f007a01142a88009105a1354012803f11be01b41ac4025807a0d8c00f800d001220b426a88df004a0d6200fc005007a002441680330fb1003601e80450aa213ec004882d000a00cc00f802f030a00d401380710019009e013882c803f00f400484d5003e00bc1ac882d11be05ca022c03d000a13540008500804f04d40ea400d807a002441680050066007c0ce802702fd001601e8009000a0924006403f807a007616c8147076a089400e4005805e001200ec0a11f2d001601e8005003a013c20a401d809e001402b801d0c0200fa00ec005003a4de401f8337009a0bba01fc009007a20b401f8044803b001402b84970806002401e8f25105a00fc2cf400580ae00f4004882d09aa43943bc807900ce001420180b8800b002401e800500e24de4538810f025a007404984cd00b20dd40cd805a803b20b424e845f10ae16146758072800b01c4004803d09aa1254246850126f2215c5388311025a01ec15580cf095e12cc02c82c5003a001203dca710d4600f400784d5037602440c390a1220e0f8a033d0e5007a0b64007806680f3003c2fc84c319861b840bb82d900cf051c5314057898a00f4004801f105a0f1c01a818a80a700d4970404f8012390c201803d078d00fe27d8359049a27cc081802780c239aa00ac05702e5003641692bb10ad002600a921d098a005426a85070bee00f400c8015243a00fc2a884fb001a002408b80db06dd0036027803d007e15442fb8019002a487426a851b02c6009c0848053154e196c1368ba906b22c0c00482c31556003403c82d880a7417c00083d8809f005490e8a52807f481c00ac03d09aa013c03384fb012a006400a803f00f6000c11280a100023e8201fc5f70f6e00642808e810b2237240424015807a025446c8375083e006402780530492043c3e9933b025e160400a8157007d02560278053098a107c1ff87d313420e3c6e480ff0caa0252033ce43083a04a483b804f809e019c05184ff06ed028e5ef804f80ce13144b6899f009e19546e48095a092107c2fe90a101ce2cc424e408585b208940508f991f3602141888e2481130a9c0444067812a3b04033409581fe1094033ce431a16019c2fe8a5280cf03fc82c403f80ce215c0828175012a4aba01ec383014619ec2a7803f015a11c401e84d50a9e32c423185010cf600fc056802f0d1e028c91e80a50a5a33e48f48d0b028a032c05f80cd00e21fa41a58cc3212a2864008827a814b153c23184d5196219ec01f80ad0d1e028c25d8a0d06921a7405280710fd22c64008828110720fe430e40a58a9e00fc0178342807f19ec01f40a3814628cc3cc40a3946619ec2a7893f0b1208d4351869d023e0e0a04dcd5d1059022604483748133041c08d812a8113215c0cd825c80fb0d9427d402180661572007c083000f03a40a08089105a003c42b802100e201f4019800680fb15bc87580fc801f01f400781830ade01c48758192801f215c23085611786003a047c02f02e502260a880890d361ae44864089811e098c19b8088811f098c19b8218811317fc177809705d20afc0918a4680fb02740bd81b11cc901de29d8e5a80eb029451f80a280e705749b9826680cf03441b5405786d200ec02ac7d90c860d3431f807f10ad01460238e90809700c4416403b81a20da2015c17108dd007672a808513490026000800900de3b02004c001003a0024258896e803b000401d801d09aa01f433c804b19ea153c5f7884321ce01c42c68f450d3a022413d4009800200ec03e800916320e0a004c001003a135403e8679009617142e5802b17de0484538800900ca042c092402b805601dc8ff8c9914b100ee000854f00a2) (ReplayFast.packedGroup 6 0x1c403b804b0085018e1018036809700040258025841600942bf404b95aa00641b183690192190c1a6863f00fe2b4a00cc20b121e000410591c50a760064539403f80020274262403d83223c4a01dc60b00761834573403b805e18344fc86050126000c3068adb24e2261407d848480430004018807080170a24005401b8016006c0cf81ed0115006e00580890076029a005c00b014a003e0428a488017003c00580a30b121a7403d8003098a0194404400f814a003c000808500420924017886d1576299c4fb400f8016000c052800100fa021400b804b098a1a8c4d088090036003c010803f007a073c0aa403d8546028401e844902d100fe661828b1b92030c0b44021801601f402586a30002005c05280850b5a3cac3b0828501822d32007c00b04c603ac3b0400b814a021400580a50a6a000403e809f10d6219400a8870801701f404f8001014a14d40058063156d002e010820b001e029429a800b0af5008603e809f0002003c038806900ea01b4010803e80d3003c00586930149003e05484c50002003c05480a5005e01a4042809c80d302a40e7800f014a00bc0348085014e02dc15182a5050212e2034c0f300d1003e0548001014a021401780d9001d0276053801080c72b5400a8ace802302742728b1701bd003e017806302923cb40078f0a801700440054007a12e001a055c07d038e15e42b6856f038220840e84007895e48d4003406f81f600c49704065821a042c0324029802624ea00bc259002d003e0078028800701bc00140a98552000a053c00f0c890296780800281474b1c00140a1801e071204fd0ef0005026e00787168133003c48d40979dbe000a04ac98f0005024e38880028123003c292408f801e16f2046c9d70005022e0079160811330f400140878d1e000a042c553000502061a4800280fb19ec001407b8cf2000a03cc6b3000501d60078b5e80e7003c48e4071801e2a12036c00f16b901a6007834a80cf003c1dd4063801e0892030c00f10f10176007887e80b7003c5084059801e2d9a02bc00f16e101560078a8c809f003c42f404d801e27a2025c691000501260078836808b003c4cb4043801e2a2201fc00f16c500f600785a880770e440014035802624e200cc0190067004c47f4019803215f2016d27513dd009e00789e713d100960e58061156d004e0098ab9001e000c0178a8500de28cc55b80d9157e1dac4bd82630bfe091a011ca330005004e55b802f0046003c5428207157e27bc0f78c85078a25ec1e48a7307520c7400982a7143a2af2011c00f00062a14103813a804300c47ef40198ade03a200bc6dd04e500462b781c0801f4cd4001400b800619ec2b6856f0a6648d40484009804627ca003c7f5098900160c884f68007000404780090022003c0028139000604ac42b833702fa20b40038a1d04920a9c1738467010238cc09e40058282005c002800310ae029c7fa800a802f215c356800280230b2c0028010800f003c095800715da041a008c131001f059c0038a250201001e004800f000e004453b812b002e3ad404b81c717aa15e40e0856d012203e40454017801e001c008812b14ee20b400b813d038e15e42b68beb0ade117c0e84017801e001c008812b00120cdc74782490152299c27d4011801e027c0468002801f059c0a08011001e0d8c00c8589002e336c27d8009038e396c087802104d2096401285a508064cfc0dc80f920ee0d8406a402584360e2c35185fd00ea0772010c21b07164d9c44f85fd185a07741bd92468033000c1ba806b1265005e001800f039204ac09c8a77023a071c2bf85791e7e15b42b881c10122117c42b8609049e480c31580d7059a299a008c011000600844164011905a0934001815f003a0532001c0090fb201b4001800f011e00440af812b0e5a09241268b611059004604780170fb2000c004811900f9000e01780090006004400bc02f02e61f64004806d000a00ea008c38b0db5000e00b80110006009c04740178fb200240368004800700243ec800300f900463ec800916c2005c008882d006200bc00487d900da201429c824d03a9005e3ec800900da0014017816b02be04ac51d885680231f64004800309f62d84416803100da0d9401784f7035a04dc12681728013004400b8307004a0064008801703421c4c0048132804b004400c8017060e06843898005026500760e380158062005200bc33100320074012808f10ae00b4304811b06da00cc1d583ad023a4af475b811119a617c432180430bde0fac00b871924ae4682019c6af0c7e4af2016cc85020d0076008801d025600bc5428c8502d50096008801d8012001200cc00f028e04c48c2808e802300bc0b980190e5a00641ca814700220cc46a483c3059a0d6200cc019001e04c200cc011000a0064012812a8023004400e8130804b3adc083401d866200442fd814705710066017801902f200940a58011032a007400c802502962a1401980350311009600c802f02f2100c012800f032a00b43964025805e00640bc82cb150a044c5128005032900660178025001e0064095816b00ba057c09581b7013500660128031003220b201ac4030822324c41640338bc6012a016c249049a2f7c4164025806a00f4201803f005e05cc0168031038e20b45ef824912b6001408d8024805b00140194025820e))) (q (ReplayFast.packedGroup 5 0x5c01880130012008c00889b32666218a009c001000e022429a800d0062005c011805f266620d2006c001000a001c03d801f0a6a005c00c800d003a020c00a824d0e5a004a00ecbd500110006010801d0001008600e8ad90046005c00e80311d2221b2002c0230009007e01280808003000455d401980022ae200ac00112f5004e0008a72800b00040028017002a004c0188eb6802b001400a882300623a4400b4015800200ca002c001000a005c01a8023002a24c4028882a802b001c00080230292214c0028035002e007400a8019117e1e340444019800200d400b81cb0efd0056000800f003a005c01580471702072c1018063003600f2002c0230002007c00a8007003a254c00d8017006a0064429882b0292026401b80051e25007e0008015006a005c08d801d000e396c00cc535038e022460b4015800e000400e8015005200c40118001003a00a400b86bd1855005600080330062022429a933f03720232007c001002a0064038801d002e003c013805700e6046c03e801f0041009e00b80250002008c04d807b010214d4010400f804a009c03d801b010214d4012800f003202d400b8023002200b400b80af009100460008023002100b60008071023200860008071004213da013c01d00a900563118006801f001c000801900e200c400e800f00ea022429a8015000201c400b80450efe4cfc6ae890301d229da007c001003201c4018800f000200940388017012a3a44030400f801e002400080ef00e1003e000801900e200c4011800100e2005c748800e80330064011805c8033001c000801d00b201c403d801f0031009603c8006803f14d4043401d8002000c011801d157221ac0e580010006007400b8ab9004626fc435401d800e01bc00080fb007619dc01980790d5e014c04780b5154900664df801780020134011884713e6082c3be857e802b4cfc00440038006001a004c1b9012d001e011800710e200540038009106a21a4939876b0122020c411400980120054003802f10de17fc423811510ba1f5c67e832f10d90056003804e80130004003800910ca21ac00e8868801f0104024400990e2001e0178001000e003c0048001000e046400c8070801f00044f98017002a14ec0b2800701b2009c00780e8802f001c000816513f6013406c9273007e258a00ac00113dd003e5ea89f2800f012c000802f008627bc003802f008627d40e58014800f00bc0218007000200944f940078002059400b8043009601c40e589f3005a131405381cf0bfa202408b801f000e016c8678285016200ec03580ab1f6205b40078f7c803f06e4085801e809703d4021c0010096) (q (ReplayFast.packedGroup 1 0x20fc4da885c8017001c00285fb0002006c049868506760044309861514a6098465c806700160bac5bd8039046d00260008007011214d4006801b000a) (ReplayFast.packedGroup 0 0xbc0018017001e0014000800d000e022429a80090016020c01189bf1182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37148 : (runProg 6 (evenMask 217) (s37148,get4 s37148 0) p37148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h77 h84 h91 h94 h100 h104 h107 h110 h112 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37148 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4666 u112 112),Z7659,(R u1 Z4 1)⟩,⟨Z758,Z5334,Z758,Z758⟩,⟨Z1706,(R (R Z5819 u112 112) u117 117),Z1706,Z1706⟩,⟨(R u126 Z2818 126),(R Z6738 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z247,(R Z4834 u117 117),Z247,Z247⟩,⟨(R u84 Z947 84),(R (R (R Z5431 u27 27) u91 91) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,Z6036,Z1931,Z1931⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6870,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4958 u27 27) u91 91),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u7 Z1146 7),Z5540,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2183 u110 110),(R Z6310 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3472,(R Z7043 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z575,(R (R Z5216 u27 27) u91 91),Z575,Z575⟩,⟨Z1432,(R Z5658 u100 100),Z1432,Z1432⟩,⟨Z2507,(R Z6526 u116 116),Z2507,Z2507⟩,⟨Z4114,Z7404,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4735,(R Z7740 u28 28),(R u65 Z25 65)⟩,⟨Z805,(R Z5357 u100 100),Z805,Z805⟩,⟨Z1756,(R (R Z5847 u112 112) u117 117),Z1756,Z1756⟩,⟨(R (R Z2877 u117 117) u127 127),Z6781,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z295 u69 69),Z4857,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5451 u27 27) u91 91) u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6086,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3200 126),Z6895,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z464,Z4988,Z464,Z464⟩,⟨Z1196,Z5578,Z1196,Z1196⟩,⟨(R u107 Z2232 107),(R Z6362 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3550,Z7109,Z3550,Z3550⟩⟩,⟨⟨Z592,(R Z5248 u100 100),Z592,Z592⟩,⟨(R u77 Z1485 77),(R (R Z5691 u100 100) u112 112),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2596,Z6576,Z2596,Z2596⟩,⟨(R (R (R Z4321 u27 27) u91 91) u100 100),(R (R Z7451 u28 28) u116 116),(R (R (R Z4321 u27 27) u91 91) u100 100),(R (R (R Z4321 u27 27) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4780 u117 117),(R Z7774 u116 116),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),Z5379,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),Z5960,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2945 57),Z6809,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4890 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1070 u69 69),(R (R Z5471 u27 27) u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z2059 104),Z6138,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3322,(R Z6957 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z485,Z5019,Z485,Z485⟩,⟨Z1224,Z5605,Z1224,Z1224⟩,⟨Z2258,Z6422,Z2258,Z2258⟩,⟨Z3727,(R Z7172 u116 116),Z3727,Z3727⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5275,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1614,Z5729,Z1614,Z1614⟩,⟨Z2658,Z6638,Z2658,Z2658⟩,⟨(R Z4454 u117 117),Z7569,(R Z4454 u117 117),(R Z4454 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4801 u27 27) u91 91) u100 100),Z7827,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R Z5408 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,Z5998,Z1879,Z1879⟩,⟨(R u121 Z2961 121),(R Z6840 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4933 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1114,(R (R (R Z5499 u27 27) u91 91) u117 117),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6200,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3384,(R (R Z6999 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u107 Z532 107),Z5054,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1282 u91 91),(R (R Z5634 u112 112) u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z6472,(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,⟨(R Z4002 u100 100),Z7241,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R u7 Z710 7),(R Z5307 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1655 u94 94),(R Z5768 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2680,(R Z6710 u116 116),Z2680,Z2680⟩,⟨(R Z4539 u117 117),(R Z7616 u116 116),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4679 u117 117),(R (R Z7695 u28 28) u116 116),(R u1 Z10 1)⟩,⟨Z776,Z5342,Z776,Z776⟩,⟨Z1718,Z5825,Z1718,Z1718⟩,⟨(R u63 Z2827 63),Z6744,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z269,(R Z4839 u100 100),Z269,Z269⟩,⟨(R u84 Z998 84),(R (R (R Z5436 u27 27) u91 91) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6048,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3104,Z6880,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4962 u27 27) u91 91) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z5549,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2188 u110 110),Z6324,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3500,Z7071,Z3500,Z3500⟩⟩,⟨⟨Z579,Z5222,Z579,Z579⟩,⟨Z1436,(R (R Z5665 u100 100) u112 112),Z1436,Z1436⟩,⟨(R u121 Z2535 121),(R Z6536 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4247,(R Z7421 u116 116),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4740,(R Z7748 u28 28),(R u65 Z32 65)⟩,⟨(R Z809 u112 112),Z5363,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R Z1760 u100 100),Z5854,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6785,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z304 7),Z4863,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1024,(R (R (R Z5457 u27 27) u91 91) u112 112),Z1024,Z1024⟩,⟨(R u7 Z1996 7),(R Z6096 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z3230 63),Z6900,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z470,(R Z4997 u100 100),Z470,Z470⟩,⟨Z1206,(R Z5587 u100 100),Z1206,Z1206⟩,⟨(R u107 Z2236 107),Z6380,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3635,(R Z7128 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z596,(R Z5253 u100 100),Z596,Z596⟩,⟨Z1553,(R Z5696 u100 100),Z1553,Z1553⟩,⟨(R Z2610 u116 116),(R Z6594 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R (R Z4343 u27 27) u91 91) u112 112),(R Z7459 u116 116),(R (R (R Z4343 u27 27) u91 91) u112 112),(R (R (R Z4343 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4786,(R Z7785 u116 116),(R u65 Z64 65)⟩,⟨Z864,(R Z5393 u117 117),Z864,Z864⟩,⟨(R Z1814 u100 100),Z5972,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2949 121),Z6814,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4895,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5484 u27 27) u91 91) u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6156,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3351,(R Z6972 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z489,(R Z5036 u112 112),Z489,Z489⟩,⟨Z1228,Z5611,Z1228,Z1228⟩,⟨Z2262,Z6440,Z2262,Z2262⟩,⟨Z3799,Z7198,Z3799,Z3799⟩⟩,⟨⟨Z652,(R Z5288 u117 117),Z652,Z652⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5735 u112 112),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2662 u116 116),(R Z6648 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4473 u100 100),(R Z7588 u28 28),(R Z4473 u100 100),(R Z4473 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4806 u27 27) u91 91) u112 112),(R Z7842 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),(R Z5413 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,Z6008,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4941,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5504 u27 27) u91 91) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2140,Z6208,Z2140,Z2140⟩,⟨Z3412,Z7010,Z3412,Z3412⟩⟩,⟨⟨Z548,Z5198,Z548,Z548⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5639 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u77 Z2339 77),Z6492,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z4026,(R Z7250 u28 28),Z4026,Z4026⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5314 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5772 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2691 u20 20),Z6716,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4571,(R Z7632 u116 116),Z4571,Z4571⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4695 u117 117),Z7714,(R u1 Z15 1)⟩,⟨Z783,Z5347,Z783,Z783⟩,⟨Z1729,(R Z5832 u117 117),Z1729,Z1729⟩,⟨Z2848,Z6753,Z2848,Z2848⟩⟩,⟨⟨Z287,(R Z4844 u100 100),Z287,Z287⟩,⟨(R u84 Z1004 84),(R (R Z5441 u27 27) u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1956,Z6058,Z1956,Z1956⟩,⟨(R Z3119 u116 116),Z6887,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z446,(R Z4975 u117 117),Z446,Z446⟩,⟨(R u71 Z1169 71),Z5564,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2220 107),Z6340,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3506,Z7078,Z3506,Z3506⟩⟩,⟨⟨Z583,Z5236,Z583,Z583⟩,⟨(R u84 Z1440 84),(R Z5670 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2548 121),(R Z6548 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4283,(R Z7434 u28 28),Z4283,Z4283⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4748,(R Z7755 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z5369 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u100 100),Z5860,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2913,(R Z6791 u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z310 7),Z4877,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1032,(R (R Z5461 u27 27) u91 91),Z1032,Z1032⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6116,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z6910,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z477,Z5006,Z477,Z477⟩,⟨(R u84 Z1213 84),(R Z5592 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2240 107),(R Z6396 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3645,Z7145,Z3645,Z3645⟩⟩,⟨⟨(R u77 Z628 77),(R Z5261 u112 112),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1582,(R (R Z5702 u100 100) u117 117),Z1582,Z1582⟩,⟨Z2619,Z6604,Z2619,Z2619⟩,⟨Z4411,(R Z7488 u116 116),Z4411,Z4411⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4792 u112 112),Z7799,(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R Z5398 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1826,Z5982,Z1826,Z1826⟩,⟨(R u121 Z2953 121),Z6820,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4901,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1082,(R (R (R Z5489 u27 27) u91 91) u112 112),Z1082,Z1082⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨Z3357,(R Z6980 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z493,(R Z5040 u112 112),Z493,Z493⟩,⟨(R u57 Z1244 57),(R Z5625 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2272 107),Z6448,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3825,Z7216,Z3825,Z3825⟩⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R Z5294 u112 112) u117 117),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1641,Z5741,Z1641,Z1641⟩,⟨Z2667,(R Z6666 u116 116),Z2667,Z2667⟩,⟨(R Z4494 u100 100),(R Z7593 u28 28),(R Z4494 u100 100),(R Z4494 u100 100)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4810 u27 27) u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z910,(R (R Z5420 u27 27) u91 91),Z910,Z910⟩,⟨Z1899,Z6020,Z1899,Z1899⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4948 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1129,Z5515,Z1129,Z1129⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6224,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3424,Z7021,Z3424,Z3424⟩⟩,⟨⟨Z555,(R Z5204 u117 117),Z555,Z555⟩,⟨Z1322,Z5644,Z1322,Z1322⟩,⟨(R u63 Z2409 63),Z6502,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z4042,(R Z7270 u116 116),Z4042,Z4042⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5319 u27 27) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5777,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6720,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4623 u112 112),(R Z7645 u28 28),(R Z4623 u112 112),(R Z4623 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4715 u117 117),(R Z7732 u116 116),(R u65 Z19 65)⟩,⟨Z795,(R Z5352 u100 100),Z795,Z795⟩,⟨Z1743,(R (R Z5839 u112 112) u117 117),Z1743,Z1743⟩,⟨(R (R Z2873 u117 117) u127 127),Z6760,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z291,Z4849,Z291,Z291⟩,⟨(R u84 Z1013 84),(R (R (R (R Z5447 u27 27) u91 91) u100 100) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1966 104),Z6068,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z456,Z4983,Z456,Z456⟩,⟨(R u71 Z1175 71),(R Z5573 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2224 107),Z6354,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3524,(R Z7097 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z588,(R Z5243 u117 117),Z588,Z588⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5685 u100 100),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6562 u28 28) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4306,(R Z7445 u28 28),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4772 u100 100),(R (R Z7764 u28 28) u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z5375 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),(R Z5869 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2926 u116 116),Z6799,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4885 u112 112) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1047,(R (R Z5467 u27 27) u91 91),Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z6128,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z6936 u28 28),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z481,Z5015,Z481,Z481⟩,⟨(R u84 Z1220 84),Z5600,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2254,(R Z6410 u28 28),Z2254,Z2254⟩,⟨Z3661,Z7152,Z3661,Z3661⟩⟩,⟨⟨(R u77 Z635 77),Z5269,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R Z1603 u127 127),Z5712,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2651,(R Z6622 u116 116),Z2651,Z2651⟩,⟨Z4431,(R Z7520 u116 116),Z4431,Z4431⟩⟩⟩,⟨⟨⟨Z88,Z4796,(R Z7806 u116 116),Z88⟩,⟨(R u84 Z894 84),Z5403,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1833,(R Z5990 u28 28),Z1833,Z1833⟩,⟨(R u121 Z2957 121),Z6832,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4927,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5494 u27 27) u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),Z6188,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,(R Z6992 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z5047 u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u121 Z1270 121),Z5629,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R Z6456 u28 28),Z2295,Z2295⟩,⟨Z3895,Z7226,Z3895,Z3895⟩⟩,⟨⟨(R u77 Z683 77),(R Z5299 u117 117),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1651,(R Z5761 u112 112),Z1651,Z1651⟩,⟨Z2672,(R Z6694 u116 116),Z2672,Z2672⟩,⟨(R Z4506 u100 100),(R Z7603 u116 116),(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4827,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z5425 u27 27) u91 91),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6028,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z3046 121),Z6863,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4953 u27 27) u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1139 7),(R (R Z5525 u100 100) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,Z6296,Z2164,Z2164⟩,⟨Z3430,Z7026,Z3430,Z3430⟩⟩,⟨⟨Z564,(R (R Z5211 u27 27) u91 91),Z564,Z564⟩,⟨Z1338,Z5650,Z1338,Z1338⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6512,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4098,Z7277,Z4098,Z4098⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R (R Z5323 u27 27) u91 91) u117 117),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u65 Z1700 65),(R Z5783 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2812 126),Z6727,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4650 u112 112),(R Z7651 u28 28),(R Z4650 u112 112),(R Z4650 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4667 u112 112),(R Z7665 u116 116),(R u1 Z5 1)⟩,⟨Z770,Z5338,Z770,Z770⟩,⟨Z1712,(R Z5820 u112 112),Z1712,Z1712⟩,⟨(R Z2821 u117 117),Z6740,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z265,Z4835,Z265,Z265⟩,⟨(R u84 Z950 84),(R (R Z5432 u27 27) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6042,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6872 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4959 u27 27) u91 91) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),(R Z5544 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2185 u110 110),(R Z6312 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3489,Z7046,Z3489,Z3489⟩⟩,⟨⟨Z576,(R (R Z5217 u27 27) u91 91),Z576,Z576⟩,⟨Z1433,(R (R Z5659 u100 100) u117 117),Z1433,Z1433⟩,⟨(R u57 Z2509 57),(R Z6528 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4115,(R Z7409 u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4736 u27 27) u91 91),(R Z7741 u28 28),(R u65 Z26 65)⟩,⟨(R Z806 u112 112),(R (R Z5359 u100 100) u117 117),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1757,(R (R Z5848 u112 112) u117 117),Z1757,Z1757⟩,⟨Z2878,Z6782,Z2878,Z2878⟩⟩,⟨⟨(R Z296 u69 69),Z4860,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5452 u27 27) u91 91) u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6090,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3201 126),Z6897,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z466,Z4989,Z466,Z466⟩,⟨Z1197,Z5579,Z1197,Z1197⟩,⟨(R u107 Z2233 107),(R Z6364 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3613,(R Z7116 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z593,(R Z5250 u100 100),Z593,Z593⟩,⟨(R u77 Z1487 77),(R Z5693 u100 100),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2605,Z6580,Z2605,Z2605⟩,⟨(R (R (R Z4322 u27 27) u91 91) u100 100),(R Z7452 u28 28),(R (R (R Z4322 u27 27) u91 91) u100 100),(R (R (R Z4322 u27 27) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4781,Z7775,(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z5380,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1802 107),Z5962,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u57 Z2946 57),Z6810,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4891,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R Z5481 u27 27) u91 91) u112 112),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 Z2072 104),Z6144,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3323,(R Z6961 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z486,Z5030,Z486,Z486⟩,⟨(R u84 Z1225 84),Z5606,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2259,Z6424,Z2259,Z2259⟩,⟨Z3729,Z7191,Z3729,Z3729⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z5285 u112 112),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5732 u112 112),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2659,Z6642,Z2659,Z2659⟩,⟨Z4459,(R Z7578 u28 28),Z4459,Z4459⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4802 u27 27) u91 91),(R Z7828 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),Z5409,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1883,Z6002,Z1883,Z1883⟩,⟨(R u121 Z2962 121),(R Z6841 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4935,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1118,(R (R Z5500 u27 27) u91 91),Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z6202,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z7003,Z3385,Z3385⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z5193 u27 27) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1288,(R Z5635 u112 112),Z1288,Z1288⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z6478,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z4010,Z7242,Z4010,Z4010⟩⟩,⟨⟨(R u7 Z713 7),(R Z5308 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1656 u94 94),(R Z5769 u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2683,(R Z6712 u116 116),Z2683,Z2683⟩,⟨Z4543,Z7617,Z4543,Z4543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4683,(R Z7696 u28 28),(R u1 Z12 1)⟩,⟨Z777,Z5344,Z777,Z777⟩,⟨Z1723,Z5826,Z1723,Z1723⟩,⟨(R u63 Z2830 63),(R Z6746 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z270,(R Z4841 u100 100),Z270,Z270⟩,⟨(R u84 Z999 84),(R (R Z5437 u27 27) u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1951 104),Z6052,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3107,(R Z6883 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4964 u27 27) u91 91),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u71 Z1163 71),Z5560,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2216 107),Z6328,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3501,(R Z7072 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z580,(R Z5231 u117 117),Z580,Z580⟩,⟨(R u84 Z1437 84),(R Z5666 u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2541 121),(R Z6538 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4263,Z7427,Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4745,(R Z7750 u28 28),(R u65 Z33 65)⟩,⟨(R Z810 u112 112),(R Z5366 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1761 u100 100),Z5855,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6786,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4864 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1025,(R (R Z5458 u27 27) u91 91),Z1025,Z1025⟩,⟨(R u7 Z1997 7),Z6100,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z3231 63),Z6903,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z472,(R (R Z4998 u100 100) u117 117),Z472,Z472⟩,⟨(R Z1207 u20 20),(R Z5588 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2237 107),Z6386,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3641,(R Z7133 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z597,(R (R Z5254 u100 100) u117 117),Z597,Z597⟩,⟨(R u63 Z1557 63),(R (R Z5698 u100 100) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2611,(R Z6596 u116 116),Z2611,Z2611⟩,⟨(R Z4374 u100 100),Z7461,(R Z4374 u100 100),(R Z4374 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4787 u100 100),(R Z7792 u116 116),(R u65 Z65 65)⟩,⟨Z869,Z5394,Z869,Z869⟩,⟨Z1820,Z5974,Z1820,Z1820⟩,⟨(R u121 Z2950 121),(R Z6816 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4896,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R (R Z5485 u27 27) u91 91),Z1076,Z1076⟩,⟨(R (R u104 Z2080 104) u112 112),Z6160,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨Z3352,Z6973,Z3352,Z3352⟩⟩,⟨⟨Z490,(R Z5037 u112 112),Z490,Z490⟩,⟨Z1232,(R Z5613 u117 117),Z1232,Z1232⟩,⟨(R Z2264 u43 43),(R Z6442 u116 116),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3800,(R Z7200 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z663,Z5289,Z663,Z663⟩,⟨Z1637,(R Z5736 u112 112),Z1637,Z1637⟩,⟨(R Z2663 u116 116),Z6650,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4474 u100 100),(R Z7589 u28 28),(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4807 u27 27) u91 91),(R Z7849 u116 116),Z141⟩,⟨Z907,Z5415,Z907,Z907⟩,⟨Z1894,Z6014,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6849,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4945 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1126 u94 94),(R (R Z5506 u27 27) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,Z6212,Z2145,Z2145⟩,⟨Z3413,Z7016,Z3413,Z3413⟩⟩,⟨⟨Z550,Z5200,Z550,Z550⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5640,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2342 u110 110),(R Z6494 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z4030,(R Z7253 u28 28),Z4030,Z4030⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5315 u27 27) u91 91) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z6717,Z2735,Z2735⟩,⟨Z4582,(R Z7633 u28 28),Z4582,Z4582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4699,(R Z7716 u116 116),(R u1 Z16 1)⟩,⟨Z785,(R Z5348 u117 117),Z785,Z785⟩,⟨Z1731,(R Z5833 u117 117),Z1731,Z1731⟩,⟨Z2857,(R Z6754 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z288,(R (R Z4845 u100 100) u117 117),Z288,Z288⟩,⟨(R u84 Z1007 84),(R (R (R Z5443 u27 27) u91 91) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1957,Z6060,Z1957,Z1957⟩,⟨Z3120,Z6888,Z3120,Z3120⟩⟩,⟨⟨Z450,Z4977,Z450,Z450⟩,⟨(R u71 Z1171 71),(R Z5566 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2221 107),(R Z6342 u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3517,(R Z7080 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z585,Z5237,Z585,Z585⟩,⟨(R Z1443 u91 91),(R (R Z5680 u100 100) u112 112),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R Z2556 u117 117),(R Z6554 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R Z4286 u112 112),Z7437,(R Z4286 u112 112),(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4749,(R Z7756 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z5370,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z5863 u117 117),Z1765,Z1765⟩,⟨(R u104 Z2914 104),Z6794,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4879 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1038,(R (R Z5462 u27 27) u91 91),Z1038,Z1038⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6120,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3301 126),Z6911,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z478,Z5007,Z478,Z478⟩,⟨(R u84 Z1215 84),(R Z5593 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2241 107),Z6400,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3647,Z7149,Z3647,Z3647⟩⟩,⟨⟨(R u77 Z629 77),Z5262,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R Z1600 u91 91),(R (R Z5703 u100 100) u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2620,Z6614,Z2620,Z2620⟩,⟨Z4413,(R Z7491 u28 28),Z4413,Z4413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4793,Z7800,(R u65 Z69 65)⟩,⟨(R Z888 u20 20),(R (R Z5399 u112 112) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1827,Z5984,Z1827,Z1827⟩,⟨(R u121 Z2954 121),Z6822,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,Z4921,Z334,Z334⟩,⟨Z1088,(R (R (R (R Z5490 u27 27) u91 91) u112 112) u117 117),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6176,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,Z6981,Z3359,Z3359⟩⟩,⟨⟨(R Z514 u27 27),Z5042,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u57 Z1245 57),Z5626,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2278 107),Z6450,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3854,(R Z7217 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5295 u112 112),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1642,(R Z5747 u117 117),Z1642,Z1642⟩,⟨Z2668,(R Z6668 u116 116),Z2668,Z2668⟩,⟨(R Z4495 u100 100),(R Z7594 u28 28),(R Z4495 u100 100),(R Z4495 u100 100)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4811 u27 27) u91 91),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z915,(R (R Z5421 u27 27) u91 91),Z915,Z915⟩,⟨Z1902,(R Z6022 u116 116),Z1902,Z1902⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6859,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4949,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1132 7),(R Z5517 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6226 u116 116),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3425,Z7023,Z3425,Z3425⟩⟩,⟨⟨Z557,Z5206,Z557,Z557⟩,⟨Z1328,Z5645,Z1328,Z1328⟩,⟨(R u107 Z2438 107),Z6504,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R (R Z4063 u27 27) u91 91),Z7271,(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5320 u27 27) u91 91) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5779 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6723,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4631,(R Z7648 u28 28),Z4631,Z4631⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4722,(R Z7733 u28 28),(R u65 Z21 65)⟩,⟨Z796,(R Z5353 u100 100),Z796,Z796⟩,⟨Z1744,(R Z5840 u112 112),Z1744,Z1744⟩,⟨(R Z2874 u117 117),(R Z6762 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z292,(R Z4852 u112 112),Z292,Z292⟩,⟨(R u84 Z1017 84),(R (R (R Z5448 u27 27) u91 91) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1969,Z6074,Z1969,Z1969⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6892,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z459,Z4985,Z459,Z459⟩,⟨Z1177,Z5574,Z1177,Z1177⟩,⟨(R u107 Z2225 107),Z6356,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3545,Z7100,Z3545,Z3545⟩⟩,⟨⟨Z589,Z5244,Z589,Z589⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R Z5687 u100 100) u112 112),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6564 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4307,(R Z7446 u28 28),Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4776,(R Z7765 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),Z5376,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5954,Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z6802,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4886 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1050,(R (R Z5468 u27 27) u91 91),Z1050,Z1050⟩,⟨(R u71 Z2021 71),(R Z6130 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,Z6939,Z3317,Z3317⟩⟩,⟨⟨Z482,Z5016,Z482,Z482⟩,⟨(R u84 Z1221 84),Z5602,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2255,(R Z6412 u28 28),Z2255,Z2255⟩,⟨Z3663,(R Z7156 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u77 Z641 77),(R Z5270 u112 112),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5713 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2652,Z6626,Z2652,Z2652⟩,⟨Z4446,(R Z7522 u28 28),Z4446,Z4446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4797,(R Z7813 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z5404 u117 117),Z897,Z897⟩,⟨Z1834,(R Z5992 u28 28),Z1834,Z1834⟩,⟨(R u121 Z2958 121),Z6835,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4930 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,(R (R (R Z5495 u27 27) u91 91) u117 117),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z6192,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,(R Z6994 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5049,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u121 Z1271 121),Z5630,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2306,Z6460,Z2306,Z2306⟩,⟨Z3955,Z7227,Z3955,Z3955⟩⟩,⟨⟨Z689,Z5301,Z689,Z689⟩,⟨Z1652,Z5762,Z1652,Z1652⟩,⟨Z2674,Z6698,Z2674,Z2674⟩,⟨(R Z4526 u112 112),Z7605,(R Z4526 u112 112),(R Z4526 u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4828,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5426 u27 27) u91 91),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6030,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6865,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4954 u27 27) u91 91) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1141 7),(R Z5526 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,Z6300,Z2166,Z2166⟩,⟨Z3469,(R Z7036 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z5212 u27 27) u91 91),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R Z1339 u94 94),(R Z5653 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6518,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4102,(R Z7288 u116 116),Z4102,Z4102⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5324 u27 27) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5784 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2813 126),(R Z6729 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4654 u112 112),Z7652,(R Z4654 u112 112),(R Z4654 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4674,(R Z7690 u28 28),(R u1 Z6 1)⟩,⟨Z771,(R Z5340 u100 100),Z771,Z771⟩,⟨Z1713,(R Z5821 u112 112),Z1713,Z1713⟩,⟨Z2825,Z6741,Z2825,Z2825⟩⟩,⟨⟨Z267,Z4836,Z267,Z267⟩,⟨(R Z969 u91 91),(R (R Z5433 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6044,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6878,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4960 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),Z5545,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,Z6316,Z2186,Z2186⟩,⟨Z3491,Z7049,Z3491,Z3491⟩⟩,⟨⟨Z577,(R (R (R Z5218 u27 27) u91 91) u117 117),Z577,Z577⟩,⟨(R u84 Z1434 84),(R Z5661 u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2512 57),Z6532,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4239 u117 117),(R Z7413 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4738,(R Z7744 u28 28),(R u65 Z27 65)⟩,⟨(R Z807 u112 112),(R Z5360 u100 100),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1758,(R Z5850 u112 112),Z1758,Z1758⟩,⟨Z2885,(R Z6783 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z298 u69 69),(R Z4861 u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5454 u27 27) u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6092,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),Z6898,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z467,(R Z4992 u100 100),Z467,Z467⟩,⟨(R Z1203 u20 20),(R Z5582 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2234 107),Z6368,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3632,Z7121,Z3632,Z3632⟩⟩,⟨⟨Z594,(R (R Z5251 u100 100) u112 112),Z594,Z594⟩,⟨(R u77 Z1490 77),(R (R Z5694 u100 100) u117 117),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R Z2607 u116 116),Z6586,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R (R Z4338 u27 27) u91 91),Z7454,(R (R Z4338 u27 27) u91 91),(R (R Z4338 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4782,Z7778,(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z5390 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),Z5964,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2947 57),Z6811,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4892,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5482 u27 27) u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),Z6148,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨Z3325,Z6964,Z3325,Z3325⟩⟩,⟨⟨Z487,(R Z5032 u117 117),Z487,Z487⟩,⟨(R u84 Z1226 84),Z5609,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2260,Z6428,Z2260,Z2260⟩,⟨Z3756,(R Z7192 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5286,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5733 u112 112),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2660 u116 116),Z6644,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4462,Z7584,Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4803 u27 27) u91 91),(R Z7832 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),Z5410,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,Z6004,Z1885,Z1885⟩,⟨(R u121 Z2963 121),(R Z6844 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4937 u27 27) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1121,(R (R Z5501 u27 27) u91 91),Z1121,Z1121⟩,⟨(R u121 Z2128 121),Z6204,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R Z7007 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z546,(R Z5196 u100 100),Z546,Z546⟩,⟨Z1296,(R Z5636 u112 112),Z1296,Z1296⟩,⟨(R u77 Z2334 77),Z6484,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z4018,Z7247,Z4018,Z4018⟩⟩,⟨⟨(R u7 Z714 7),Z5310,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1658 u94 94),(R (R Z5770 u112 112) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2688 u20 20),Z6713,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z4547,(R Z7628 u116 116),Z4547,Z4547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4686,(R Z7703 u116 116),(R u1 Z13 1)⟩,⟨Z779,(R Z5345 u112 112),Z779,Z779⟩,⟨Z1724,(R Z5828 u117 117),Z1724,Z1724⟩,⟨(R u63 Z2836 63),Z6749,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z271,(R (R Z4842 u100 100) u112 112),Z271,Z271⟩,⟨(R u84 Z1001 84),(R (R Z5438 u27 27) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1953 104),Z6054,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3116,Z6884,Z3116,Z3116⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4972 u112 112),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u71 Z1165 71),(R Z5562 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2217 107),Z6334,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3503,Z7074,Z3503,Z3503⟩⟩,⟨⟨Z581,Z5233,Z581,Z581⟩,⟨(R u84 Z1438 84),(R Z5667 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2542 121),(R Z6542 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4271,Z7430,Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4746,(R (R Z7752 u28 28) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z811,Z5367,Z811,Z811⟩,⟨(R Z1762 u100 100),(R Z5857 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u104 Z2907 104),Z6787,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z306 7),Z4865,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1027,(R (R Z5459 u27 27) u91 91),Z1027,Z1027⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6112,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z6905,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z473,(R Z4999 u100 100),Z473,Z473⟩,⟨(R u84 Z1209 84),(R Z5590 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2238 107),Z6390,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3642,(R (R Z7135 u28 28) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z598,(R Z5255 u100 100),Z598,Z598⟩,⟨(R u63 Z1562 63),(R Z5699 u100 100),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2612 u116 116),Z6600,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4391,(R Z7466 u116 116),Z4391,Z4391⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4789,(R Z7796 u116 116),(R u65 Z66 65)⟩,⟨Z882,Z5395,Z882,Z882⟩,⟨Z1821,Z5978,Z1821,Z1821⟩,⟨(R u121 Z2951 121),Z6817,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4898 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,(R (R Z5486 u27 27) u91 91),Z1077,Z1077⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6162 u116 116),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩,⟨⟨Z491,(R (R Z5038 u112 112) u117 117),Z491,Z491⟩,⟨Z1235,Z5614,Z1235,Z1235⟩,⟨(R Z2266 u43 43),(R Z6444 u116 116),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3823,Z7203,Z3823,Z3823⟩⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z5290,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1638,Z5738,Z1638,Z1638⟩,⟨(R Z2664 u116 116),Z6652,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4482 u100 100),(R Z7590 u28 28),(R Z4482 u100 100),(R Z4482 u100 100)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4808 u27 27) u91 91),(R Z7851 u116 116),(R Z162 u20 20)⟩,⟨Z908,(R (R Z5418 u27 27) u91 91),Z908,Z908⟩,⟨Z1897,Z6016,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6852,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4946,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1127 u94 94),Z5511,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,Z6218,Z2151,Z2151⟩,⟨Z3415,Z7018,Z3415,Z3415⟩⟩,⟨⟨Z551,(R Z5201 u112 112),Z551,Z551⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5641,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,(R Z6496 u28 28),Z2401,Z2401⟩,⟨Z4031,(R (R Z7255 u28 28) u116 116),Z4031,Z4031⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R (R Z5316 u27 27) u91 91),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u1 Z1672 1),(R Z5775 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2738,Z6718,Z2738,Z2738⟩,⟨Z4583,Z7639,Z4583,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4702,Z7719,(R u1 Z17 1)⟩,⟨Z787,Z5349,Z787,Z787⟩,⟨Z1734,Z5835,Z1734,Z1734⟩,⟨Z2858,Z6756,Z2858,Z2858⟩⟩,⟨⟨Z289,(R Z4846 u100 100),Z289,Z289⟩,⟨(R u84 Z1008 84),(R (R (R Z5444 u27 27) u91 91) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1962 104),(R Z6062 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3121 u116 116),Z6889,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z452,(R Z4979 u100 100),Z452,Z452⟩,⟨(R u71 Z1172 71),(R (R Z5568 u112 112) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2222 107),(R Z6344 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3519,Z7083,Z3519,Z3519⟩⟩,⟨⟨Z586,Z5239,Z586,Z586⟩,⟨Z1447,(R (R Z5683 u100 100) u117 117),Z1447,Z1447⟩,⟨Z2560,(R Z6558 u28 28),Z2560,Z2560⟩,⟨Z4291,(R Z7442 u116 116),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4769 u27 27) u91 91),(R (R Z7757 u28 28) u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z5371,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,(R Z5864 u117 117),Z1768,Z1768⟩,⟨(R u104 Z2920 104),Z6795,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z314 7),Z4881,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,(R (R Z5465 u27 27) u91 91),Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z6124,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3303 126),(R Z6915 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z479,(R Z5008 u117 117),Z479,Z479⟩,⟨Z1217,(R (R Z5594 u100 100) u117 117),Z1217,Z1217⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,⟨Z3649,(R Z7150 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u77 Z631 77),Z5263,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5705 u100 100),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2623,Z6618,Z2623,Z2623⟩,⟨Z4415,(R Z7502 u28 28),Z4415,Z4415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4794,(R Z7801 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R Z5400 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1828,Z5986,Z1828,Z1828⟩,⟨(R u121 Z2955 121),(R Z6827 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4925 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z5491 u27 27) u91 91) u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6180,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3372,Z6985,Z3372,Z3372⟩⟩,⟨⟨(R Z515 u43 43),(R Z5043 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u57 Z1254 57),Z5627,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2284,Z6452,Z2284,Z2284⟩,⟨Z3866,Z7220,Z3866,Z3866⟩⟩,⟨⟨(R u77 Z679 77),(R Z5296 u112 112),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1649,(R Z5748 u117 117),Z1649,Z1649⟩,⟨Z2669,Z6672,Z2669,Z2669⟩,⟨(R (R Z4498 u100 100) u117 117),(R (R Z7595 u28 28) u116 116),(R (R Z4498 u100 100) u117 117),(R (R Z4498 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4824,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5423 u27 27) u91 91),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1919 u69 69),(R Z6024 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z3020 57),(R Z6861 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,Z4950,Z387,Z387⟩,⟨(R u7 Z1135 7),Z5519,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6228 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3427,Z7024,Z3427,Z3427⟩⟩,⟨⟨Z559,(R (R Z5209 u27 27) u91 91),Z559,Z559⟩,⟨(R Z1336 u94 94),(R Z5647 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6506,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z4071,Z7274,Z4071,Z4071⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z5321 u27 27) u91 91),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u65 Z1695 65),Z5780,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6724,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4634 u117 117),(R Z7649 u28 28),(R Z4634 u117 117),(R Z4634 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4723,(R Z7737 u28 28),(R u65 Z22 65)⟩,⟨Z798,(R Z5355 u100 100),Z798,Z798⟩,⟨Z1746,(R Z5841 u112 112),Z1746,Z1746⟩,⟨(R (R Z2875 u117 117) u127 127),Z6763,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z293,Z4853,Z293,Z293⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5449 u27 27) u91 91) u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1975 u110 110),Z6076,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3195 126),Z6893,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z461,Z4986,Z461,Z461⟩,⟨Z1182,Z5575,Z1182,Z1182⟩,⟨(R u107 Z2226 107),Z6358,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3546,(R Z7105 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z590,Z5245,Z590,Z590⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R Z5689 u100 100) u112 112) u117 117),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6566 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4315 u27 27) u91 91),(R Z7447 u28 28),(R (R Z4315 u27 27) u91 91),(R (R Z4315 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4777 u112 112),(R Z7767 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z5377,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1789 u43 43),Z5956,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2940 57),(R Z6804 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4887 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1051,(R (R (R Z5469 u27 27) u91 91) u117 117),Z1051,Z1051⟩,⟨(R u71 Z2022 71),(R Z6132 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,Z6940,Z3318,Z3318⟩⟩,⟨⟨Z483,(R Z5017 u117 117),Z483,Z483⟩,⟨Z1222,Z5603,Z1222,Z1222⟩,⟨Z2256,Z6416,Z2256,Z2256⟩,⟨Z3668,(R Z7161 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u77 Z644 77),Z5271,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5715,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2655,Z6628,Z2655,Z2655⟩,⟨Z4450,(R (R Z7529 u28 28) u116 116),Z4450,Z4450⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4799 u27 27) u91 91),(R Z7817 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z5405,Z899,Z899⟩,⟨Z1838,Z5994,Z1838,Z1838⟩,⟨(R u121 Z2959 121),(R Z6837 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4931,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,(R (R Z5496 u27 27) u91 91),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6194 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3378,(R Z6995 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u107 Z523 107),(R Z5051 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1279 121),(R Z5632 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6464,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3974,Z7229,Z3974,Z3974⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5303 u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1653 u94 94),(R Z5764 u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2677,(R Z6702 u116 116),Z2677,Z2677⟩,⟨Z4531,(R Z7610 u116 116),Z4531,Z4531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z943 u27 27),(R (R (R Z5427 u27 27) u91 91) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6032,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6867 u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4955 u27 27) u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1143 7),(R (R Z5528 u100 100) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2171,Z6304,Z2171,Z2171⟩,⟨Z3470,Z7040,Z3470,Z3470⟩⟩,⟨⟨Z573,(R (R Z5214 u27 27) u91 91),Z573,Z573⟩,⟨(R Z1340 u94 94),(R (R Z5656 u100 100) u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6522,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4103,(R Z7292 u116 116),Z4103,Z4103⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5325 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5786,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2815 126),Z6735,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4655 u112 112),Z7656,(R Z4655 u112 112),(R Z4655 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4675,(R Z7693 u28 28),(R u1 Z7 1)⟩,⟨Z774,Z5341,Z774,Z774⟩,⟨Z1717,(R Z5824 u117 117),Z1717,Z1717⟩,⟨Z2826,Z6742,Z2826,Z2826⟩⟩,⟨⟨Z268,(R Z4838 u100 100),Z268,Z268⟩,⟨(R u84 Z997 84),(R (R Z5435 u27 27) u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6046,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6879 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4961 u27 27) u91 91),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u71 Z1158 71),(R Z5547 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2187 u110 110),Z6318,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3498,(R Z7051 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z578,(R (R Z5220 u27 27) u91 91),Z578,Z578⟩,⟨(R u84 Z1435 84),(R Z5664 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),(R Z6534 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4246,Z7416,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4739 u100 100),(R (R Z7746 u28 28) u116 116),(R u65 Z31 65)⟩,⟨(R Z808 u112 112),(R Z5361 u100 100),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1759 u100 100),(R Z5853 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6784,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z302 7),Z4862,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,(R (R Z5456 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z6094 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z6899 u116 116),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z469,(R Z4996 u100 100),Z469,Z469⟩,⟨(R Z1205 u20 20),Z5584,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2235 107),Z6374,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3633,(R Z7126 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z595,(R Z5252 u100 100),Z595,Z595⟩,⟨(R Z1495 u94 94),(R Z5695 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2608 u116 116),Z6592,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R (R (R Z4342 u27 27) u91 91) u112 112),Z7457,(R (R (R Z4342 u27 27) u91 91) u112 112),(R (R (R Z4342 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4784 u27 27) u91 91),(R Z7780 u116 116),(R u65 Z63 65)⟩,⟨Z859,Z5391,Z859,Z859⟩,⟨(R u107 Z1808 107),Z5970,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6812,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4894 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5483 u27 27) u91 91),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z6154,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨Z3326,Z6965,Z3326,Z3326⟩⟩,⟨⟨Z488,Z5033,Z488,Z488⟩,⟨(R u84 Z1227 84),(R Z5610 u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2261,Z6434,Z2261,Z2261⟩,⟨Z3795,Z7195,Z3795,Z3795⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5287,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5734 u112 112) u117 117),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2661 u116 116),(R Z6646 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4463,Z7587,Z4463,Z4463⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4805 u27 27) u91 91),(R Z7838 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),(R Z5412 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1888,Z6006,Z1888,Z1888⟩,⟨(R u121 Z2964 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4940 u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1123 u94 94),(R (R (R Z5503 u27 27) u91 91) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z6206,Z2136,Z2136⟩,⟨Z3388,Z7009,Z3388,Z3388⟩⟩,⟨⟨Z547,Z5197,Z547,Z547⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5638,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u77 Z2336 77),(R Z6488 u116 116),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R Z4022 u112 112),(R Z7248 u28 28),(R Z4022 u112 112),(R Z4022 u112 112)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5313 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5771 u112 112),Z1659,Z1659⟩,⟨(R Z2689 u20 20),Z6714,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4562 u112 112),Z7629,(R Z4562 u112 112),(R Z4562 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4687,(R Z7710 u116 116),(R u1 Z14 1)⟩,⟨Z780,Z5346,Z780,Z780⟩,⟨Z1726,Z5829,Z1726,Z1726⟩,⟨(R u63 Z2839 63),Z6751,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z272,(R Z4843 u100 100),Z272,Z272⟩,⟨(R u84 Z1002 84),(R (R (R Z5439 u27 27) u91 91) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1954 104),Z6056,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z3118 u116 116),Z6886,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z440,Z4973,Z440,Z440⟩,⟨(R u71 Z1167 71),Z5563,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2219 107),Z6338,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3505,Z7075,Z3505,Z3505⟩⟩,⟨⟨Z582,(R Z5235 u100 100),Z582,Z582⟩,⟨Z1439,(R (R Z5668 u100 100) u117 117),Z1439,Z1439⟩,⟨(R u121 Z2547 121),(R Z6546 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4274,(R Z7432 u116 116),Z4274,Z4274⟩⟩⟩,⟨⟨⟨Z35,(R Z4747 u117 117),(R Z7753 u28 28),Z35⟩,⟨(R u1 Z814 1),Z5368,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z5858 u117 117),Z1763,Z1763⟩,⟨(R u104 Z2912 104),Z6789,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z308 7),Z4866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1030,(R (R (R Z5460 u27 27) u91 91) u117 117),Z1030,Z1030⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6114,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z6906,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z476,(R Z5000 u100 100),Z476,Z476⟩,⟨Z1212,(R (R Z5591 u100 100) u112 112),Z1212,Z1212⟩,⟨(R u107 Z2239 107),(R Z6394 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3644,Z7137,Z3644,Z3644⟩⟩,⟨⟨(R u77 Z626 77),(R Z5256 u100 100),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1581,(R Z5700 u100 100),Z1581,Z1581⟩,⟨Z2613,Z6602,Z2613,Z2613⟩,⟨(R Z4407 u117 117),(R Z7472 u116 116),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4791,Z7797,(R u65 Z67 65)⟩,⟨(R Z885 u20 20),(R Z5397 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1822,Z5980,Z1822,Z1822⟩,⟨(R u121 Z2952 121),Z6818,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4899 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,(R (R (R Z5488 u27 27) u91 91) u112 112),Z1079,Z1079⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),(R Z6164 u116 116),(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨Z3355,Z6979,Z3355,Z3355⟩⟩,⟨⟨Z492,(R Z5039 u112 112),Z492,Z492⟩,⟨(R u57 Z1242 57),Z5615,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2271 107),Z6446,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3824,Z7204,Z3824,Z3824⟩⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R Z5292 u112 112),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1639,(R Z5739 u117 117),Z1639,Z1639⟩,⟨Z2665,Z6664,Z2665,Z2665⟩,⟨(R (R Z4486 u100 100) u112 112),(R Z7591 u28 28),(R (R Z4486 u100 100) u112 112),(R (R Z4486 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4809 u27 27) u91 91) u117 117),(R Z7852 u116 116),Z163⟩,⟨Z909,(R (R (R Z5419 u27 27) u91 91) u100 100),Z909,Z909⟩,⟨Z1898,Z6018,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6856,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4947,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u94 94),Z5513,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6222,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3422,(R Z7020 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z553,Z5202,Z553,Z553⟩,⟨Z1317,(R Z5643 u117 117),Z1317,Z1317⟩,⟨(R u63 Z2404 63),Z6500,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z4038,Z7265,Z4038,Z4038⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5317 u27 27) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5776,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6719,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4622 u112 112),(R Z7641 u116 116),(R Z4622 u112 112),(R Z4622 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4703,Z7729,(R u1 Z18 1)⟩,⟨Z790,Z5350,Z790,Z790⟩,⟨Z1736,(R Z5838 u112 112),Z1736,Z1736⟩,⟨(R (R Z2872 u117 117) u127 127),Z6757,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z290,(R Z4847 u100 100),Z290,Z290⟩,⟨(R u84 Z1010 84),(R (R (R Z5446 u27 27) u91 91) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1963 104),(R Z6064 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z3123 u116 116),Z6890,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z453,Z4981,Z453,Z453⟩,⟨(R u71 Z1174 71),(R Z5570 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2223 107),Z6348,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3521,Z7084,Z3521,Z3521⟩⟩,⟨⟨Z587,(R Z5240 u112 112),Z587,Z587⟩,⟨Z1458,(R Z5684 u100 100),Z1458,Z1458⟩,⟨Z2576,(R Z6560 u28 28),Z2576,Z2576⟩,⟨(R Z4299 u117 117),(R Z7444 u28 28),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4771,(R Z7763 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z5374,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z5866,Z1771,Z1771⟩,⟨(R u104 Z2924 104),Z6798,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4883 u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,(R (R (R Z5466 u27 27) u91 91) u112 112),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z6126,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3305 126),Z6935,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z480,Z5010,Z480,Z480⟩,⟨(R u84 Z1219 84),(R Z5596 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2253,Z6408,Z2253,Z2253⟩,⟨Z3651,Z7151,Z3651,Z3651⟩⟩,⟨⟨(R u77 Z632 77),Z5266,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5710 u112 112),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2632,Z6620,Z2632,Z2632⟩,⟨(R Z4422 u100 100),(R Z7510 u116 116),(R Z4422 u100 100),(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4795 u117 117),Z7802,(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R Z5401 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1832,Z5988,Z1832,Z1832⟩,⟨(R u121 Z2956 121),Z6831,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4926,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z5492 u27 27) u91 91) u112 112),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2115 121),Z6184,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,(R Z6990 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5045,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u121 Z1268 121),(R Z5628 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2294 u100 100) u112 112),(R Z6454 u28 28),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3868,(R Z7225 u116 116),Z3868,Z3868⟩⟩,⟨⟨(R u77 Z680 77),Z5298,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1650,Z5750,Z1650,Z1650⟩,⟨Z2671,Z6690,Z2671,Z2671⟩,⟨(R Z4502 u100 100),(R Z7596 u28 28),(R Z4502 u100 100),(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4826 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z940 u20 20),(R (R (R Z5424 u27 27) u91 91) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6026,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6862,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4952 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R Z5522 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6232,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3428,(R Z7025 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z561,(R (R (R Z5210 u27 27) u91 91) u100 100),Z561,Z561⟩,⟨(R Z1337 u94 94),(R Z5648 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2461,Z6508,Z2461,Z2461⟩,⟨Z4082,(R Z7276 u116 116),Z4082,Z4082⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z5322 u27 27) u91 91),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u65 Z1698 65),Z5781,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2809 126),Z6725,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4643,(R (R Z7650 u28 28) u116 116),Z4643,Z4643⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4734,(R (R Z7739 u28 28) u116 116),(R u65 Z23 65)⟩,⟨Z801,(R (R Z5356 u100 100) u112 112),Z801,Z801⟩,⟨Z1755,(R Z5845 u112 112),Z1755,Z1755⟩,⟨(R Z2876 u127 127),Z6780,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4855 u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R (R Z5450 u27 27) u91 91) u100 100) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,Z6080,Z1977,Z1977⟩,⟨(R u126 Z3197 126),Z6894,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z462,(R Z4987 u117 117),Z462,Z462⟩,⟨Z1184,(R Z5577 u117 117),Z1184,Z1184⟩,⟨(R u107 Z2230 107),Z6360,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3547,Z7107,Z3547,Z3547⟩⟩,⟨⟨Z591,(R Z5247 u100 100),Z591,Z591⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R Z5690 u100 100) u112 112),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6568 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4319 u27 27) u91 91),(R Z7449 u28 28),(R (R Z4319 u27 27) u91 91),(R (R Z4319 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4778,(R (R Z7768 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z5378 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u43 43),Z5958,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2941 57),(R Z6808 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4889,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1054,(R (R Z5470 u27 27) u91 91),Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z6136,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,(R Z6944 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z484,Z5018,Z484,Z484⟩,⟨Z1223,(R Z5604 u117 117),Z1223,Z1223⟩,⟨Z2257,Z6418,Z2257,Z2257⟩,⟨Z3725,(R Z7170 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5273 u117 117),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1606,(R Z5728 u117 117),Z1606,Z1606⟩,⟨Z2657,Z6632,Z2657,Z2657⟩,⟨(R Z4453 u117 117),(R Z7568 u28 28),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4800 u27 27) u91 91),(R Z7821 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),Z5406,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R Z6839 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4932,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,(R (R Z5497 u27 27) u91 91),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6196 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3382,(R Z6997 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u107 Z526 107),(R Z5052 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1280 121),(R Z5633 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6468,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3998,(R Z7238 u28 28),Z3998,Z3998⟩⟩,⟨⟨Z705,Z5304,Z705,Z705⟩,⟨(R Z1654 u94 94),Z5766,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2678,Z6708,Z2678,Z2678⟩,⟨(R Z4538 u117 117),Z7614,(R Z4538 u117 117),(R Z4538 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4832,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z5429 u27 27) u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1924,Z6034,Z1924,Z1924⟩,⟨Z3071,Z6868,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4956 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1145 7),(R Z5530 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z6308,Z2177,Z2177⟩,⟨Z3471,Z7042,Z3471,Z3471⟩⟩,⟨⟨Z574,(R (R (R Z5215 u27 27) u91 91) u112 112),Z574,Z574⟩,⟨(R u84 Z1431 84),(R Z5657 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6524,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4106 u117 117),(R Z7401 u28 28),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5333 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5817 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),Z6737,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4658 u112 112) u117 117),(R Z7658 u116 116),(R (R Z4658 u112 112) u117 117),(R (R Z4658 u112 112) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37148 ok37148)
