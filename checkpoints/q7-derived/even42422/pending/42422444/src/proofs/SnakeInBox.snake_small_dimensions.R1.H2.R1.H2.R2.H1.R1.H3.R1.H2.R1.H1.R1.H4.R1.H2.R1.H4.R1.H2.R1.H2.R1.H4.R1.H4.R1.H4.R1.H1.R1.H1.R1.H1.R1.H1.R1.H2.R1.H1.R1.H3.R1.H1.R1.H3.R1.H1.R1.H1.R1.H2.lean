import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28186 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630469643) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 868438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 999887084514967560) (lf 13893198023) (lf 13893198023)) (node (lf 1007723) (lf 7674737335355692335136) (lf 1007723) (lf 1007723))) (node (node (lf 95118293049477) (lf 1026943867054456856) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819259543) (lf 138000521592844) (lf 12819259543) (lf 12819259543)) (node (lf 15101304989) (lf 130856380121096) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 7674737340853250474026) (lf 3244321) (lf 3244321))) (node (node (lf 10671546515) (lf 1008908577555300404) (lf 10671546515) (lf 10671546515)) (node (lf 15235326147) (lf 1103509462792863776) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041038983332) (lf 7674566191972782178324) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359067) (lf 8560226107782356140102) (lf 3359067) (lf 3359067))) (node (node (lf 87045020344130017658339344) (lf 8412724209487914467392) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128107132035269) (lf 1130514570432561222) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944145) (lf 7674584207470803320854) (lf 7449944145) (lf 7449944145)) (lf 136348502523928))) (node (node (node (lf 1335431) (lf 85767544340504) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 9150621013826612281444) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 1071947978161569800) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007229) (lf 118759068303396) (lf 2007229) (lf 2007229))) (node (node (lf 1695903) (lf 85767544537116) (lf 1695903) (lf 1695903)) (node (lf 12685107371) (lf 138000521658388) (lf 12685107371) (lf 12685107371)) (node (lf 1843297) (lf 8191020978444014092300) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 936857585956028486) (lf 3391797) (lf 3391797))) (node (node (lf 102265185861778) (lf 1026932871938015284) (lf 102265185861778) (lf 102265185861778)) (node (lf 125907571876035) (lf 1103490771497566246) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 8191102047635353419796) (lf 131407143526567) (lf 131407143526567)) (lf 3539301)) (node (node (lf 1335331) (lf 1026930672914841672) (lf 1335331) (lf 1335331)) (node (lf 120410416439491) (lf 1130534363252768862) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 999895884366594070) (lf 679987) (lf 679987)) (lf 900814492534374444))) (node (node (node (lf 4630814725) (lf 5637570584) (lf 4630814725) (lf 4630814725)) (node (lf 7449468971) (lf 82471626653704) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 104465953177608) (lf 14698569923) (lf 14698569923)) (node (lf 3514795) (lf 8781695104366632828964) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 1026906483659014172) (lf 1204243) (lf 1204243)) (node (lf 12953575583) (lf 1130534358286712852) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441441) (lf 8560036924712169029644) (lf 141302345441441) (lf 141302345441441)) (node (lf 3473729) (lf 1071964475802632260) (lf 3473729) (lf 3473729))) (node (node (lf 12684861589) (lf 1117018059967332404) (lf 12684861589) (lf 12684861589)) (node (lf 98530627489893313900199942) (lf 134702926528574) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032805) (lf 7305793440084505690132) (lf 8121032805) (lf 8121032805)) (lf 3424633)) (node (node (lf 1351717) (lf 1026932872340865100) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 720657306387382280) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 8560181045397803286550) (lf 1728691) (lf 1728691)) (lf 864793387331960843))) (node (node (node (lf 1677795333) (lf 109956800512024) (lf 1677795333) (lf 1677795333)) (node (lf 1466515) (lf 138002265882632) (lf 1466515) (lf 1466515)) (node (lf 16644776136) (lf 118760409694216) (lf 16644776136) (lf 16644776136)) (node (lf 3326223) (lf 1071957877524906022) (lf 3326223) (lf 3326223))) (node (node (lf 46732801155093) (lf 8265006130714777223212) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115557105825) (lf 1130517865746268182) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731139018789) (lf 8191264172823892541452) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244363) (lf 7305793463174249873470) (lf 3244363) (lf 3244363))) (node (node (lf 6375858207) (lf 12482936890) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 134703463465030) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076604459) (lf 8781587009179482718228) (lf 61030076604459) (lf 61030076604459)) (lf 112159246352395)) (node (node (lf 10847144907794593103878) (lf 125351439925332) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898083468) (lf 96767089754120) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988264583272) (lf 7674593220167616217120) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 112159246434380)))) (node (node (node (node (lf 155659) (lf 1117018060974129252) (lf 155659) (lf 155659)) (node (lf 102266125508770) (lf 125358956118106) (lf 102266125508770) (lf 102266125508770)) (node (lf 16040714439) (lf 882795691481792520) (lf 16040714439) (lf 16040714439)) (node (lf 2056379) (lf 8560226086891635212320) (lf 2056379) (lf 2056379))) (node (node (lf 774704907479523460) (lf 15301640216) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 855785096216887446) (lf 1130517865075179532) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332690034767) (lf 5903624713299868942348) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 114361558761552) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768329) (lf 918839882200645684) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161633475) (lf 134702523777060) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 792723704303091732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 1044953874765250640) (lf 3539291) (lf 3539291))) (node (node (lf 106113677910173) (lf 1035933474525855808) (lf 106113677910173) (lf 106113677910173)) (node (lf 972891882211819716) (lf 1130525565549002822) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 24696914000) (lf 7231871356900223533078) (lf 24696914000) (lf 24696914000)) (lf 85765396856843))) (node (node (node (lf 1597603) (lf 1035913683047514136) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 15435907174) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085524113) (lf 891806189405683720) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445858999802391134396) (lf 891813892295540772) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 2214731789) (lf 10469408796) (lf 2214731789) (lf 2214731789)) (node (lf 9224227824150620029098) (lf 1103486372243030036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025212121) (lf 7231799293808627335180) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522869) (lf 1044949474571255888) (lf 3522869) (lf 3522869))) (node (node (lf 119859250970770) (lf 125351037141044) (lf 119859250970770) (lf 119859250970770)) (node (lf 125907571875973) (lf 134701986955306) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 101166882127892) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 3422871587) (lf 126457259802696) (lf 3422871587) (lf 3422871587)) (node (lf 119860459299010) (lf 675616911396012040) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007267) (lf 936849887629803542) (lf 2007267) (lf 2007267)) (lf 11543085067))) (node (node (node (lf 11074183301) (lf 426008) (lf 11074183301) (lf 11074183301)) (node (lf 106114751766673) (lf 134701180551176) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287650685304900) (lf 114361557975048) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3260681) (lf 936845490657034278) (lf 3260681) (lf 3260681))) (node (node (lf 10134659219) (lf 9150611967044938924060) (lf 10134659219) (lf 10134659219)) (node (lf 21475369022) (lf 1130493676490096662) (lf 21475369022) (lf 21475369022)) (node (lf 9445746397716005126304) (lf 101166882062348) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195205) (lf 1044943977549987910) (lf 3195205) (lf 3195205))) (node (node (lf 88521223348365) (lf 16643981364) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007083520195) (lf 138001998282822) (lf 127007083520195) (lf 127007083520195)) (node (lf 7047258185) (lf 8191237155624174780436) (lf 7047258185) (lf 7047258185)) (lf 3539321)) (node (node (lf 55528894341157) (lf 1117004865827848268) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301381) (lf 101165002031112) (lf 121510062301381) (lf 121510062301381)) (node (lf 958549) (lf 8560226081394077073430) (lf 958549) (lf 958549)) (lf 12482723851))) (node (node (node (lf 79791760533807327459983364) (lf 1026932871938015256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1387172460461703188) (lf 16846094344) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765696389844703002698) (lf 118760543928328) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227927) (lf 7674737338654227218470) (lf 3227927) (lf 3227927))) (node (node (lf 85771907383428) (lf 1116987273641623596) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197630113) (lf 1130534358420930582) (lf 141300197630113) (lf 141300197630113)) (node (lf 13134604253569890156580) (lf 7231799298206673846292) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3178833) (lf 7453376426261984362564) (lf 3178833) (lf 3178833))) (node (node (lf 14966595743) (lf 9150611983537613340730) (lf 14966595743) (lf 14966595743)) (node (lf 57729259970569) (lf 14497022075) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 6051252714582900473878) (lf 15906676909) (lf 15906676909)) (lf 9060122648)) (node (node (lf 7046750245) (lf 136347495776340) (lf 7046750245) (lf 7046750245)) (node (lf 6376005711) (lf 936831191234035720) (lf 6376005711) (lf 6376005711)) (node (lf 141303956300009) (lf 882802294725836832) (lf 141303956300009) (lf 141303956300009)) (lf 123154362794068)))) (node (node (node (node (lf 548883) (lf 868363) (lf 548883) (lf 548883)) (node (lf 1351104630041640972) (lf 136354072559706) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750395977) (lf 1071946878649925640) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056413) (lf 828753601907441700) (lf 2056413) (lf 2056413))) (node (node (lf 385041) (lf 774704901304713244) (lf 385041) (lf 385041)) (node (lf 1107989974287171734) (lf 1103469879568367636) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123710025195727) (lf 792714907673067532) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 130854233178222) (lf 3457321) (lf 3457321))) (node (node (lf 1261025489527668744) (lf 918844280247222324) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 46734143692867) (lf 1130496976098770982) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608643271) (lf 972867689397911572) (lf 128108608643271) (lf 128108608643271)) (lf 3342687)) (node (node (lf 123705863938193) (lf 918844280784126024) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 1130531063375659082) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 792727002972241942) (lf 974947) (lf 974947)) (lf 1008892087498440732))) (node (node (node (lf 1409359877) (lf 837764092583575576) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 16443179131) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322190992) (lf 12349472776) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303889002688) (lf 1044936279626416164) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 5436088337) (lf 864776895999770652) (lf 5436088337) (lf 5436088337)) (node (lf 12953559213) (lf 1130512368053829652) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179297) (lf 8559964867118130970636) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506491) (lf 1071984266475061352) (lf 3506491) (lf 3506491))) (node (node (lf 156132798865428) (lf 125351037157428) (lf 156132798865428) (lf 156132798865428)) (node (lf 8412634141899923931268) (lf 1130512369530224682) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 1044931880506163220) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3482023)) (node (node (lf 12013838499) (lf 1026932871938080844) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 101164465094664) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 7305793441184017317910) (lf 2023651) (lf 2023651)) (lf 109960223064116))) (node (node (node (lf 1105927) (lf 1008908577555300376) (lf 1105927) (lf 1105927)) (node (lf 105564995944592) (lf 16845766664) (lf 105564995944592) (lf 105564995944592)) (node (lf 47834326425623) (lf 130854232637448) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 855785095410728998) (lf 3244301) (lf 3244301))) (node (node (lf 1237139) (lf 837764092583641132) (lf 1237139) (lf 1237139)) (node (lf 106115691421873) (lf 138000521674774) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181475939) (lf 999895883695505420) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 118761215950928) (lf 3227975) (lf 3227975))) (node (node (lf 103914386137229) (lf 900822187169611834) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035937878814244998) (lf 138002669371472) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835916005) (lf 8191246162823429537812) (lf 136904835916005) (lf 136904835916005)) (lf 3391869)) (node (node (lf 125355869642914) (lf 125351037157460) (lf 125355869642914) (lf 125355869642914)) (node (lf 130306155323533) (lf 909808493555515400) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 828752502127362080) (lf 2023543) (lf 2023543)) (lf 12886007872))) (node (node (node (lf 1155085) (lf 125351037141016) (lf 1155085) (lf 1155085)) (node (lf 12416606375) (lf 127551604064264) (lf 12416606375) (lf 12416606375)) (node (lf 14967070931) (lf 118760812396552) (lf 14967070931) (lf 14967070931)) (node (lf 3408153) (lf 8781695105466144456742) (lf 3408153) (lf 3408153))) (node (node (lf 85771907383428) (lf 11543429164) (lf 85771907383428) (lf 85771907383428)) (node (lf 9445602263833815416992) (lf 138000521756704) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307766132933) (lf 8191029990041315360788) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375445) (lf 972891881875308612) (lf 3375445) (lf 3375445))) (node (node (lf 12819095703) (lf 109964048269376) (lf 12819095703) (lf 12819095703)) (node (lf 12101532530700077006856) (lf 1130512370872401982) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449960527) (lf 7305631311597431685142) (lf 7449960527) (lf 7449960527)) (lf 109960223064088)) (node (node (lf 1333122666856742920) (lf 14630469718) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 7449731147) (lf 738678302235164680) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185273) (lf 1044931881311469600) (lf 141303956185273) (lf 141303956185273)) (lf 688139)))) (node (node (node (node (lf 1204357) (lf 85765396856856) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 126458870415456) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416017) (lf 936839987327189000) (lf 5436416017) (lf 5436416017)) (node (lf 2105565) (lf 101166882258980) (lf 2105565) (lf 2105565))) (node (node (lf 1302673) (lf 8412490002516081475612) (lf 1302673) (lf 1302673)) (node (lf 1531963) (lf 1130493676355878932) (lf 1531963) (lf 1531963)) (node (lf 123160269373598) (lf 7305577262904345001996) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391789) (lf 936856486444400708) (lf 3391789) (lf 3391789))) (node (node (lf 12550643859) (lf 13422362676) (lf 12550643859) (lf 12550643859)) (node (lf 46734143692805) (lf 134702523793446) (lf 46734143692805) (lf 46734143692805)) (node (lf 135805324288199) (lf 828753600833699860) (lf 135805324288199) (lf 135805324288199)) (lf 3391845)) (node (node (lf 1008894837821505680) (lf 1026930672914825288) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99740291179273090748661770) (lf 1130534362313244752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007699) (lf 855780696290476054) (lf 1007699) (lf 1007699)) (lf 10469212171))) (node (node (node (lf 2483134469) (lf 1026915279751708696) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 81372115009544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 14496956424) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 8560181053094384680996) (lf 3260675) (lf 3260675))) (node (node (lf 11879587985) (lf 109961632350236) (lf 11879587985) (lf 11879587985)) (node (lf 11732417495893935505438) (lf 118757188919316) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709890961569) (lf 7305649320498383061004) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309887) (lf 936856486981271620) (lf 3309887) (lf 3309887))) (node (node (lf 10805813389) (lf 1117012562409111604) (lf 10805813389) (lf 10805813389)) (node (lf 1630279) (lf 1130531061228175402) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 118759605043220) (lf 1908841) (lf 1908841)) (lf 3506547)) (node (node (lf 15235080355) (lf 13690912844) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920104460) (lf 936825693675814920) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056403) (lf 8560172038198548529174) (lf 2056403) (lf 2056403)) (lf 126452897726516))) (node (node (node (lf 581639) (lf 1035933474257109016) (lf 581639) (lf 581639)) (node (lf 3557187619) (lf 138001460477960) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930377) (lf 1044939574134423560) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211535) (lf 936849888703545382) (lf 3211535) (lf 3211535))) (node (node (lf 1728659) (lf 1116987273641361452) (lf 1728659) (lf 1728659)) (node (lf 141300197744817) (lf 1103489670912180246) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 909828289194442764) (lf 15504007363) (lf 15504007363)) (node (lf 3408201) (lf 127557845844072) (lf 3408201) (lf 3408201))) (node (node (lf 4228128799) (lf 112162668904506) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 134705745100904) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080093924) (lf 8560199058696801173524) (lf 136355080093924) (lf 136355080093924)) (lf 3506557)) (node (node (lf 125355869642884) (lf 1117012562409111636) (lf 125355869642884) (lf 125355869642884)) (node (lf 8117504253868195217548) (lf 1044916484389896200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712130791) (lf 8560027928508030550048) (lf 16712130791) (lf 16712130791)) (lf 1008916276754251848))) (node (node (node (lf 81000834017446539126980612) (lf 123151745466392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16577454265) (lf 1130484879725854732) (lf 16577454265) (lf 16577454265)) (node (lf 15101305051) (lf 1044949469739221000) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 1044931881982558250) (lf 3490077) (lf 3490077))) (node (node (lf 10256524826167014998022) (lf 125355869110316) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033746499) (lf 1130514567882424352) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229124) (lf 792721505279803412) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490133) (lf 7674755370644922777670) (lf 3490133) (lf 3490133))) (node (node (lf 35736342732825) (lf 112163071557696) (lf 35736342732825) (lf 35736342732825)) (node (lf 119311039013063) (lf 1130534361105285182) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040902862) (lf 8560009908611962896406) (lf 16040902862) (lf 16040902862)) (lf 123154362794008)) (node (node (lf 58827026571307) (lf 125351439925334) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448523) (lf 882793492458504200) (lf 14027448523) (lf 14027448523)) (node (lf 9445854497302812360888) (lf 1044936279357980704) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 136348502523990))))) (node (node (node (node (node (lf 155653) (lf 1117015861950873696) (lf 155653) (lf 155653)) (node (lf 102815948431523) (lf 16643981398) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 1044923081459761160) (lf 14966972619) (lf 14966972619)) (node (lf 1007707) (lf 972886381901168672) (lf 1007707) (lf 1007707))) (node (node (lf 112710479093893) (lf 1035951066443415576) (lf 112710479093893) (lf 112710479093893)) (node (lf 12013854871) (lf 1130507969470382092) (lf 12013854871) (lf 12013854871)) (node (lf 14832738461) (lf 1044957166320730120) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 107764488994884) (lf 3277089) (lf 3277089))) (node (node (lf 86871553228934) (lf 1035930175722176564) (lf 86871553228934) (lf 86871553228934)) (node (lf 13624729795) (lf 1130534359092019232) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 972865490374623252) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 1044953874094161990) (lf 3440987) (lf 3440987))) (node (node (lf 87046200935750735069642768) (lf 123158187999296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128107668906181) (lf 1130517868967493702) (lf 128107668906181) (lf 128107668906181)) (node (lf 24696963176) (lf 972867689532129302) (lf 24696963176) (lf 24696963176)) (lf 1105944))) (node (node (node (lf 1597575) (lf 85767678558232) (lf 1597575) (lf 1597575)) (node (lf 103915728511141) (lf 126459138850916) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556937) (lf 96768432095240) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941725) (lf 1044931881579905060) (lf 1941725) (lf 1941725))) (node (node (lf 113260302041222) (lf 1008892084880834588) (lf 113260302041222) (lf 113260302041222)) (node (lf 105015911276715) (lf 134702523645972) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332689952801) (lf 8559955859918876213260) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 118760544796742) (lf 3424565) (lf 3424565))) (node (node (lf 119857371906194) (lf 1117004865827602484) (lf 119857371906194) (lf 119857371906194)) (node (lf 125907840311491) (lf 1130514568285077542) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 8560036929110215540756) (lf 127008828350631) (lf 127008828350631)) (lf 3359083)) (node (node (lf 2617548835) (lf 13422477384) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300482) (lf 1103512766159634536) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 111830139851395718072385586) (lf 1044931880640380950) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94563637493771))) (node (node (node (lf 10000375941) (lf 123151745187864) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 137998775795720) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 107764488110088) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 828755801064947750) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 1116978477548601372) (lf 1543675923) (lf 1543675923)) (node (lf 12819325087) (lf 1103469879702585366) (lf 12819325087) (lf 12819325087)) (node (lf 141302345375905) (lf 828755799320117260) (lf 141302345375905) (lf 141302345375905)) (node (lf 3506497) (lf 936857586492899398) (lf 3506497) (lf 3506497))) (node (node (lf 14832345237) (lf 15301640244) (lf 14832345237) (lf 14832345237)) (node (lf 98531217785703672605851654) (lf 138001461411902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258185) (lf 7453367392674450538516) (lf 7047258185) (lf 7047258185)) (lf 3449251)) (node (node (lf 3557138469) (lf 9150611993433217990732) (lf 3557138469) (lf 3557138469)) (node (lf 121509793849541) (lf 738671705165299720) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056518695862450) (lf 7674755344256643710998) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102263641767994))) (node (node (node (lf 1677860873) (lf 1026930672914726936) (lf 1677860873) (lf 1677860873)) (node (lf 12550824099) (lf 138002668584968) (lf 12550824099) (lf 12550824099)) (node (lf 136354476007624) (lf 999906875724562440) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227925) (lf 7305793449980110340134) (lf 3227925) (lf 3227925))) (node (node (lf 46732801187861) (lf 8412580083304722071596) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288670369) (lf 134704671146006) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604255219359170628) (lf 6051207677487115059220) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3375437) (lf 8191237178713918963774) (lf 3375437) (lf 3375437))) (node (node (lf 1319071) (lf 1008908577555529786) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 138002266783818) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355992209000575549514) (lf 1044953870738718740) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 85770966892568)) (node (node (lf 15503515811) (lf 1117018059967332436) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 101165136265224) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583272) (lf 972868789714862112) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 13690830855)))) (node (node (node (node (lf 286731) (lf 15301927012) (lf 286731) (lf 286731)) (node (lf 12483649698) (lf 126458467762266) (lf 12483649698) (lf 12483649698)) (node (lf 16040845519) (lf 936838887815544840) (lf 16040845519) (lf 16040845519)) (node (lf 25502367860) (lf 999917875270238240) (lf 25502367860) (lf 25502367860))) (node (node (lf 918820095555379332) (lf 15435874328) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1107989974287270054) (lf 1130525561656688652) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 105784551419033653416149022) (lf 6051198665889813790732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 14497022128) (lf 3260711) (lf 3260711))) (node (node (lf 18143619751945) (lf 1026926274868150324) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235375299) (lf 1103490771363348516) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365639) (lf 828752501322055700) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162463) (lf 8560289163674697580624) (lf 3162463) (lf 3162463))) (node (node (lf 123705863954589) (lf 126456722931776) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044949476249747652) (lf 1130534361642156102) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 958563) (lf 7674593214670058078230) (lf 958563) (lf 958563)) (lf 864776894657298443))) (node (node (node (lf 873787397950718084) (lf 1116978477548142616) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 130304007577741) (lf 136354877866086) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322191048) (lf 936842186350477320) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018081) (lf 936849888569327652) (lf 17249018081) (lf 17249018081))) (node (node (lf 5435957261) (lf 837755298235498524) (lf 5435957261) (lf 5435957261)) (node (lf 12953559227) (lf 1130507970007253012) (lf 12953559227) (lf 12953559227)) (node (lf 123710025212113) (lf 7305586270103599759372) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359035) (lf 127557845778536) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 136347495596084) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 138000521838634) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 891809493175287828) (lf 135805189808295) (lf 135805189808295)) (lf 3408241)) (node (node (lf 6644097059) (lf 13422641224) (lf 6644097059) (lf 6644097059)) (node (lf 119860593516738) (lf 738667307118723080) (lf 119860593516738) (lf 119860593516738)) (node (lf 2007251) (lf 118759605059606) (lf 2007251) (lf 2007251)) (lf 102263641554996))) (node (node (node (lf 13221666949) (lf 918836583665713176) (lf 13221666949) (lf 13221666949)) (node (lf 105564995944592) (lf 137999715434504) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531287650685304852) (lf 14497021960) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3326217) (lf 118759068319782) (lf 3326217) (lf 3326217))) (node (node (lf 1220755) (lf 126454307012636) (lf 1220755) (lf 1220755)) (node (lf 175926223028256) (lf 1130494776001740822) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746396616225063072) (lf 882802293383659532) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3227973) (lf 1071965575314260038) (lf 3227973) (lf 3227973))) (node (node (lf 103914654638229) (lf 8486367067296275890234) (lf 103914654638229) (lf 103914654638229)) (node (lf 127007486189767) (lf 134703731834954) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032777) (lf 8560172037099036901396) (lf 8121032777) (lf 8121032777)) (lf 3187075)) (node (node (lf 125905692565667) (lf 13691076684) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323589) (lf 855765297221763080) (lf 130306155323589) (lf 130306155323589)) (node (lf 958517) (lf 1071975468637208598) (lf 958517) (lf 958517)) (lf 900825487650652224))) (node (node (node (lf 106507) (lf 1117004865827602456) (lf 106507) (lf 106507)) (node (lf 11363716796102272647188) (lf 138003608223752) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558312547588464722) (lf 999907975236206600) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3277079) (lf 972886382303821862) (lf 3277079) (lf 3277079))) (node (node (lf 85771907383428) (lf 11543412780) (lf 85771907383428) (lf 85771907383428)) (node (lf 9445602264933595545776) (lf 1103472079396962336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134604255219358924836) (lf 7305586274501646270484) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3211601) (lf 7674737355146901635140) (lf 3211601) (lf 3211601))) (node (node (lf 1302679) (lf 125356808634426) (lf 1302679) (lf 1302679)) (node (lf 57729796874249) (lf 134705745166440) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 792721505414021142) (lf 15906480301) (lf 15906480301)) (lf 102263641554968)) (node (node (lf 7046750217) (lf 868436) (lf 7046750217) (lf 7046750217)) (node (lf 7449747535) (lf 118757322309640) (lf 7449747535) (lf 7449747535)) (node (lf 136905775456473) (lf 891809493980594208) (lf 136905775456473) (lf 136905775456473)) (lf 126452897726548)))) (node (node (node (node (lf 548899) (lf 16644104312) (lf 548899) (lf 548899)) (node (lf 164929764409380) (lf 1026943867457142880) (lf 164929764409380) (lf 164929764409380)) (node (lf 5436448841) (lf 96768163627016) (lf 5436448841) (lf 5436448841)) (node (lf 2056381) (lf 7674593222366639472676) (lf 2056381) (lf 2056381))) (node (node (lf 385055) (lf 7084324429206577840156) (lf 385055) (lf 385055)) (node (lf 1107989973884518550) (lf 720657312494387220) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123710025195679) (lf 828743704692031500) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 999903582692819006) (lf 3195179) (lf 3195179))) (node (node (lf 10671595667) (lf 109956800512052) (lf 10671595667) (lf 10671595667)) (node (lf 46734412161093) (lf 134701986922534) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643239) (lf 8191093040436098662420) (lf 128108608643239) (lf 128108608643239)) (lf 3490145)) (node (node (lf 123708011454621) (lf 9150503904843137646664) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829979623499) (lf 1130534361910591562) (lf 58829979623499) (lf 58829979623499)) (node (lf 974931) (lf 7305676347593705472022) (lf 974931) (lf 974931)) (lf 1026906486007955484))) (node (node (node (lf 2483101701) (lf 864785690750451736) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 137998104625160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322158224) (lf 104465416306696) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162371) (lf 7674728330355460833316) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 8486367050803601473564) (lf 10805715085) (lf 10805715085)) (node (lf 12953559197) (lf 1130514567077117972) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490641) (lf 828750301761896460) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162431) (lf 1044939579503476798) (lf 3162431) (lf 3162431))) (node (node (lf 156132798865420) (lf 136347495612468) (lf 156132798865420) (lf 156132798865420)) (node (lf 1026930679425286276) (lf 1130514568553513002) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 882806691967041556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506545)) (node (node (lf 15235063971) (lf 1117004865827668044) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 882782497342062600) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 7453367393773962166294) (lf 2023635) (lf 2023635)) (lf 9060384820))) (node (node (node (lf 73735) (lf 12482723864) (lf 73735) (lf 73735)) (node (lf 12886352016) (lf 16443179016) (lf 12886352016) (lf 12886352016)) (node (lf 52232641372183) (lf 882809985133166600) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 882806693175001126) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 864785690750517292) (lf 12013723795) (lf 12013723795)) (node (lf 106115691389105) (lf 134702523662358) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 1044931879969292300) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 999913478834339920) (lf 3260743) (lf 3260743))) (node (node (lf 8117414157133615890572) (lf 109963645616186) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035941177416278150) (lf 16443441328) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108608659657) (lf 8560181044298291658772) (lf 128108608659657) (lf 128108608659657)) (lf 3416479)) (node (node (lf 1026915284114751620) (lf 136347495612500) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 936830091722391560) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147495) (lf 7305649331493499338784) (lf 8121147495) (lf 8121147495)) (lf 12885426187))) (node (node (node (lf 42334217805837) (lf 7114227736) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416606359) (lf 138004279394312) (lf 12416606359) (lf 12416606359)) (node (lf 14967070923) (lf 1044946171204288520) (lf 14967070923) (lf 14967070923)) (node (lf 3424537) (lf 101166882308138) (lf 3424537) (lf 3424537))) (node (node (lf 10470203524) (lf 8412724198492798189612) (lf 10470203524) (lf 10470203524)) (node (lf 1597507) (lf 134702523744288) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 8559964871516177481748) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391829) (lf 8191291225207982391364) (lf 3391829) (lf 3391829))) (node (node (lf 14966579351) (lf 8265060184905422045248) (lf 14966579351) (lf 14966579351)) (node (lf 114912455614661) (lf 1130514569895690302) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927727) (lf 7674566193072293806102) (lf 7449927727) (lf 7449927727)) (lf 112159246352408)) (node (node (lf 162734700544008) (lf 1026943867054456918) (lf 162734700544008) (lf 162734700544008)) (node (lf 6375989319) (lf 747685501624123400) (lf 6375989319) (lf 6375989319)) (node (lf 141303956054201) (lf 882806692772347936) (lf 141303956054201) (lf 141303956054201)) (lf 123154362794070)))) (node (node (node (node (lf 1335429) (lf 837755296490422296) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 15033253984) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 118758396182536) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105533) (lf 855780697230000164) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 9150359765465805717532) (lf 1695889) (lf 1695889)) (node (lf 1414197357364863026) (lf 1103473178103300116) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1008928926708908190) (lf 7453151215494289850380) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 118760410579012) (lf 3457325) (lf 3457325))) (node (node (lf 14698127507) (lf 112155823800372) (lf 14698127507) (lf 14698127507)) (node (lf 55531042086981) (lf 101166210834470) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 7305658332095684329492) (lf 135805324288167) (lf 135805324288167)) (lf 3424613)) (node (node (lf 1008911880453079196) (lf 109958277005384) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 99740291233317385788735498) (lf 134705745428584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007667) (lf 882802294054748182) (lf 1007667) (lf 1007667)) (lf 94561490010123))) (node (node (node (lf 4630618117) (lf 1116987273641295896) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 137998641561608) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 122057602613256) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 8560199067492894195748) (lf 3318163) (lf 3318163))) (node (node (lf 14027071633) (lf 8412634117704157593628) (lf 14027071633) (lf 14027071633)) (node (lf 1432179870104141854) (lf 1130525562193559572) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 123709890896033) (lf 8560027917512914272268) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 118760410644548) (lf 3350935) (lf 3350935))) (node (node (lf 12684894365) (lf 14630469684) (lf 12684894365) (lf 12684894365)) (node (lf 47834058006599) (lf 1130534359763107882) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274597) (lf 999900282278887444) (lf 7047274597) (lf 7047274597)) (lf 3252619)) (node (node (lf 12013887651) (lf 9150566957436944203852) (lf 12013887651) (lf 12013887651)) (node (lf 1495237412451287052) (lf 118756651139080) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056371) (lf 7674737329858134196246) (lf 2056371) (lf 2056371)) (lf 136348502523956))) (node (node (node (lf 1237127) (lf 105560230330392) (lf 1237127) (lf 1237127)) (node (lf 3557187603) (lf 138001863180296) (lf 3557187603) (lf 3557187603)) (node (lf 136354476007624) (lf 891820483057057800) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244303) (lf 118759605190694) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 11543150636) (lf 1220629) (lf 1220629)) (node (lf 141300197744801) (lf 1103490770423824406) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007331) (lf 936849886958714892) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 130856380727406) (lf 3457353) (lf 3457353))) (node (node (lf 6375612447) (lf 1026922976333430842) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 134706147754094) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 972891878654083092) (lf 128108541542600) (lf 128108541542600)) (lf 3539325)) (node (node (lf 1368103) (lf 14630469716) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 1071938082556772360) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040055) (lf 792724804620042272) (lf 2040055) (lf 2040055)) (lf 1026930675263766600))) (node (node (node (lf 86321394720901) (lf 125351037157400) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416508055) (lf 1130491476795719692) (lf 12416508055) (lf 12416508055)) (node (lf 14832853197) (lf 1071971067906097160) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 882806693443436586) (lf 3522845) (lf 3522845))) (node (node (lf 84023517438318590189256710) (lf 126455380754476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13356277955) (lf 1130517866417356832) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 828750302298767380) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539285) (lf 8191264204709729747014) (lf 3539285) (lf 3539285))) (node (node (lf 53328528777241) (lf 12885590080) (lf 53328528777241) (lf 53328528777241)) (node (lf 128107132035271) (lf 1103496271069052996) (lf 128107132035271) (lf 128107132035271)) (node (lf 1958094) (lf 792723704437309462) (lf 1958094) (lf 1958094)) (lf 125353386082328)) (node (node (lf 58827831877675) (lf 1117018059967332438) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 891800691847462920) (lf 14027448519) (lf 14027448519)) (node (lf 9445854497302812229816) (lf 7305766425083811184672) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 1106006))))) (node (node (node (node (node (lf 548869) (lf 15033491552) (lf 548869) (lf 548869)) (node (lf 11544125602) (lf 1008926170412744794) (lf 11544125602) (lf 11544125602)) (node (lf 16040714443) (lf 96768029392904) (lf 16040714443) (lf 16040714443)) (node (lf 1007675) (lf 8560181050895361425440) (lf 1007675) (lf 1007675))) (node (node (lf 112711552835717) (lf 15033171992) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819161239) (lf 1130512367516958732) (lf 12819161239) (lf 12819161239)) (node (lf 1826911) (lf 1071984262045827080) (lf 1826911) (lf 1826911)) (node (lf 3293473) (lf 108864000622662) (lf 3293473) (lf 3293473))) (node (node (lf 18143619768341) (lf 1116994970222805044) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161600707) (lf 134701986906148) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 8191075026037589147668) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473755) (lf 8781650087062056714310) (lf 3473755) (lf 3473755))) (node (node (lf 87046201075363972919820304) (lf 8486529200181396406336) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128107668971721) (lf 134704671539270) (lf 128107668971721) (lf 128107668971721)) (node (lf 24696963152) (lf 8560027923010472411158) (lf 24696963152) (lf 24696963152)) (lf 774704906874748956))) (node (node (node (lf 1335443) (lf 1008892084880637976) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 15301689444) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 101166478606344) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941693) (lf 1071953479344177188) (lf 1941693) (lf 1941693))) (node (node (lf 1187857) (lf 1026906483658752028) (lf 1187857) (lf 1187857)) (node (lf 12819325099) (lf 101165002874900) (lf 12819325099) (lf 12819325099)) (node (lf 193520556818464) (lf 8781316788803793485836) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473717) (lf 1044943977013116998) (lf 3473717) (lf 3473717))) (node (node (lf 119859250970780) (lf 13690830900) (lf 119859250970780) (lf 119859250970780)) (node (lf 125907840344261) (lf 1103509463195516966) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941383) (lf 792727002838024212) (lf 135805726941383) (lf 135805726941383)) (lf 3441003)) (node (node (lf 2885984291) (lf 9150611991234194735176) (lf 2885984291) (lf 2885984291)) (node (lf 113263389532354) (lf 1130534363923857512) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023669) (lf 882806692101259286) (lf 2023669) (lf 2023669)) (lf 94567060389932))) (node (node (node (lf 11074117765) (lf 125351036878872) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 134700912082952) (lf 7449468967) (lf 7449468967)) (node (lf 119860928987282) (lf 108863999754248) (lf 119860928987282) (lf 119860928987282)) (node (lf 3211529) (lf 101166882275366) (lf 3211529) (lf 3211529))) (node (node (lf 3422724115) (lf 10469670940) (lf 3422724115) (lf 3422724115)) (node (lf 105565935583390) (lf 1130491477466808342) (lf 105565935583390) (lf 105565935583390)) (node (lf 9445746397716005191888) (lf 972870987395973132) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522881) (lf 118760544862278) (lf 3522881) (lf 3522881))) (node (node (lf 12684861581) (lf 15435874356) (lf 12684861581) (lf 12684861581)) (node (lf 98531217821735768226848774) (lf 134703329181764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 860261) (lf 7674728321559367811092) (lf 860261) (lf 860261)) (lf 3473785)) (node (node (lf 6778363941) (lf 125358016593996) (lf 6778363941) (lf 6778363941)) (node (lf 130305886871749) (lf 747678904554258440) (lf 130305886871749) (lf 130305886871749)) (node (lf 991349) (lf 972888580253368342) (lf 991349) (lf 991349)) (lf 102260219002891))) (node (node (node (lf 4899086345) (lf 13422362648) (lf 4899086345) (lf 4899086345)) (node (lf 12550824083) (lf 16443441160) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007624) (lf 1044942872669356040) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162391) (lf 7674728331454972461094) (lf 3162391) (lf 3162391))) (node (node (lf 46732801122309) (lf 109962706092076) (lf 46732801122309) (lf 46732801122309)) (node (lf 141300197695665) (lf 1130525562327777302) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604255219359170596) (lf 792716007721582612) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3457357) (lf 8560172060188781084734) (lf 3457357) (lf 3457357))) (node (node (lf 10805829783) (lf 12482953274) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874309) (lf 138002669437008) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355992207350703931434) (lf 1071975468502990868) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 94567060045848)) (node (node (lf 126455045701766) (lf 15301640276) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 882787994900283400) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161204) (lf 8191102054232423186464) (lf 206716307161204) (lf 206716307161204)) (lf 13690830859)))) (node (node (node (node (lf 548875) (lf 15301640203) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 1117012562409242714) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 118758261948424) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105595) (lf 8560289137286418513952) (lf 2105595) (lf 2105595))) (node (node (lf 918828891648401540) (lf 868376) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1107989974287270038) (lf 1103464382010146836) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12913153249393756454942) (lf 6124985642184786214924) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 122058140155998) (lf 3309863) (lf 3309863))) (node (node (lf 1261025489527685140) (lf 1035933474257109044) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1613893) (lf 1103509463061299236) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7305649324896429572116) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244383) (lf 8781695136252470034526) (lf 3244383) (lf 3244383))) (node (node (lf 123708011454623) (lf 12885770304) (lf 123708011454623) (lf 123708011454623)) (node (lf 1044953874766045382) (lf 1130517869235929162) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 958547) (lf 972868789043773462) (lf 958547) (lf 958547)) (lf 85770967351324))) (node (node (node (lf 1089541) (lf 10469212184) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 16643981418) (lf 103915460010125) (lf 103915460010125)) (node (lf 8265082710607389065360) (lf 118758664650760) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018049) (lf 118759605174308) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731785) (lf 9150422815860589019164) (lf 2214731785) (lf 2214731785)) (node (lf 12685107373) (lf 1103489670777962516) (lf 12685107373) (lf 12685107373)) (node (lf 123710025179345) (lf 7453160222693544607756) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440955) (lf 130856380661870) (lf 3440955) (lf 3440955))) (node (node (lf 18143888187405) (lf 688180) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878649893058) (lf 138001058709546) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266394310) (lf 936845489449074708) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441009)) (node (node (lf 11208532131) (lf 136352864600136) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 747674506507681800) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 1044936278686892054) (lf 2007219) (lf 2007219)) (lf 102258474123275))) (node (node (node (lf 13221798021) (lf 102260219002904) (lf 13221798021) (lf 13221798021)) (node (lf 12886352044) (lf 138000118136840) (lf 12886352044) (lf 12886352044)) (node (lf 12544308434414017740820) (lf 122058139484168) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178765) (lf 999895885440335910) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 10469851164) (lf 12013707411) (lf 12013707411)) (node (lf 21475368992) (lf 1130496975025029142) (lf 21475368992) (lf 21475368992)) (node (lf 1859683) (lf 891809492638416908) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 936859785516154954) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682645) (lf 7527172404258653405242) (lf 121506840682645) (lf 121506840682645)) (node (lf 927851487757353094) (lf 138002266718282) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 991337) (lf 7674737328758622568468) (lf 991337) (lf 991337)) (lf 3219847)) (node (node (lf 125905692565637) (lf 136353133035596) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 882786895388639240) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040053) (lf 8560289131788860375062) (lf 2040053) (lf 2040053)) (lf 105558753935371))) (node (node (node (lf 352267) (lf 13690830872) (lf 352267) (lf 352267)) (node (lf 1387172460461588500) (lf 127551201411080) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558312547387064394) (lf 1044943972181000200) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293463) (lf 972891879862042662) (lf 3293463) (lf 3293463))) (node (node (lf 10470203538) (lf 1026915279752052780) (lf 10470203538) (lf 10470203538)) (node (lf 9445602264933595545760) (lf 1130493677161185312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108474425541) (lf 7674521155976508391444) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 972886384317087812) (lf 3244369) (lf 3244369))) (node (node (lf 1564831) (lf 12483117114) (lf 1564831) (lf 1564831)) (node (lf 12101532530700077023300) (lf 138004280049768) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 130307430383788) (lf 828750302432985110) (lf 130307430383788) (lf 130307430383788)) (lf 102258473893899)) (node (node (lf 7046733833) (lf 16643981396) (lf 7046733833) (lf 7046733833)) (node (lf 5302214727) (lf 999881586956746760) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 936845490254381088) (lf 136905775325369) (lf 136905775325369)) (lf 136348502523988)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 164929764409356) (lf 125359358771296) (lf 164929764409356) (lf 164929764409356)) (node (lf 6510223437) (lf 101166210138120) (lf 6510223437) (lf 6510223437)) (node (lf 2105589) (lf 972868789983297572) (lf 2105589) (lf 2105589))) (node (node (lf 81605370723245044590002182) (lf 774704903452196892) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16711688377) (lf 1130491477332590612) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373646) (lf 7010429357724455305228) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244331) (lf 1044939578966605886) (lf 3244331) (lf 3244331))) (node (node (lf 12550660253) (lf 1026930672914726964) (lf 12550660253) (lf 12550660253)) (node (lf 55530505183301) (lf 138000521805862) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 8560027921910960783380) (lf 131407277777095) (lf 131407277777095)) (lf 3514795)) (node (node (lf 123708011454609) (lf 112163608428616) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979607107) (lf 118761215451216) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 972870988067061782) (lf 974899) (lf 974899)) (lf 1116978478555529244))) (node (node (node (lf 4630585349) (lf 94563637493784) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 81371712356360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229187940496) (lf 108863462883336) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195139) (lf 8560172045895129923620) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 105563585773596) (lf 11879456909) (lf 11879456909)) (node (lf 12684992669) (lf 1130517865612050452) (lf 12684992669) (lf 12684992669)) (node (lf 123710025113761) (lf 7305631306099873546252) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244351) (lf 891820490707484740) (lf 3244351) (lf 3244351))) (node (node (lf 156132597465100) (lf 704564) (lf 156132597465100) (lf 156132597465100)) (node (lf 1026932878448541828) (lf 1130517867088445482) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 891813891221798932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539313)) (node (node (lf 11476983971) (lf 13690896460) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 891789696731021320) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 7674728322658879438870) (lf 2023603) (lf 2023603)) (lf 9060401204))) (node (node (node (lf 188423) (lf 105558753935384) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 12349038600) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 891817184522125320) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326221) (lf 891813892429758502) (lf 3326221) (lf 3326221))) (node (node (lf 14161207443) (lf 94563637559340) (lf 14161207443) (lf 14161207443)) (node (lf 106115691389089) (lf 138001058545686) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369789635) (lf 882806691430170636) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 1044949475108126800) (lf 3293511) (lf 3293511))) (node (node (lf 1302559) (lf 8412634134196832010298) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 14496956539) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915977) (lf 7674755343157132083220) (lf 136904835915977) (lf 136904835915977)) (lf 3441021)) (node (node (lf 125355399856260) (lf 704596) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886822541) (lf 118757188075528) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 7674584212968361459744) (lf 8121147479) (lf 8121147479)) (lf 109960223162440))) (node (node (node (lf 80999653353768227677749252) (lf 136347495596056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819308711) (lf 138004682096648) (lf 12819308711) (lf 12819308711)) (node (lf 14698569931) (lf 118761215098888) (lf 14698569931) (lf 14698569931)) (node (lf 3522841) (lf 891809494651682858) (lf 3522841) (lf 3522841))) (node (node (lf 1237015) (lf 123156845821996) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 101165808181280) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 6051252713483388846100) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424597) (lf 8560226106682844512324) (lf 3424597) (lf 3424597))) (node (node (lf 14966841503) (lf 8486421113790339317824) (lf 14966841503) (lf 14966841503)) (node (lf 119310502125765) (lf 1130517868430622782) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076833839) (lf 972865490508840982) (lf 61030076833839) (lf 61030076833839)) (lf 9060384792)) (node (node (lf 162734700527624) (lf 123152416637014) (lf 162734700527624) (lf 162734700527624)) (node (lf 7449731143) (lf 96767760924680) (lf 7449731143) (lf 7449731143)) (node (lf 136904835801273) (lf 891813892027105312) (lf 136904835801273) (lf 136904835801273)) (lf 123151745466379)))) (node (node (node (node (lf 1597573) (lf 864776894657298456) (lf 1597573) (lf 1597573)) (node (lf 130304007577771) (lf 136354475212896) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858317001) (lf 999890383049900040) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007277) (lf 882802294994272292) (lf 2007277) (lf 2007277))) (node (node (lf 1302663) (lf 864776894657495068) (lf 1302663) (lf 1302663)) (node (lf 1414197357163462698) (lf 1130496974890811412) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 123160269275294) (lf 7674512144379207122956) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522861) (lf 999906881227702340) (lf 3522861) (lf 3522861))) (node (node (lf 14698373277) (lf 112155958018100) (lf 14698373277) (lf 14698373277)) (node (lf 97926090784102505085681668) (lf 138001058676774) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 7674593213570546450452) (lf 128108608413863) (lf 128108608413863)) (lf 3457381)) (node (node (lf 1008911880453079184) (lf 1117002666804412488) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 120410416455883) (lf 130856380227694) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 936845489583292438) (lf 811091) (lf 811091)) (lf 837764092583575563))) (node (node (node (lf 2483200005) (lf 11543085080) (lf 2483200005) (lf 2483200005)) (node (lf 3154468903) (lf 82471224000520) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 127555160834056) (lf 6107619411) (lf 6107619411)) (node (lf 3350935) (lf 972891879727824932) (lf 3350935) (lf 3350935))) (node (node (lf 14027202705) (lf 9150503880653881835548) (lf 14027202705) (lf 14027202705)) (node (lf 1432179320012783646) (lf 1103509461987557396) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 141302345441489) (lf 828753600296828940) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408193) (lf 999906881764573252) (lf 3408193) (lf 3408193))) (node (node (lf 14832378013) (lf 1026943867054456884) (lf 14832378013) (lf 14832378013)) (node (lf 56630687899719) (lf 16443179184) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274569) (lf 1044936278552674324) (lf 7047274569) (lf 7047274569)) (lf 3375481)) (node (node (lf 15235113123) (lf 119860458373196) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 1044912086343319560) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 972886381230080022) (lf 1859795) (lf 1859795)) (lf 1105972))) (node (node (node (lf 1368199) (lf 12885426200) (lf 1368199) (lf 1368199)) (node (lf 1532083) (lf 134703462531080) (lf 1532083) (lf 1532083)) (node (lf 15034163400) (lf 909834881834975240) (lf 15034163400) (lf 15034163400)) (node (lf 3260687) (lf 999900283486847014) (lf 3260687) (lf 3260687))) (node (node (lf 29139004497941) (lf 8412553061706957799468) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115557171377) (lf 1130512368188047382) (lf 106115557171377) (lf 106115557171377)) (node (lf 1035953273856082082) (lf 7305793435686459179020) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162443) (lf 1044957171689521246) (lf 3162443) (lf 3162443))) (node (node (lf 4228112407) (lf 102261695610938) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 138004682637422) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093896) (lf 8191291198819703324692) (lf 136355080093896) (lf 136355080093896)) (lf 3383707)) (node (node (lf 3154436131) (lf 1117015860944044116) (lf 3154436131) (lf 3154436131)) (node (lf 8707854109071898132620) (lf 720658405899026440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023655) (lf 828753601639006240) (lf 2023655) (lf 2023655)) (lf 109960223342664))) (node (node (node (lf 95118293082253) (lf 704536) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577405095) (lf 1130496974353940492) (lf 16577405095) (lf 16577405095)) (node (lf 14832853149) (lf 122060286967816) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 891813892698193962) (lf 3178785) (lf 3178785))) (node (node (lf 10256777031044749778950) (lf 11543593004) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 13624713411) (lf 134704671227936) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 7231844334202947633172) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359063) (lf 8781560015069509140550) (lf 3359063) (lf 3359063))) (node (node (lf 53330676293661) (lf 12885606464) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107668906183) (lf 134704671522884) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040902862) (lf 828752501456273430) (lf 16040902862) (lf 16040902862)) (lf 126452897726488)) (node (node (lf 58827831894059) (lf 15301640278) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 936836688792256520) (lf 14966989007) (lf 14966989007)) (node (lf 9187586568371679461560) (lf 7305793446681575456800) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 704523))))) (node (node (node (node (node (lf 155655) (lf 15033171979) (lf 155655) (lf 155655)) (node (lf 12483657899) (lf 123159932829786) (lf 12483657899) (lf 12483657899)) (node (lf 14966972615) (lf 101166075904008) (lf 14966972615) (lf 14966972615)) (node (lf 2056411) (lf 972891879459389472) (lf 2056411) (lf 2056411))) (node (node (lf 112711552966797) (lf 1035953265466703896) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577454231) (lf 1130514566540247052) (lf 16577454231) (lf 16577454231)) (node (lf 53332690034775) (lf 5534689831825006821388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 111063023878218) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 12482723892) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235342531) (lf 96768030105636) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 8560009907512451268628) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 8191291228506517274698) (lf 3490139) (lf 3490139))) (node (node (lf 87046201075363972919787536) (lf 125357211287616) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8560262142083443769540) (lf 118760544362566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 202317522337872) (lf 828753600967917590) (lf 202317522337872) (lf 202317522337872)) (lf 85770967089180))) (node (node (node (lf 1597587) (lf 1026906483658555416) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 136354743648356) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 882798990016725000) (lf 123709085556881) (lf 123709085556881)) (node (lf 1810621) (lf 882806693040783396) (lf 1810621) (lf 1810621))) (node (node (lf 1140957193) (lf 1116978477548339228) (lf 1140957193) (lf 1140957193)) (node (lf 12550824107) (lf 138001058529300) (lf 12550824107) (lf 12550824107)) (node (lf 193520556703776) (lf 792716007184711692) (lf 193520556703776) (lf 193520556703776)) (node (lf 3506485) (lf 118761215885392) (lf 3506485) (lf 3506485))) (node (node (lf 119859250954386) (lf 5772050484) (lf 119859250954386) (lf 119859250954386)) (node (lf 112713432342661) (lf 1130534359494672422) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805726941351) (lf 972870987932844052) (lf 135805726941351) (lf 135805726941351)) (lf 3457387)) (node (node (lf 2886000675) (lf 125357748158536) (lf 2886000675) (lf 2886000675)) (node (lf 119860593524939) (lf 666609712007053320) (lf 119860593524939) (lf 119860593524939)) (node (lf 2056437) (lf 891813891356016662) (lf 2056437) (lf 2056437)) (lf 1008900883591462956))) (node (node (node (lf 13221601413) (lf 136347495333912) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 137999446966280) (lf 7449600047) (lf 7449600047)) (node (lf 46734814781461) (lf 111063023042568) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 891809494383247398) (lf 3227913) (lf 3227913))) (node (node (lf 5570207763) (lf 123155772080156) (lf 5570207763) (lf 5570207763)) (node (lf 1581121) (lf 1103472078725873686) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191840) (lf 8191120057635816423436) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3547567) (lf 999907981276201030) (lf 3547567) (lf 3547567))) (node (node (lf 14832345229) (lf 868404) (lf 14832345229) (lf 14832345229)) (node (lf 98531217821735768159698950) (lf 134703463399494) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032805) (lf 972885281584218132) (lf 8121032805) (lf 8121032805)) (lf 3506553)) (node (node (lf 6778429477) (lf 126457528238156) (lf 6778429477) (lf 6778429477)) (node (lf 112713566560397) (lf 96766955520008) (lf 112713566560397) (lf 112713566560397)) (node (lf 958565) (lf 972891878788300822) (lf 958565) (lf 958565)) (lf 12483354682))) (node (node (node (lf 4899151881) (lf 112155823800344) (lf 4899151881) (lf 4899151881)) (node (lf 1387172460461703204) (lf 14496522248) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794139) (lf 936857579513495560) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 8191237165519779430438) (lf 3211543) (lf 3211543))) (node (node (lf 83417800140907063963435012) (lf 112161729380396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 141300197695649) (lf 1103509462121775126) (lf 141300197695649) (lf 141300197695649)) (node (lf 107598678058756990325784612) (lf 828744804740546580) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490125) (lf 8560181067388035842110) (lf 3490125) (lf 3490125))) (node (node (lf 12819112095) (lf 9150566947541339553850) (lf 12819112095) (lf 12819112095)) (node (lf 44535120437257) (lf 16443441336) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 8560289130689348747284) (lf 15906676941) (lf 15906676941)) (lf 94560952975371)) (node (node (lf 2617548809) (lf 15435874388) (lf 2617548809) (lf 2617548809)) (node (lf 5436465223) (lf 891795194289242120) (lf 5436465223) (lf 5436465223)) (node (lf 206716307144808) (lf 7305676353091263610912) (lf 206716307144808) (lf 206716307144808)) (lf 9060401236)))) (node (node (node (node (lf 286739) (lf 1106026) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 14630600794) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1044925280483049480) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 792724804888477732) (lf 2056429) (lf 2056429))) (node (node (lf 253969) (lf 16643981336) (lf 253969) (lf 253969)) (node (lf 1107986675349635222) (lf 1130485979774369812) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12913153249393488019486) (lf 6272559594774731063308) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408169) (lf 127555698294888) (lf 3408169) (lf 3408169))) (node (node (lf 1261021641035644936) (lf 12885426228) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 42336097181763) (lf 1130534359360454692) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407277777123) (lf 7674584206371291693076) (lf 131407277777123) (lf 131407277777123)) (lf 3318163)) (node (node (lf 106113677893777) (lf 136352327729216) (lf 106113677893777) (lf 106113677893777)) (node (lf 1044953874766045380) (lf 1130525565817438282) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1007735) (lf 8191102048734865047574) (lf 1007735) (lf 1007735)) (lf 85770967367708))) (node (node (node (lf 872488965) (lf 94561490010136) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 16443113595) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 1044928579017981960) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248821441) (lf 999900283352629284) (lf 17248821441) (lf 17248821441))) (node (node (lf 5435957257) (lf 102265050841116) (lf 5435957257) (lf 5435957257)) (node (lf 12685107357) (lf 1103490770289606676) (lf 12685107357) (lf 12685107357)) (node (lf 141302345490649) (lf 7674521151578461880332) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473723) (lf 1044957171152650334) (lf 3473723) (lf 3473723))) (node (node (lf 1279039888305586188) (lf 119852807929908) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 918844288368394372) (lf 1130507971483648042) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 118759068172308) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457393)) (node (node (lf 11476967587) (lf 1008918473160163404) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 96766418583560) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 7305766419586253045782) (lf 2056439) (lf 2056439)) (lf 105557411659787))) (node (node (node (lf 882795696851353733) (lf 981886979388424216) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11879678096) (lf 16443113480) (lf 11879678096) (lf 11879678096)) (node (lf 1531287650685190164) (lf 127555697704968) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3195149) (lf 1044931881714122790) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (node (lf 106115691421881) (lf 134701986791446) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 118759068106764) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 1044946176573243466) (lf 3211591) (lf 3211591))) (node (node (lf 103914654638221) (lf 900822185693216826) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486430125394151096454) (lf 134704134488144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 860233) (lf 972886381095862292) (lf 860233) (lf 860233)) (lf 3375485)) (node (node (lf 94569074278532) (lf 123151745466452) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510062301325) (lf 891794094777597960) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007269) (lf 792723705108398112) (lf 2007269) (lf 2007269)) (lf 105558888153099))) (node (node (node (lf 614411) (lf 123151745450008) (lf 614411) (lf 614411)) (node (lf 12819308723) (lf 134705744510984) (lf 12819308723) (lf 12819308723)) (node (lf 122610245066955) (lf 936859778536783880) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 8560226090190170095654) (lf 3326231) (lf 3326231))) (node (node (lf 10000416900) (lf 1116987273641639980) (lf 10000416900) (lf 10000416900)) (node (lf 9445602264933595480224) (lf 1130496975696117792) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 125909316706469) (lf 972859992816402452) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342673) (lf 8560181070686570725444) (lf 3342673) (lf 3342673))) (node (node (lf 1826975) (lf 136351925076026) (lf 1826975) (lf 1826975)) (node (lf 12101532530700077023240) (lf 138004682702958) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449960551) (lf 7231844335302459260950) (lf 7449960551) (lf 7449960551)) (lf 105562176487448)) (node (node (lf 162734700544036) (lf 1117012562409111638) (lf 162734700544036) (lf 162734700544036)) (node (lf 6375989323) (lf 1044917583901540360) (lf 6375989323) (lf 6375989323)) (node (lf 141303956185305) (lf 118759068270624) (lf 141303956185305) (lf 141303956185305)) (lf 1106004)))) (node (node (node (node (lf 1106053) (lf 774704900767711256) (lf 1106053) (lf 1106053)) (node (lf 164929764360204) (lf 1035951066711900256) (lf 164929764360204) (lf 164929764360204)) (node (lf 6510223433) (lf 891803990382395400) (lf 6510223433) (lf 6510223433)) (node (lf 2105581) (lf 8781397866791225835556) (lf 2105581) (lf 2105581))) (node (node (lf 1187975) (lf 8264916049926136627228) (lf 1187975) (lf 1187975)) (node (lf 16644571321) (lf 1103472078591655956) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926708908190) (lf 7231790286609372577804) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 891820490170613828) (lf 3309867) (lf 3309867))) (node (node (lf 14698143901) (lf 109958276907060) (lf 14698143901) (lf 14698143901)) (node (lf 55531042054213) (lf 101166210785318) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 792724803814735892) (lf 131407277777063) (lf 131407277777063)) (lf 3375461)) (node (node (lf 864779649745649808) (lf 1008916274136907848) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99739700883462732043010058) (lf 1130525566220091472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007715) (lf 101166882144278) (lf 1007715) (lf 1007715)) (lf 10470088732))) (node (node (node (lf 1409392645) (lf 1008900880973791256) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 134700106678280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 114361021104136) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 972886382169604132) (lf 3227907) (lf 3227907))) (node (node (lf 14026940557) (lf 900805693018800156) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 134704671129620) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 6125057699778824273932) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277119) (lf 909834889216999492) (lf 3277119) (lf 3277119))) (node (node (lf 10805813397) (lf 119853881704500) (lf 10805813397) (lf 10805813397)) (node (lf 1026932878649892996) (lf 1130525563669954602) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 936849887495585812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091)) (node (node (lf 12013854883) (lf 1026932871938097228) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920104516) (lf 909804095508938760) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056419) (lf 972885281718435862) (lf 2056419) (lf 2056419)) (lf 123154362794036))) (node (node (node (lf 319495) (lf 1026926274868150296) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 16845832200) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856248672278) (lf 118760006991880) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162383) (lf 909828290939273254) (lf 3162383) (lf 3162383))) (node (node (lf 1466515) (lf 1008900880973856812) (lf 1466515) (lf 1466515)) (node (lf 106115691323553) (lf 1130507970141470742) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 891813890684928012) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 122060287705182) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 9150503897146556252218) (lf 2214846487) (lf 2214846487)) (node (lf 1646665) (lf 138003608895582) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 972888580119150612) (lf 136904835899593) (lf 136904835899593)) (lf 3473789)) (node (node (lf 1026915284114751620) (lf 1008926169741606996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 999880487445102600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798679) (lf 972867690203217952) (lf 7986798679) (lf 7986798679)) (lf 109960223178824))) (node (node (node (lf 81000833945388945089052676) (lf 688152) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819308695) (lf 1103463281961631756) (lf 12819308695) (lf 12819308695)) (node (lf 9224371956933029675210) (lf 999913472794427400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 118759068352554) (lf 3440925) (lf 3440925))) (node (node (lf 47830836387863) (lf 9150611975841031946284) (lf 47830836387863) (lf 47830836387863)) (node (lf 5033730115) (lf 1130507970812559392) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 6125039689778361270292) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473749) (lf 1044953873959944260) (lf 3473749) (lf 3473749))) (node (node (lf 1318945) (lf 9150503900445091135552) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 1130525565012131902) (lf 128106595147973) (lf 128106595147973)) (node (lf 1958118) (lf 8191075027137100775446) (lf 1958118) (lf 1958118)) (lf 9060401176)) (node (node (lf 1400875) (lf 15033172054) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 101165807435784) (lf 7449862223) (lf 7449862223)) (node (lf 9445854497302812360920) (lf 936849888300892192) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 125353386082390)))) (node (node (node (node (lf 1204359) (lf 900805692213133336) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 1035953265735155812) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 1044926379994693640) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007261) (lf 891809494249029668) (lf 2007261) (lf 2007261))) (node (node (lf 1695879) (lf 900805692213329948) (lf 1695879) (lf 1695879)) (node (lf 12819341499) (lf 96766956363796) (lf 12819341499) (lf 12819341499)) (node (lf 122610177917086) (lf 972858892767887372) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375413) (lf 1044942877501489220) (lf 3375413) (lf 3375413))) (node (node (lf 14698373267) (lf 981896874993221684) (lf 14698373267) (lf 14698373267)) (node (lf 97926681079912863791333380) (lf 1130507971215212582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526599) (lf 972868788909555732) (lf 131407143526599) (lf 131407143526599)) (lf 3506533)) (node (node (lf 1008911880453062800) (lf 13422461000) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410282221763) (lf 138004682965102) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 118759068188694) (lf 811059) (lf 811059)) (lf 864785690750451723))) (node (node (node (lf 4630683653) (lf 109955995041816) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 134700240912392) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 130853695766536) (lf 5839151123) (lf 5839151123)) (node (lf 3482023) (lf 8560226089090658467876) (lf 3482023) (lf 3482023))) (node (node (lf 936845490254913676) (lf 112160655638556) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12953575611) (lf 1130531059751780372) (lf 12953575611) (lf 12953575611)) (node (lf 123709622460577) (lf 7305658327697637818380) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440961) (lf 1044942878038360132) (lf 3440961) (lf 3440961))) (node (node (lf 10537312397) (lf 15033172020) (lf 10537312397) (lf 10537312397)) (node (lf 56630687883331) (lf 16845832368) (lf 56630687883331) (lf 56630687883331)) (node (lf 860263) (lf 8560145015501272629268) (lf 860263) (lf 860263)) (lf 3408249)) (node (node (lf 8338730055520019054755) (lf 123158993305676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510062301387) (lf 675621309442588680) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859763) (lf 8191246163922941165590) (lf 1859763) (lf 1859763)) (lf 425995))) (node (node (node (lf 1630343) (lf 918844280247222296) (lf 1630343) (lf 1630343)) (node (lf 1466531) (lf 138001997414408) (lf 1466531) (lf 1466531)) (node (lf 16644833497) (lf 936856480001851400) (lf 16644833497) (lf 16644833497)) (node (lf 3293455) (lf 1044936279760633894) (lf 3293455) (lf 3293455))) (node (node (lf 46731190542357) (lf 9150422824656682041388) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557171361) (lf 1130514567211335702) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 7674737324360576057356) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 1071984267011932264) (lf 3195211) (lf 3195211))) (node (node (lf 6375596055) (lf 1116994970223018042) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874311) (lf 134703329247300) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080077512) (lf 8560226080294565445652) (lf 136355080077512) (lf 136355080077512)) (lf 9059893259)) (node (node (lf 6912532515) (lf 15033172052) (lf 6912532515) (lf 6912532515)) (node (lf 8707854107422429315212) (lf 738672804676943880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2039929) (lf 7305658338692754096160) (lf 2039929) (lf 2039929)) (lf 13422362635))) (node (node (node (lf 112710479126669) (lf 14630469656) (lf 112710479126669) (lf 112710479126669)) (node (lf 16577405079) (lf 134701986709516) (lf 16577405079) (lf 16577405079)) (node (lf 15101305037) (lf 127557845188616) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 1044936280029069354) (lf 3211553) (lf 3211553))) (node (node (lf 10256777031044682629126) (lf 136350985551916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161584323) (lf 1130525562998865952) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 7305631310497920057364) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490135) (lf 972891882009526342) (lf 3490135) (lf 3490135))) (node (node (lf 53330676293657) (lf 119859653066816) (lf 53330676293657) (lf 53330676293657)) (node (lf 119311039013061) (lf 1130531062973005892) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040902862) (lf 7231862349700968775702) (lf 16040902862) (lf 16040902862)) (lf 9060565016)) (node (node (lf 90067113590792198824411146) (lf 15435874390) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 118757993480200) (lf 16040730831) (lf 16040730831)) (node (lf 9445854496202495295672) (lf 8560172043696106668064) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 14630838362))))))
set_option maxRecDepth 524288 in
private def p28186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d403490298c8e1942809c43d090e11aa802c487142923f6304868582da0b120ffc06d03fd018e34288fd00c507be0f786910e8923f60ec86130b7616bc30781631f423e7c47e828c9593184c30886070c12092c04c80b5024a2a667bb80cb02a51a160ec8685200a2b2403186070c12058c092813720262a62802ca8f039e07642dd85af004a06b47c58292951f184c30886070c1200640248045024e2a16094816302a523f61498fa31e6208da342c1c100c6058c7bb8fa1004a197c4a381c311f9197e309860f0c121226105823880c7014c0ec86070b7616bc3049005058e40a4050815502da05bc1498fa3111a018c5078811150a042c0848a8f200e2b9456680cb047e049c15d812b0d721c3c32f8685012a12240c24a8580a607643038609158a2bdc57f8aef020e08fc54a82bb01961ae4093870f0256197c329809507d20fbc1f98a8515f140ae2bd8b02a0533fdc44647518ea61d44305502780a602b40ab818101f23eb43404ff78c26181c30481250c223ddc065815300e207647fb8a8f204b042c5625005911a076430986070b7616bc3078609204a042c0848a8f200a2b447fc80cb052604a404c8fa30496406c11c502583b2181c3048af1158a041c54a80cb204704a4810c09904a5404605a9010a03f17d414b501d8dde1aec32a434d80be0fec17d834ca03701240775019816a089412550178172094a7e5c0b5044a3f2a80ac7410d7d404e083888ca023089412745e38bc6403e305873f0ea61d42806c6a50d231cc43484f81812a3e0403446418c821be2805c37b085d1d063a18740a013197c04a500783b22b5a7cfcf8f1f3d40167f68a8e95ab076456a46f38ea61bca801c5cb04ae09a2800c5bb0b5e0a4a7ffc25704cd3ff630482069ff7058c7d041d982d607627fcc6070c123fe2541c6070c1200bc0188a8315563fe6065813f024d3fde0848107152a3e8453c4ff587fe15ea7f9c41507262e327f8c40b0af53fbe1ff80a29fdb032c7c54feb835a073a7e9c5cb1fa53fa604d857a9fcf2be40ab8ade9fa7095c7e94fe582aa2bbc0ab81d915993e5e10080951f2e1a4a7f1c175093d3f863038b331ec22cc2542c607074e2a141d6802f00ed3f7e0d3850d03c11a2639d86889fbb2b3454e8a4d1fb7041c07c4fd98d02191e39d86469faf015407c4fd580aa02547d580fe9fa7099c0dc829a8d571d743554fd1817612fc0ce4a858c0e3d841d38a8507822e0a7e7c5bb0b5e3e341474fcd8e9a193a7e5c04501111a1e343874d0d253f260c982f09f7b101c7de4fc78cae1d2c326468d87f21a3231ec6d7012a18f43304fc58cb602527e1c0950686196c7e0c73b0da11a36303868c9f7f0be422983469f7b181c24f4fbb804a082a7dccfa115e12d265a68f6116913ede7b08b889f6b19a407c4fb387f2028a7d8cfab01293ebe7d480949f5b1cec3344fab8cd21cec32d4fa98cba3d4407c4fa7808a073a332c74b0cc93e067c086429f4b09d459f4fa38c123dd60da820a961f3dd45874f87858e06025b7c1c713e52c3e5b78b0f164e079c53a4b6f9f0e2dbc1128b5c9f4304e47c84f8782da2dbc7cf86091f0e0b127cfc6130c1e3e7630482371f3708ec0d7820a9f33100c24f46cd8e961b327cbc74d0cb13e3e0b3860905ae0b125b7cf8f16dd3e5633e81829f27182416280a3058e0f8c0c080951f0219f27c8c6090c0e04927c7c60916ba0b4c162809904953e36304816705aa0b127c5c16d1eed1a2e33587290d153e26332874b0c853e1e1698b6e8d1b0f041d3463b8c761a327c2c0b5049d076630486071f0507460e8801b03b13e0e06881289f031d2c32b4f7f8c0e0fcc1f78b9397163d845c94f7d80ba06b40f2472f8b0618fe31f872e9ef7017c17d83509ef3007401481ce8e9f1d3c3054f778c12181c0944f7584ea2dba34fc0a1058906e634f86aa836f06dc0dc85c28c8319043a34f7380fe0f827b6cf6d0d551a863a986a09ee3172421c844a9edf176c2e6862d052a17ea34fc75d0d3d3d1e13486a38c163d1c35145e58b8a179237ac7430de91bc637887018eba1c027b6c75d0e791bf63ae86fc9ecf3d9c2e14f6b8cee3da63a186a29ecf009401384dc9e4f16dc2d48f26886b0acc314442b8856026c21a4f658b9210e42244f638032009c19744bb860612ea7b0c40106060eaa7afcc7506be31a27aec0e9004a07527adc0990136125a359c74b0d653d6615886289eaf026c05081989eab017c1a64f538da63d46394866a9e9f0d3c7a6c5110a32170a7a5c09f00553d262e384eb0c161c6c7a3c7430ea906ce0d881b30b853d1602f840106993d0e2fa84649e83102c0514f3f88fe0f7279ec169092d3cee2ec85fc9e73009c078470b8e961c2a0cfc47f07c1066e0cf8099033517fe22c85fe9e6f12d479ac3fd08653cce05c82509e6302e4797c2e304a5130e20d86cd0e961ba225dc401074512ce26184bb0c51126625984ab0c51125624c80a109293cb60b484b507fa126a795c60b05921d443a986bc9e53120c15a86289e4f0acc792c4830c513c8e30587010eba1d3a790c5c50bc6139439f87198ea61c6278fc2131e3b182c34d87310ead3c6e23f86289e3317042d9816b02da0a3278bc603072611b278ac4210852028a789c5c50baa1792788c0d902453c3e3018487087a11a22f0c5c50bc1) (ReplayFast.packedGroup 6 0x2dc27d0cf910252007c0658afba136028a565cff515122b2c2bd4a898c9e02b405380af15f63e845444acb88164234204840507c62b2c11f806d1fea193c02986070c12025432d873b0cd2418c81c908b03b204a457080c10196114c7c38ab4a0c7193c02986070c1207640948add0182032c7ed8ab0a073193c02986070c1241e45c781d902522b7c06080cb08a63e1c5594af783b204a456f80c115ed2b2e7fa864f0c26184430386092072418c7d18b3515963e4409480cb213241f484dc0b50172054a84cc1d9159a181c304864f0252032c54e81070062018c0298405081610248498b3716620e561ca909786c2114c0348341212b1b343214b2f8c9e181c3049091165d418e2bd9039080a102c20490951662424c846824320c540e605380af2071418e03783e300a6025432d873b0da241e4845906303b23efc5704b318c9e181c30490911661425632786070c12424458850938c9e181c3048b3321233eec094508d82ba05840ec8ae4a0f3418c31ec05300de18f483247358e6a1b1c36282cc97330eb42174b498c0e2d225c9cb5708a62b4258ac23d16292b2e1f1860707ce0fac1f28acb1726126c829907917012e2e8468b9907f62e2a847cb3507f62cc2846c3ff08122e0a845c40b07fe2e5a844c3e30af5421e05e80a2a10b1d3436f4acb8c0e0fa41f28acaa10702547d580faa103025432b865b0e961cec32186d100d200141a0507f8c0e0eaa57ccaf915e22b7a83ec05d014540e65449039166941ee1b3841aa0f3181c1d582fd00460e9c307905f014602d40cf5077880e102c5c550758136093a839c3fd08162e62838c24316293ede205849e85e70d84029860720ce0d1417984871f6e0ea2837c053012a196c39d86d10c0e419c1799069075541b6836905f1f1e2bea82fc60707f202f482f83aa96f32c3c5bc506da0c21a345a8506b805e01e25b1c0ad16c541a604d8252a0cb0f9402982f920c9419e029906586c20d0a831c5030aed41860538a80a0bf008c0514b1f95de3f8459a8acd07e60d8458f4b6395f23e345b1505d880a15ea82dc0b30145416625f8432a057181c81549658c122592330c6610129412e39d86369727181c5c9502b959a2cdc813c45313e14096798828c9f6f0eb420d4f87820e03ea7bfc053021203ea5d0c099049d2e2611f902a964f191c3764b1f80a6042422980fb1ea60d1257bc4531fa92bc6084902695db195c04a4ad795ae09141238b1e95af2c9c1218b7895973edc5c74a9586f210ca545c04901d129ee050857a8c9f16ec2d781d902da0a4c565816302de02847d18a8b0fea3dfc32747f58c221834036806b00de2bbc53e8b331fc21a3422984c9166a128c3fa464f9f462b2c0b1816d02aa014c3278b2f15de02b40848a95012a196c53d873b00063ed254acfa30142091c2bd8b3a94f72b2c0b18fa315de04240568a8b02aa026402986070c12195c32d874b0e76193433e866901f2412c06082c7024e2cac095824b1f0e083403a464f9596058c0b681d902aa014c303860915ae193c812810915ee29ec54a823f005e032c04a81270cae04ac3a5864d00ea08341078b8915d9193e56b8acb02da0554029864f00062a0c07c823f1f61193e56b8a8b159605b40aa80a1013a014c30386090c9e049c012802701820eac07c866b0e5219743698095047e09040f28b7316f2140c2948fbf16e12b5e0538ad68c9f058c5d08af102da2e84828812b1516018c0aa8053012a19747c387290c9e1adc0fd82bd1685414611f8b4297432a2c0b681550142014c5d08ad71f0e025411f82410af62de27c3cacb02c6055402986070cb6197439d87290cd203e40618a7b20a221fa53dca7b1ff22a5256bc06302c6028405680af15f629ec3468ad715f12e860958fa300c6058c0aa805300e2029c327820d03f2083c04a86570e9619f47c38b89835a2a3c0e7464f814e2a2c565816d02aa028404e805300ea40b4328864f06ae1cec3a686690cb203f404a8453047e09045b88b790a520d4a545cfa31596058c0b7816d02aa026402986070c122ddc57f8b37015a0424036823f1712025432b865b0e961cec326867d0cd2412c07c82c70182000c0618b57024e2aec125812b1ff2083403a8a8a971305bc050860720b22e3c7b08b8907ea15ec5d0505981420fb41f88b891742414e294857ea09b014c01a836900d140ae1238b3a95af1584815496588a62592565c1d915a207640b78ae5209a05b456b905315963e8c566823f02c62b14056815500a601b404a865d0e521adc0aa80990576415e1638252a0ab028428b857ea0a705b40ec85bb0b5e076c1494af1815a2bc2828c6830cd6055402986070c12042407c80fd0182121c093812b0305412e0aa80530c0e182408480f903020304825504f841a092a826c60707de0fcc56f8f6115b9412e09581269f0f055404c86130c1e08e45768f8704951a5e3878696a093016c08181710515411e0649042a08b025432e87290d6e0aea7bfc3f70af63dfa821c05b02e6040a81ec05b019240f2365c73b0d9541060d78236a07f016c81ec16502051b5e35d86d6a0770b4c12950398c12086c1034fc79f8e025210fc045043e06bc0e750378cb2025281ac2e3052d40960839024a0670b4c149503184ea0bba7f5c0491fd540b602980a7205940be0838aa6a05b)) (q (ReplayFast.packedGroup 6 0x1032031c0631f4a0bca0fcc06305e63e9417980630c9e182414282c5058e3e8c7c7840d03f207f42058b0e80c70bcc32786070c12018c0ec8129004e0eac20182c51f9e0b1c0fe40638c9e181c3048129004a082c19c8063072a19aa0fcc1f900c63f942b08fe6872b0bcc32781d90c0e18241628fcf058e3edc0fec6070c12193c09480c11f2204ac0ec81f903fa2bc40af8afe83fb2b140ad8ae483f30bcc0fc81fd0ae23e9417981f903fa15c43278609050a0b141638fa30c0e3e3c7c881290da2103409580c1080a2acc1208b0e83fb0bcc32780ad015e41b20fcc2f300c6193c30386090cae3e8c16282c7050a07e45448b631f2204a41ca812b01823e3c7fa8ab30ac22c3a0fcc2f30cae0a147d1865b1f4a181c304864f025203047c8812b05e63fb416282c700c6184c308860d1f1e10347fb8ab302a609040fe81f9161e213c4188ff50816021c264884b1fe6214232dc2f30cae193c3048275058a017402986130c0e18347c881291fda030436882f1031e028c1f1865b012a01b403790928cb70bcc13a80530cb61cec33488fd205e03e247ec2f304ea2b52368c6070c12193c09480c11f2204ac1798285058a0b1c7d1805d00a63e3c2068ff71566026c1f1806d1f2602543688ac48caf0bcc2dd85af0ae207641ca88fd05a60a3a2b8c2f30c9e181c2dd85af0c1215c416282c703b23e440948fcf051e04ac01280c105a6082c58a8ab28ae3195c179806312ca15c45874965a112195e30386090c9e04a406080251f2204ac0ec82f300a60b147e7820b058e3fdc559806d012a195c32d874b0e7619f4334818101f22b1219cc2f30c9e16ec2d78609058a0b4c0ec828e85e70bcc19c8b4291e3014c368809486730bcc19c8a9d1f460e445a486070c9e18240ec8f910252009c06583ab07520fe4201812b00c62d5c5688b9315422cac5a889650062041c036836103f640b4478808715011b460298fa886730ce454e8fa305e6018c335cb4d165615845ae4339867215ea1cac64f015a3ee4830433985e6193c02986070c120f8c1ff840b08122a2484681d90252009406080cb041619ac19c8b8115ba2ac403786d086730bcc30486070c9e04a4012820b0cd6032c0ec840b211a0ffc04f839503ca140c19c466ba0a22caa19cc33916a10e5617983ff16a22d341f182f320e2102c84683ff15950bce031864f00a6181c304839505e6401c5bc81291506009c0658aab020e19ac03682410ac22dcc7b083ab16e20f8c1fc840315122dd45bb836102be3e02335cb2f05e70bcc327840d8c26184430386091f410bce1ca80630c9e181c179840d211a2a747d18b8915762e2c84785610cd62e041fd8b8c95770e547d181d90c0e1824327812901823e44095840d07c616ec2d7828d1576417c5448b9715c22cd4229806d1fa92aee04d80631e62094c1638ab31576158457c4abb95d22bc45814ab3959a2bc4577466b9ec2417c5c1440d80c6193c303860907fa41cc2018b8d02521584012820b16690bce1f1809f072a193c02986070c1202bc1798abb211a19ac7d18b8903b204a401280c1019607945598fa317124234057840f07c6018c029840d0a3a2b5c03680950cae1d2c3218ac10ac216045c84ac1815e014c5748ac1174a00c4083836b00d12b5e59d8581167119ae1798abb211a0e5456b866a9577018c32790771f7a100c5988561170119ae05783e30c9e014c303860903b204a401280c10196082c3358ab387223d847f08add156201b4368c1071f5d19ae1f1806300a619ac03680950cb61cec33486d10ac22b7c7ed8ab28da3014c5748fdb158119ae1f18053212601bc04a8fab1fb90bce04f839500c6193c303860903b204a401280cb04162e2454e81e50a060bcc201866b06730d8405783e300a618f48498adf156601b401881071f010bce2dd85af072a076454e809f0c0e18243278129004a0794146850304162e241b080af07c6014c84682f3205601b404a86570cb61d2c39d86430da20d0c0028f311fee01a2179c40f0672103484686090c0e193c094802504162e2406580c103b202bc1f1805315ee01b404a86570cb61d2c39d86e90da219a41798ae51fb62aea57bc6090c0e193c094802504162e2405783e3211a18f40ec8339081e10340608b37163e2b3417184530ffa41ba54ec1d9200119ae0ae8ae915be158456643958c9e184c30886070c123fd4544839516ea3e44094801f01962bec80386070c12193c09480cb1556041c541805307c61014205840916e62ddc5b882f9212d0e562bd83951fea181c54e866b211607648138ae0953b102c846840907c63fd4544864f00a6181c3048b3100da08fc0ec8129012a2b7406080cb0cb62ac439d81071f6919ae205908d080a0f8c7fa8a890c9e181c304866b21262e3c036823f15ed19ae5888fa3081642341f1809f1fea2a2432780530c0e18240ec8129004a030406581e50a06419431e86d3047e1ca459b8acd153a19ac2298f869623102c846840507c63fd4544864f0c0e18245888b2321262e3c121806d15ed2c46205908d07c6193c3038609025200941059039047e090c58850399fea2b2e5449078872b3fd4544864f0c261844303860915962dd47c88129003e032c57d90070c0e1824327812901962aac0838a8300c6014c1f18405081610245b98b77072a) (ReplayFast.packedGroup 6 0xee2099c06b02fa04ca7edc4d10ac93f4e31786289f9f10ec2364fc78032073a7dfc2fb06ea3d527dec0470115067e1d383ab05fa067a7dcc04903a93ede7e686ce9b3305840af8d989d273a4c0ae8da0872b05a405d83949ea70154229874d1ea603fa7d5c03700aa02a47d580f91f6b19943264fab825a01d27d4c5cf03a93e8e24081529f4300d41ae83431f3742540344f959d460d7474d4f9388f211fc091801901153e460b580d102413e1e2b583de9f0311c47884b5180ea2d440c14f7f82ba3f5a7aec0cb02c604dc0904f4f815600ec1da80789e8b048409280d908ed3cee02180ee9e0f13043144ef9817a093a6e2c467092d355e1fe849c8a4b14941f483f31df1149678383e71df5147e28f85250b8509fe6ab81071b8909ce139827f1e730c1c18285c29e6f12fc2154f2785a62e4a790c301065d0b8617482e10c512e961fd834e972f02e416b824a972702f41294b9186ee0d3a5c7c3e90db92e3625a819c97170b743144b89805e0d9c1da8069170740a403b4a5180b629425c0c0bd085d2de616b901696ef09047e24b7585ae094a5b9c1751e812dc617a834096c701341974b5d8206009c7aa4b57830601dc5a8cfcd0cfd2d3618083329693102c2be4b43880e0d5259dc40706a52ce67ec8182966b101c7aa4b31804a03ba597c1830d022cae7d680f896470ed403b4b1f8052075258ac3fb1ea92c461bb8f54960714541aa4add89ea2b72117c0fb1ea20052116c22f045a18a257fc6ab0e9d2bee17d8f5495f317d42304af788a603fa577c6dd1f292bb6256843295d30bec1aa4ae58042073a570c2fb069d2b7e17a8342846b10240514231846a18941184add85f60ddc1994ad78dd2106a56ac045016608b4568c14f01112b2e19285671e4e13e2564c4f506651bfe1638af08b471bfc2d14ac58ca23eb47eb4ac1816e0f340464abb85f60cca559c60b0d8a0b2a180c30105fe170a558c045045e0f540464aab817610b23fac0c902050a462fa855c85130a242da82908ebb007479c42f380d60bca3adc05f1e9d18f61f6863c8eb302bc83d4757890a1fd23a9c0591fbd1d361f78fbe8e9701ac816474380923d7207cc15701f1193e02f864e8e77055c7bf473187ce419a394c06b20d51c9e3028fd28e3701240e745ff8b9a17fa034c05300d1159630085648ac718042b144698c0611a2273c5c709cd13a62e384e880f301ac03c420180da08021a1c059068501d60358074873301bc1cc434180b20d021a3c059068d0d1602c834483c3015c0f040ff80aa03fa07dc05501f503f602a80fc872f01bc1cb407780d601da135c5cb04d509a62e5826884db172c136444f8b92113a226c5c90899112e2e4844a84cf172c133439b80de0e6a236c60308d911ae301846a853b181414e429b8c0a0a6a2f3c5c50bcd11262e4844889d7171c27544e38b8e138a272c5c709c919ce3a186728e2b1d0c38d46998ea61a6231bc73b0c6d198e39d86628dbb1d2c57646338e9618ca363c74b0db91b1636386c48d531b1c354469d8d8e1a7233dc6c70cf519d636386748e271c5438947078e2a1c1a37fc7150dfd1be638a86f88dcf1c5437346798e2a19e2391c7310e4d1b9639886e48db71cc436d471d8e621c7231cc75d0c711c463ae87228d771aec38846ef8d761bba341c7290d0518d63a686348d931d34364460b8eb6182a3aac7590c151ce63ab860a8e6f1d5430545a38e72168a31cc7370b45005631c80148c6f18dc00a46358c6a0052319c63300292a862e58ffe953b180c8094a898b9a3cea541c0bb1e6d13ee2e784fa83cb01740f245f78b9a17da23bc60708ed0d3e02f834e8207016c08144f98b9e13e2280c5cf0a0113f62e784fc89ff173c27f45f98b9a17e22fec5cd0bf917ee2e685fa85531824154435180be0d421a9c05f06a529d61818f4494e7018c53a4a6b80c629aa534c06314d1298e0318a6294bf018c52f4a5b80c6296a523c063148d290e0318a429477018c51d4a6180c629ca526c5670c51292e1e6842e94671a9434dc7310d3523f62b583d6909713d4198470f897e066a36fc149008603ca35cc169096206621aac05f06a91ade258816909391a4e7ab849c8cbb02ec21746598e1e1ae232bca57012a182416990210589025604a866881f3030c08280f8812b07642dd85af204a025432b457f84720aee05a8252834b009c19a4095953a3e8c0318a61149a15fc53a81a5017a094c2b083f1047e018c0ec8a4300aa291c0ac806f0576223404a8105015228ec7fc8a3283fb05bc2b841a580c63e8c526856107e208fc0ec8a4300aa291c0ac806f14c607f404a86590e9a1a4c36f82bb159208341008013034a0e6452583b1203228ca15dc65d0e521adc11f8063148e056416382ba8aff018c523815900de3e8c02e86070c1220c47fa88fd1096140c2bf81e5014200940944a5780c6295a540c1c71e41296605c824e94a30594051496580c60b8c52b48fd8a2e15da427c1ad03a9212e0318a4d03fa298c52f8a73047e0f9402c82f906be3f0a418c40920a51b46309860f0c123e6c103466b8cba0252334c06314a1196e0318a608caf018c52c464f817a0fec0514571817a0e561fe80a286730054825865085e73f1c03c41fd80c6291c0588a6283f32934031c6090c9e0bcc16282c703f2018c7c781fd0806))) (q (q (ReplayFast.packedGroup 6 0x5c07790e102ee1fa2870c05b1ada31323f4c01f002e03bc89182d721c11ede00f801701de1fa43db80e11a7543863de80170042075400f80ef21c21eac8988bd6a1c3172c30290e09dbb0d841b38eb49c2b142476e4e0b8bb60a548724d8d86c20d7c6414d1f83aa34462b486288f973dbc3e54c0d9a3e079c68847cb813a025c0ce915b22b231dc207805f181a0e343e591511c15303604b8017004230343b8855704a607548a98e14981b027404b819d002e00846c681e7181a07542ab87cb04a637ba8add15118f9456663b8f6f013a025c0ce8dd722ae017c02d83611b7a04247015157882e1de28aac6bd05993e8617a8fa09c8f017c02e8e46a0c3071c6f14ed783ce30e26f1d0611b0743641334c779dae31dc04b8d83012e378c0f381eb22ae45541298ea6a2ab005c0108b9322aa07547105157812e094c7554de3812e01741298e4a9baf025c6c1c2531871303602d8d83181a04246eb4d8d80ba016c60d8d8d0212378a8aac09f012e455270ac76900ba005c01081d50ef6071c70a51558aae10ca8a9c1e71c413b5e14a8c771dae454604f809d093931de04f809d093a31da8a6cd6d22462f2402d9149820a2f8a891c05b17ee35b66b681090216339a6b6ccfb0d17041c6b640ff83c21a2c07f4d8f97d204145e94d77803e005c0774d05820e36a263bc09d012e448c63b8cf1852a067263bc78319e2448c2fa8d05224231da682c05d00b635dc6828d8ea24733c48914de5813a025c0ce82b3033135de0848de49a0b016c0f58dcc99e3027404f849d229a30068a4809d013e12743c1809700b6007c00b8c0117da0a540ce8d77021603bc6784c01813a027c24e87831a0a0a54600514f8fce03843da4c01813a027c24e8097003e005c0ce8c01020a03bc5eb4d05813a025c00f8017020e042414a819d01de341260ec05d00b6007c00b8c1d1b1e041c0778d20a29b17d41c28ed2a297017c7635149813a017402d82890bb60a3c872825d058941ae00b80210ace15ac0eb47d9856a41aa3e5c7d90ee205fc3e551478212042c6765145a25a0cca8a1c6292283120c1974e6980be01741b181eb1cd144fe2a4877d225a1dea87fc09704a538360f58dda9bcb01746f28c0103d638323e1c78d21fd1eae3e187ab01c21daa89ec47d0c5133de02e8d0719ee07ac5e0513b9a622f1c0f58d16a273038488f9137a19a400a89ac77d0ee20cf43bb513380ba3912898c1e71c3144be2b48500a25b017c02e912b89a614ca894c05f188a079c714512780be3a12892c01700420752891ced32243027c04b8432a23f03847b8511d8c921b4c1b08341000a01a20dfc5bd0b8206fa88dc16b0205446623e8152a22f1b2c37051158142026c0ce5113878e444617e83a2a21f11c40944f25855e3c92886c161048e0af2885c30b0b85442611e81e0a20f012c19a510582ba03fa881c6f50d7d44067f690f68e471c8c382506d855641b2494c9292202209c07088c0a203037407188709253211445280df125143fe3b1877501c61da23c6c7b30f0e03843c647b381be03743d950fd8c120aac3144f598c5e3d6287dc4d109c543e62c9859521a143de24084c8a1eb15dc58744478b3a111c27450f38e561622657c4d3195d43c615a856b010e08da877c321065200aa0d2c01903493b067608c5106ba3b2a351c5cb0d4543b660a8e5306ba3952875ce431cae158473050e98ade3982396c7150e59439e2ec90e58c5a17e2657c55309f132a68728caf075e32a2872c3b1076636d2871c23d0db9438684684a4a1bf108c26550dd8df2112286dc48307b9436638e86a48d471a8c55050d789a2139286ac54509c911a61c98468a1a710ec22550d18896433e13490cd8d521bea865c72f0e71432639c871d09c5431e39c863f0b094316113824ea187095c7a35029805e01a481487288c83190422550c1887640068008736a17f40ac22450bd8c4e0bc285dc5c50bc21cfc38c87510b2e139285cc1b503c942de82690b59f123f5a0ddc1bb037a170a859d02f056a022a5c8c2fb172142c6171824aa15f01bc1f786dca15b090c0b08fc4a15702d410d808ca15305b41528120a14f11fc1e28628a14b0b8c12650a3817205a405150a19a6e0d9c699509f897e117284ec3fb085d426e10c9099835e082284bc4d109d13e6e0268b4c9b970ec41d78c969acb3e6c1a0427f84fe35940838dcb0ac236526b2cd270ac23592849c1071b3d423e01783b100ed42363898754a117035c094508985f6011c1ea808d0ad20cd2841c055210541ee026802aa0f317742e15051880241427d8c1571f6203f283bc2b703ee0aa2839c22b20e302d4046506f9ed21afa836c2bf04ba0aa2835c483010e054a833c54d0a8a2502831c53f0b05418626784e481e718b431440ed81e60064076505f8b921ce2829c0b708614146181834ea097138c38a8724866f172c39c432d865a007419b50398e7218fc2c4502f816e0232816c047078e0bf4197502b8df21d52813c7390e461592812c5bd09f613e402682ff065d40563568f692005404e0c982eca00f135c01550018dea112a7ffc17f094d3fde26b84d500553fce1568628859740541654fed8322062c051413581c604d27f3c7230e713f963a782570d560a727f0c6e50e093f7e12b829c9fb701bc0368fda9fbb403c2f243b9882a) (ReplayFast.packedGroup 6 0x4248a58d311a7e0a7c17282510fb23d1231cc15f07e6027c02e805117a62f1431c8bd9077a0f3425f850917a22e9c5e0874d01523f047e282450af62f6a8b2c1a9146a05343f98419091e14d4229830d0a7217d48b283710db61d142f387f8a2cb05343f9848f06ae343c23f85f522ca0d5c2af84f500ba345c8b5c1e71a11459651d8ceda2e22e2a29ac47f14760d5c687805b19da343425e862905ba3392247c419146a1fcc1ab814d091e0d8c29a915b86ae3d0a5c5d0ff05cb0b945c54535813e025c29a448f813e025c8be4419835228d41f987f3029a0d5c02d836106be2efc5ec8453083212847a144198c721064247463980d601bc5d383c717a1123e31c805b177e057c02886610d76123a51ac7f3029a017c51a8d771a9a017c5e7836b1aa6353e2fa8cff86ae1182675c2d321fd28d60a681a906ae11446bb84b700be297c6878d0d097a18a425f8023002e33fc51a832e9473027400f8129055e048a51ac05f179e016c6758109015a057c2508485013a0eb41de83cd193200bc51a8f4502562d5a51ac05f012e0aac15682511a551fce1ab8d0f029a027c04b805f0fe628d46868a391a6a353c2194ee38d5209b26a7ca57097a456c3144a399aee28d41ab814d0352027c04b805b19ce114c21984bf0fd21dda51aca351aee34da51aca35002e007c1b080ef179128d602f8a388fe7017c51a87f3147335dc69a4a359aee2f223f9c3570046005c19784830792007c1b080f11a6d05368b283570046007c00b814d08fe120419780f1146905360a6916506ae027c04b842d07921fcc51ac05f17aa353c1ae8d468fe745941ab814d013e025c8ba842c829b45940d4805f004245ac0a6903b146a115477f836714723bb20a6d185029a3b8c02e80210fe60d741b0916c829b027404b814d0331461600f8017090203a28b2d16500b6367c0d49185230f114c3fd5185a2ca017c7515183813e008c83f91819f1a02528b2cd7717aa35dc8b5865706ae025c8c0835d22ca351c8908b931a1a3d64127518180be353a8b5c05f17aa353c1b08d5aa2cf017c6258ec506c23b42771ce9d1dc5444e77683691e0543861ae83631ded1fce02d8bff18ea2fac25184530fe540ee02f8c689dc7017c7af8c7e9d3b0d841b18f089a43007c00b8d209c6f436427541ab86ae06aa6b3c2230e35343604f80971a19358e00f801701e1052e00f8017029603a26a8c023002e11fc1974d49855a048216ec2dd1725348615a80f09a271b6c1b84d0f8046005c2e783329a1b0f2c2174c2787ce01446868c2700da08f436e864d0abe027c04b8023002e159c2b484f3011a0e946048bb318ba083c1d880789a1b008410285690abd303604b824e8caf027c011907f0cad2ee663783b3177106a66bb81a897af008c00b83330ace0cba5e5cee31e4e3a72576c42f0ace157a51cd16b03ce38da51ac05f00ba39aa22aceff06d63c0a0d4c1a900be2f3c22a8d4d06d6354c60e805d1a360d5c56481e71a1920261ab87178046005c197445580be06a46a88451095a353a228c357224106a61ab809f012e06a41b0836308a2358c6af8aed1acd11460d4835708a244841ae83611a8a11548ac8d0e88ab01740f38d1c88a30d5c0d4835d06c2017422884551a3a459c6a24455895a351c02e8ac91819114602e8d211a922b240f38d128357027c04b842e83532f5c1ab81a904aa118c5ea41a980ba2f1402d8bbf1792027c028918117822f542568bd3183a43841f3835f06b202c43fd833d08a211540d48639035601ac0378ba717a211cc889463980ba2f1404b8243179640ec5e341ab82ae402431d81e083532f545e485f5147201745e28a35034606ac0d48bc30e2e1cf427a84e70bc220220d4c1ab035218e28c0c4b117a945fe2ee8536a2fb10cc5e9517b8da63f047a88fc5001203ea8bcc35b18bd45de26984faa2eb007c00b848301e145ce2af855d09a613fa8b8c0970abe15a4127516f85660a5a8b6ce6d1de245ac0f38e3ca2d713d47dc45358866357a298c5350b6214c28b4c09d012e06728b3cac903ce343a8b2c023002e173c1998aaca2c73b141b18ed8a2c336940848df2a2bf3b0c8aec35d1d712b260118017159144ce8989132a2b7007c00b814101e1456627a9124a2a713d411281d2958b00bc5628076a2a3017c02d8d71020e33fa8a6c2290495452e1218fb0a24715ac04383e0a1d30be41cb5061813a007c0918f25025131de39f8c018d42099a3e5c1c715411dfe04e8097033a1fa23b0c06b00de1d845d883c7188d095663b87cb0efe30042fa8255012e41841299126a0c3025c1b0825318611df676e8c4484ab43a43e58c010bd617d429c805d00b60a3c12a91230aae15543b4877b20c21df2891c77121d31f2c60085f50efe027404b801f002e067407787e8a1cb017c622835f189d438602f8bd906be2f3a717c05f00b62fbc1af8be69c2b017c601835f17f51dfe14a87b70c5a1dfc2fc85d922a21df48a5805d1c2a39726a0c03500d20c7c36486448eff35043db8c77013e017487085570aaa1df4717877f0af243a2717c09f013a005c01081e7093a075471750e1a2ae1dc26a0c09f013a12746264c1d80be30741b083671a81307602f8bcf06b22f323f4c05b22991ede02d87cb1c1617d402e8289057e027c04e845d093a155c60e87b7003e)) (q (ReplayFast.packedGroup 6 0x5c01087d9049e073c3d2448b80be297c1ab805d09162c843f08e6a89170534085805f14be036c1ab809f012e079c24587e10ec610bc04b805f0fb20f341278f948fc312dc5df448b80be005c0108fa916150aae0a580390216036c1558fa306da1d8a155c14b007202b4018867f1f9a0d5c04f80970556122c5cc80768f4b391c0f38e1e8eeb005c57246bb812e18e6172824a8917189c310862500be297c66b8bc519990aae04e809700be007c095812d02420aac156848a895f12840a58039021602b41b681828917092c666436d8072053609587c28297017c52f803906ae025c02d8a5d188a2f9c061814b18d20db45fd810502ae03ec7d68681029a122c63384b7095e02a45da8c35177e1fdc172914c895f12dc250805f00b62f9c0ab810514ba297c0c18639025a2efc5da448b8942017c02d8be702ae030c08280fb1f5a1a0433786bb14ba297c04e8097003e005c05881830c7204ac0968bb5011602240918f930ad6119c31484af18d60fa42454535825a14d23b9c06d034e18d229ac0a900ed0db629a916900be0db229ac05f18d212fc02d8be7096231ac0af87750a6a064c14b453580be027404b819706db0b8c61a414b80be052c63443319e7e0cba0a5c05f06da053401c805b17ce311452e8a5f06ae008c00b814b020a03dc5fd84b909821dd43b986290f4a15ac2b483310abe14d23d2c09700be42c461a477580be319c2588c6b07d2130425c805d182e297452f8357013a025c0288023002e00842fa853517ae0cbc31483ad05be065c095814f055e0ad45da820900d600dc05580771852152e871864c8297052c2a5477385be0a5a0a5c05f029631122a5c05f06da319c0a684a1188a00e45fd80b10c72152a36fc4130ee5152e02f8a5d14be0d5c230854b0bea18ac23f85350cab2f5c314463980be016c5f3815700a22cbc02f812d176a027404b801f002e04ac20ccd4901110dbe0968b5686db053402f805b17ce00e41b68bfb020a0dbc81d805f18da311420c87810bda14f489f454b8eea0d5c02f8023002e1dcc197831318b5106602f854b18d90dbe02f814d06da2fec63485390072017c02d8be7020a103c62285f50c720dba1b6c05f097e31a20a6c05f0072311402f805b17ce0d5c04e809718d2118c12a912118ce05346788bfa829b0414251877880730d5c04f8097007210cc1b6841900be05346228c4306b231220a6c41906da053429ac05f0352316c633836518d906a66748c6506b231e20a6c14d22b600e61b68419029a06a402f85350caa1e9401c8bfb02973cc461a4039983a2bb41ab805b17b62f045e68be517f2057c22984bf1a7e052c6748c5f0dbe1f846328bb30156309c01c8c0909e6157a5e0cc51097e35dc5e04c5186b22ff47988c368f4b19541b68419029a017c6228c4317ee0d6425f8c488cab14d41b68419029a06a41ab805f02b61e9452b8a531792311462183f306b20bd462484b718a219545d88bbf02a2358a32ac655013e025c028801f00d602a401d8661048608f42178c41184a0eb403b812b2151314602f8c4500b62f8c22983f3013e1b5c1a385030a1a15f462847a586da017c3d28d77179d2efe25e86290fef027c04b83d1085d1e960d4848502ee053420c836d183a34843d2835700b635dc5e68bbf06b6114c5ec87e10fed307600f8017096e12040748c1c9a4306a45ed814d08320db43d28aed0c5212f48c38d1b80b62f941ac8be899d30d7c8bc4c1d983a2f4a5edc09d003e3dda576c01f002e03bc51b47f78c2e188c57684c88fc3007c00b85cd0bea18ac5ec8c6514c21f9c0758317062612043fb8a4d0fc12abe1ab805b148628fc5f2835906b62fa45f784b7097a17d455747a580b62f6c3d28bbf17de358c2fa916e97b70d6c6bb8bcc8f4b00843d28bdb17b2359c61e4bdb8c4e18843098625002e00842fa81cf1eb20a5a3d2c4530c4a0d5c674862517b2303c2808d210f4a1ed40e487f6978b0b945c9453586da01746bb8bc486db017c02e853506da35dc68d4aaf95da18a21b6c53500c6053402f8bdb06da356425b84bd155e34d45b086291ac6005c01082b5039e44a2557c4b700be35dc6bf8aaf00c60b946954d7f80be2e4c6954d5988a20db61b683670a6a017c6bb8d4c9a7f052c7834ce98bea45ca5edcbdb06da0d9c29a841906ae027c04b805f22be10bc2b5824f1d092f6e1b683690a6a2f6c04b805f03ce3a948628e3897b705341b683670a6a0d5c02f85f522e23a84576c09f012e2bb25e8c4bf22410db629a8419029a0d5c02f836d1dd60dac02f8eb515f23bba1b6c357013e025c219805f083214d402e8e6303d60db251ac4d309f10db620c853500be016c6d8814d097e37f4084840f1d6a3bbc1b685f50c731b6c3c087450bcd14d603381a906ae053420c835d06c20d8c29a86390fe7114c3bb463980c6027c04b805d00b6007c00b8da515b236d46748d891b7217d43c084330bce11fc25e873f0d4203a43b490030ed60abc31481e720d635fa29ac36106ba10640d48357013e025c02d80670eee114c2178db488330d5c0118017065e007c00b80ef0831123e02d815b02be2f7220cc1a9146a0fcc3f983571a1e0534242809d012e01740288a3b0832123c23f853508a6459431c83631abe348c68683bd079a12fc25e8d591946341c314806f014e) (ReplayFast.packedGroup 6 0x53c630835918ea07740ce84b518fa114c8a741dd861e44820a7c039020a2ffc5328a6900f20d5c04e80970046005c0a78199033a3794173914306ae2f5a0a7c3571aa22f5c5328a6900f22e2c61c4079807201e40a781dd020e312a0eec14f00b636aa0a7c03901b601e43f4814b06ae016c0a78be306c22f44682414f8072036c03c87e902960d5c04e8097020e07740a78453189a12c40ce87b708c5077601c80db00f21fa40a5835718860d645e88c48829f0aac03c8039020e294c06d87e914ae052c1ab809d012e2f4462483e703ba1dfc0cb8d51098212c4626815f0e2e0eb43b086550256017460a80510042053c15a82af1762082405580770a9630920eec05d00f200e40838c1506ae036c3f48bd118920b6c60381a30556008c00b833903ba0cba19cc0790072036c3f481930f1e03743da41dd80f200e408383ad0ec2030c06d87e90296027404b8051033204ac24181dd07aa0f145d88c47015601dc17c833885b701e401c810706ae2b2487241dd80ba01e401c810714a6036c3f48a5700b637940ee86288557017403c8039020e294c06d87e914ae0d5c04e809700b600dc01f803d1762310c60382ab15aa2ac431484c1033a077616d828880f3052c01c8017004207742458c4906b243946218c3100f200dc01e8bb122a6301a03cc66d075a194c0ee83570072016c5f180c3091631240a58359188630c425786671f9a12ac872805d182a294c52b809700a22f5c5648c07034618d417c8c4707860f1c1708bb10156413c03c466d83ba0d5c2458c4902960d6438b8c428ca707740a5848b18920d6462183570ec20eb438b44af895607740a5848b1892459c01c805b17c6030c0a68c4d0962105c40244ab83ba122c624814b07ce00e402d8be300a22fdc3af80b1082e2cac02d8be302ae017460a8051003e1a047e28183048608f40958c4121523092245c357013e025c219805b03ba2f8c0a587771896114c2568c4c8663027c04b8a4a83bb01940ee42ab8046005c1e9832e83bb052c1b1836100be01740ee915f1cb23b540f391591c5507760a5835d14ae0d5c04f809700ba077475d8b5f1ca6079c7138e83049e2e4c1138433096e3d620eeca5706ae0774150915922650a866868d0f013e025c5c9842f0866093c1e48f5883bb0d5c0a58363013e025c0ee8ecf077a10ba0eec14b06c600e402e8e5f1d1e079c718805b1b5a030c02f916300620d5c028806f07da0be40ee866717a203e46fc41dd80b636b402e8e5f012e014431a877303ba39fc7d7821902ae05741258df905ae3aca0a6c15f08a603ea0a5c14b224e052c0a682a1012e2dd2150c05b00ba0a2214fc2b70511052e0a6805f053e3a8c1ab82a10296053414f8bd106624564155436d813a025c00b81970332022404584b907aa3d62198c29f00be3a941b58e68854305340a5805f06ae0a848898bd1059d0a860a5805f029a0cc46a782a086630a7c02f835717a23e52187c1930f850b3e167836706d23c02167ceeb06d63bba15cc2230ee90a8677683671dfd0a7e17190fe83ff027404b9169032e12e4260814f0c5105360a5803900be01740a68df51bbe37ac0ff8c0d044a0a820ffc05f00ba377c0188cb5014e07fc14f865100ea08343ba82a183ce374a14fc05f00b635c4061805d1bbe036c8a883571f5a079c7bf81eb1ba637ec7028ac91e4e37f41b38e0083ff017c65a805b1ae2030c02e8ddf01b64544018809d012e007c095812105320a7c6fd815d04863dfc33681e70cb2374c15c82c70496083410c81ff1bcd0a7e00f809d02420a6404b805f05a642a46f3904f03ff017402f8ddf034e08f4053806b06ae0144011801703fe1a5434b86370ca6079c39481eb1ba60eb41878e05109637f20a6c14d053e017c750814b06ae0d9c1b582ab00be3a5c5648ea4853f0a7c0a5803900be297c06d809700ba0b3c245833116c239541508edd09023e8c8948ab11fa64062198c3570072052c1b6848b06ce0dac167833100be297c02d8023002e2b6c6d88dbd1b8217d48a08cec89170db40a6814b0072017c02d8dbb0663030c37f90fe859f0db40a5803902161d8a14fc14d02960d5c30d8627053e1324167848b06ce0cc2245c05f0832337a198c62500be008c00b8a39083211cc1988cdc859f0534313861b053e1324312814b0072042c1ab809d0046007c00b8071025a1d8c157812908e63cfc2558367065e04b408580ad00be016c6d88ee90186055c1d88ac4853f0534150814b00be106414f8ccd00ba017c65f86270c42189452f809705ca092c0f3822319710a860a6814b0072042c02f91571d850a7e01c812d08320b3c312814b021600c404e805f003e122c20b84ab02420ab41508785053e3a02255c05f012e0ad4159824b1d41122e0ab80ad012e2d443c8820d0566092c3ba82aa859f00e402f805b1b4e36ec6558417059d106604e8097003e005c0a28418859f189402f805b004204b43c882af056a08243d38d93053f083c245414d813a017c02d814d02ae05646d38daf09560b3c14f82c4895705340ab805b00be056c6df8adb029600e40858a5f01b60d5c228849909560db43fb81530ec505361ab809f012e0534219448b8c4e188402f8a5f0eea1aec70f42ab80be1e920a6c14b0072042c06d8097002e12bc155814d091642cc3b1809700be)))) (q (q (q (ReplayFast.packedGroup 6 0x1fce0bf881886f70dec3f5c5370ab11ee630087b88fd3112c2d082688fc318147f247b989a2409a3dbc5d51fb91e9e30089468f4b2f6c5c547918a76378a3c7c0af22391e367068df08ef3015c856477382be3d4a31ec0af0c790cee207833a8d17042c345476f86c633a23b0d0e122251d7e0558b228ea73664749474d81562e223a5c2410ea51ca602c874c8e2f00bc3a541ff809a07fa0a7c3e5029d01e60b780788dff05bc2574039816a00e229ac0370a691b7e24191228d77034488d40f980aa03e22ffc62b0bfd1a563038609024e009c09280a1075605b404a42a182de0a82336c16f1f01195e2ce846c8cab01b47ef4653880e3efa25ec4bd0f7d18e62e586050e7112f625e88108a97064c87b44bd897a152c7ed87a90ad220322a5c6010b963f9a25ec6010b9612a6035806d1e3a085224dc25d0515123e0e390d488cb009400c81d488c74204000800d1ac911560598ad088a316fc29944198b820a3a1e2cf8900d10f0e0d3910886df3b3c76f85611cfd0db618d909686770d841674331935215bc4d5430f8bba134c29642df85be3d7a173cc7f05bf3a7422a42db8a9e15344d242a181b2443a0ffc21909ea06bc0e941b58b860c040d5c4db0055053e17b83af072d052e0da820480f3100c239849a807b00f444881c7113100f60e181c5114900e610d80470111005602d8039002a052c01e835714860d846e3835d1b6e0a846cf403d80b62faa01cc03900b60054521807902960d5c0a7835d06c20d8c0d5803d03fe44846e485f519da36720ffc3570356016c52186230c3211ec830403d86ae027c04b8023002e10b4197803c8333120c0a9414f802a016c51e8a41007201e40a5845117d20d7c71784170bea200c028d00f0bcd00e600a8079029600e40288199029d06ae02d8d0f15b106661b184ad097e0d5c02d81990356056c6e683c51b4106ae02d81aa83330d8c25f805b06ae06640d5cd79078a35aa0ccc36306ba0d5c02d8199035636e41e28d9a8357016c1988cb1078a329a0ccc10b015a00c4250836f075a06aa0a7c05100b600545218079029628fc0a7848b08322ea402d80151486014451f814b00f2053c24584bf095a2fb42478bdd096e128401c8037015204b40cc820d056a1e345a84199802a016c51f8a4300f2025c31c8be0829f0d5c3128d0d155d014602d801500a22fa41ab80791486052c01e8d0f1aa238bc2fa8ced17c101461ab814b002a00f402d805d06c20d8c6e48d8b1592079c6c0403d80b6346c1ae83611b690056028814f00f2052c01e835d06c20d8c00a81991dea17d41ab82db00c607fc74c8ef322e212a42324051829e052c01e8039020e0d5c0284199829e0d5c5e88039007a041c0a5814f06ae014401c803d020e052c1b1835d002a053c061807906ae017425084bd095a12dc0cc80ad03fe399c19d830e83ff00e401e81070fe6052a0cccdff078a37a201ec015029e00e403c814b007a04140cc8cfe835304e4045419986ae17d40d4840f17a207fc1ad8bf8807b053c0a58357007a01460cc8462807b00540a78079029600f43c085f503521ddc256845318c60d6c641403d829e0d5c2ef8460802b053c03c8d4f002a0d5c0a78079029600e4028803d020e008c00b833305be44b42f6846085bf01740ff82df0a1230645e88bf285bf1fac07087b883ff31e45e88c0283331fcc12a40518072041401ec14f00f2052c1ab8023002e00f42f69145226900f61ab8461029d005601c8199020a1b7c1ab80390332041420b87791aa202c40ab814b06be0d846878079075a0b7c0ff8a61177a0f1c1ea8c73187a0054172803d2032303a00ac14b05f20d841af8a7114da017460f8039020a055c058841705be2ef4530875f018601e40288c3d05ca40643b78c0f034600547a88f7f1e550b7e01b836e83ff053c6a780788333052c1b08357029e01e41e181ff03323d0c70a4199813a025c011801722d206646f282e7065e0b8c8c18d0f090618a41ea8bae83ff0f0c0a5835f06c20d5c687814f00f235442a591830982202416f8bbd06da0f540c981fe85bf343c2fa82df09e2157a16fc5f5230618a423282df03fe2eba2a5c36106ae2be470a43c38296053c01c83c300f10b9e173916888cb0b9414b43c3806e0d5c57c83571a1e0d845eb8023013e01c42a5907f002e0cbc1e18465075a02ac035835f07ce027404b805d00a2008470a8c1f098212c48538d8d05be057c0cb812b056a0abc03b82090c9a438c617446586ae11942fa85f31c2a3794314454b86ae2f5c0118017065e103c04e80970a963cfc2418465033217d470a454b8046005c1978bd707b9129e84684a6895f11cc09144ab8866122e25b84bd0c510f1632b809f012e17d45c991710866157c12784b70b9e3d62187c15701860c3c7d686810306061c09682c71726332a19dc4a102ae02b40318097002e0cc41878fad0d02060c0c381e702560b1c0448253168a08b470e430f829a3dfc5e542db9a1e2dea0a7c039029e041c3c1414f8296053c16d833b0eed0b6e0a7803905b62ffc03c814b0ebe055c02e8c1b01860d5c04b805101f2199c1878faf016202a463a8bbb18720cc463082f5007e1dcc61683398436093a187c05d1836090c61c8ceb18ad0b6e03c82ab9e6230e20eec7130d85053e0a5803906ae027404b810517fe) (ReplayFast.packedGroup 6 0x371c27c4a1993ce267c29e8a18941f13e4686830d1bcd275e54e89b91bc62752407ca050d7e203c0dac9d30bb2134c2e7860904ba34340da8119141e275c30b85f91a7e111413a8f390a65283e2698d0d0bb2409430b8c34939f052c4e5c275055106d626985671b8213e419181b4901f172c40789eb13963834507480f8ace37044e7832509f2203c6e349cf9aa21d4439589ab145214f44e74a0593a628142a885570a721afc30085cb0b071d4439585890b06105c1984a198c021d4439589e70ade160a502c11d1409281e1868c2e940b1afc4e985570a72172c6a887510e56273e5388588935f0ca427e484381c2210a35fc11d140a172c35f87550e0e286c4e789ae93af28d41908444939f26fc6f18a06935f275c4d78f17087a273a35fc11d140a172c4e989df14361d4430587550e561a74383811d1b82120c2b3880511ea281c6e38fcf07222b142b785611432084c2a886be99ff0c346584ac58ace16142c1840f0a720f7427d80710382085a506c5771d59277604d849c93a704742c949378c0228b2497c3131ec91d0630087508b27164c51c8741127224dc3db892e8e832b142c98a39125a174e49b85959e4637aa2c9cac50b2628442ca85cb141a1d543838de48b2b28342e587550e0e27744f489b30726274a2c9ccff13b6172c6a885950b263f722cac5cb1aa21cdc3a08f69185e0c346fd85950ba6282c2698d489bf735445f64cff958a33fc7008dfa9a93179c6a482669c2b134c27e4e019c02383621d86030b961d543838a9d1e2e2802700c6030b961d543838a9d137137ee30185cb0eaa1c1c50d843b1e2e26fa67fc9b513be180c2e589eb072633fa6f8c17f059937a621d8de908230c4c2088449076e1b9437b4d49838235226f5cfcf124a37a61c989469bcf10dc6174de59f9e27341c98a2c9bc710ec78b4ddf803600a41974a058c0618045024dd38b9e134c83c4d518c0235426e6c59b04cd371e26b84d51b5d140627c850109ae073a44cc4830ace020c44c4dc18906159c00e808306562f026dfc439185d36f600a8770836b36f46d7801f088a06d26dec025088a36326ddc265055106d62e78d8d036a3d2c02e805f0af614da562c5671b762b14192906d022a04640a58d890bba08142ae81bc9b7718c46b14cdd8176337240cc097103136de0818288958b358c3188567158a41b240cc09f103210cc1eb49378c06180449b4db59276121c49a4db19f0a0bba028c5c500a136be08c802a84cb098c132802a9b4f172c7a34a0d8c0618045064bc197820f7a6d0c3df1b3702dc2194d998e9e1c0478b4d9385fa0e926c6c5cf0c12098c26b85c29b17063c1774d89857e09746824d7f8386099a6b8c5330a5e359e2048f5496f7159c5bd4d638b9e159c65a4d59856e34fe2ed825d055e34fa6a8c603141d2d7e5af90ba9963180c6584d4f8ea245526a4c53909f934fe15481150232052c68241b58c1200ac13181b4985341b415f8c289a5717545f64d218bba136c2e14d1b82960aa22f1c5c50bc5343e101823896bf16545af4d0d8b9a182412e85db0b852b1656282049a0b040c14949d39e1e274a67fc7550e0e3c3c4ea4cf1887a274a676d0fb19d7437438f4ce98902048a66fc43913dd33762418f72999717243a84cbf81c2112a562c4d7158932e618d8c2e996b18247924cb1887630ba2f2c0e10bc932ae06f8848990716942d4852c98ef32642298ca098e7433c2274c6b84ba41b415f85db052a052c1454c638a0213ec195900698af103c2534c51a1b209b2620c25d0bba0a3a35fc1c109f519ce35f8673022130d622e85f6985f172485f4c278b92309c3aa481f81c2207a614c14b0935309e37c911e9087433c88f47b98df619d408846e782fa05e4421436d863617243aa87370f721b9c38a83bb041e0db260fc30922153076771860a982f05f45594c0d8e3e1c8435486f9181a09aa2f2d0f90bc930362d0844c98130fe41d24bf38d4e1aa437c860b0b3211325f6c5cb1fb92fa6815844e97bb0c0c20083a497af0b0c1544bd1861203647a583aa979718247f94bc587f210ca5e0c3ab07f20f825dfc2b101e51f7600a87dc971302845c44bbb804e00740774bb5864a1b7a212c425014520660118818975317343158628973317544fe4819813e0eaa185c30b0755195e30285cb2185163637c871e8b17195c2c5858d0aca1c8c23646578e9e2064380865697173c8c7e741bd837a06bc27d4b89841600a41d54b7b864a32ba5bac16b01a2048a2f2c5e50fd31cfc35086f30fd12d8605d843296bf31dc2f34b578e82179a5a8c54100a1133e267853b21912cbe401844a9657038c1364a358aa228d2591d02b08992c862fa8bf6961713442474aed85860a32572d0a117912a067b4826c85cf038c070882c85bf0b7c17346f188763f3c3788448903b038c070881c8a8f151c5404adb803a075256cc5a50c512b560b182ee95a3008410540f38b9a03ca0dccfdf03722a82564c56f13cd2b160d784fe9563038c7b84aaf8a6e14bc2aa8f5494e3105c4d54a6d884611642624a5d809a0f82525c32707c129068818f70947b0cac0e684fe947317142e4892a914b058c051429d8b3e0a7244cc32b07c1212e02a8fb0904b038407188249033180481347b1802a1ec2404c44f1007433413647d5802a1f523fbc5c70f71)) (q (ReplayFast.packedGroup 6 0x10fe061843f08ad09563cb88051d6a17443fd87ef087209543c1429b84ae0a6a3cbc7fb1d6a17143cb87c70c0a1eda3cbceb51e261cfc37987ff0f7a04743cb8f071ee21fba783c0e30fdd3bce789873f0de63ba688f87ee9dc702b40c08fd900d13ad62ed88129d670d7477a4ea1820e04146014e9d80ba016c2df85b1051d190632085e093d3134c02f805d13d13a6629481e49acb04146b2491f810e247a4c9c47f1325152e317854a947b15ac51e4e698ad239a26fdc6091bf53a5e02a8fae87b701548bd43d987b6188c1ec4d6582ae03ea3c7c367006a01a239dc1090f1e0d847a8873b0022000c6b24be98b922fa2749c24901453a067b18b989cff038c8014de580960cba6d5cf6b200534e669c8c4b020e36aa3b0c76118c2379463f4e7d80fe0f725f0c10b020a2f8273dcf8f0129149e29385c29cef0acc0c98fa29cd717742994e6989ae072c27d41bd837a082a733c1630251398e0a98e4d8196406a723c0a1074e025271cc1fb042535b66b68bf722922f2271bc6050c0225b20b3c1671a920672717c61b02a5333e73b8ccf041e388254cca990c51203e02684f88ebf00ec3af41b18b7e06c44074e2d82da04a270ec0251f8d35d617e802a87530ea426a82fd09fd33be6ba8d0317aa04246774e0d80121b7207dc0c301f535d67068beb021635d2706c105020e2ffa700c561040137ee01480250c0e04a47c580a11bd741fc04a4de9a0920a3a612ce7b184a0d7473e4a398b9628e26f3c407069d37961ad8c6899bf1c4c66f89d89b8f177468d85c29b7f00c40344db5838606e26d8c1c3154136661478d8381aa170a6a4c0990589346e12f8d1a8f4301743d04ac1808e2b0269fcf6d0bcd346e130802a987739340f58c3a99e3396c71681e718951ffe40287ff090e1fea65cc961154224b2639c08721b51f862e587e098d721fc61ac48710f92fb672291311861118e02c84629733012c0774a6d89022ea2508c0cd019e170a4f4c5510bb214ca4e9c261051526060b382c492ff39140f58c30923f120c7c3491b8bea3ae23d0c05b013a0b1414447479c6e099a39ec0150f411c8e08c81b50c5e064c157906d057e08146d8801b01de3e8a21ec11d087a354463946f18bba14ba2f1c5d50bc5174e30089ea88db0c6c48f443d887a1c8c49b89ed023a1cf43898937139a1bc448d443d887a28b450189ed087223fc49b85c7036a120408e8a110ba61c1c23689d303922522235c5d913d110f64bf843d036a12044f5843b0c0618ac2e3874f19621c0418b846b130226aa21ec97f0bb610f421d8467036a120408a8a6d08762fb43a388e494db18ac2408459084629b44c985f7093e04e429c84031a9233b23a3c43b17da18ac2e38b9914da12143a34bed862e150c6764b998876180c2e385d30e0e11b44e981c9123127a63158459137715542fb443d836a120430185c711d627542e9843d0e0e11b40e289d292ff31ac4bf49938c56116486f497f9a7e0adc08e8d51186a25fa4c0c48514d9247e18b8992923727a465c89c88e8f247c235473d93de246c4dd4723855e06d424086090ada2ea2389c43b19e114ee29d856f1a35109e213841f01450db63918f16836b06d44c0836d1449095612a8f1286db0db43008981036a250c5cc8bec8dfb18046cc41ab89b206aa12ac73f0e7a1d1c37986fd0e2609525a8cd83212d26061b685c5023a35445a8436d86da26040da8a2686db260447f8981145a26046da811d0b8e24dc3a78701129228440e4836d139a120c4e98fce8d331a6435e4db5930227b26acd01d0835352618683d89a37171c8654c738b8e2d424dec69b03ee084a4c0cc6b137a06d46398a130c02260449e85cb1ab23caa639c9bd18e6286a1b6c60106d9126e12e8d1b093531ce63589bd1a7e0adc4c18601186b171c79549bd98d626f2598c1c711b52b1618b89b486db0e4c1b64a71882a129a514c0e11839274e1c885c70c161a7410b807104261ce438e90970ac20c344e990c6937b26f40da811d1aa227f45048a9d0e0e1d5450cc5cb128526f62e3811d1aa226f46a887510e9e1af438082cd02fe21fc54e887c937b25fc4de897c941f171c3a84a0b8c0230ba502c53902ee1cd24ebcd8321ad1cd639a85888e5b1cb42c449d3881e0f624decf231539247e38385d2884b006c598441d883a109211ac05f04690ede1c983b68de30e4c18d86f092370c6c6df49179e720d52404c0e1101120660708c72901f13e402681ce836b04740da45d38c021d522c9c4151ffd12962058496882302ec0ce80a1086109567b88457020a12920dac255036a24ea12ac255036a24fa12ac411036a174c1928dc10ace164c2ab84f91b8e36d412a473382fe353a2e9c1b5125a17242e946bf88060e9a208c4110b25160e1fc83a6882310442a88539036a160c49f45958b92432a2c1c92d1aa217242c14411836a24b42088819061a06d4658893a882310440da891b082206d448f85c91aa206d42ca4411836a24fc49d892d1bd2245c1c9843b082224622c2c7130e65140620a9038836b047450281b5101e1afc2e585010b091cae87784f88b0b35443aa87070ea21cac4eb89bd141610542b785848a0337042b3880f140a274c50783250a01283e40c830d1b82159c6a885cb1432276c3ff8dc7141d28666588a189033370424185671032) (ReplayFast.packedGroup 6 0x437202bc63b078500365d3800d02ca32743cb8c9901420d9c1ed8c9e801b059464e800d07d2426a006cba7223632240b28c9d22260034000800902d605b46438c9502120f147bf400d801a323488587971932015c65285151926327c1be829080af059464e91130f2e32640068c8d00ae05540509117048a3f14323878f192e0bec588511b99263cc46485113815e2e9a885c1eb19451e5e3cb91129c1b0d645b847979c1a059464e8163191202c41f3873b8e762e9a231c57b194905960b28ba685bb0e1464f416582ca328c53c8a77193e324c648838517c2028404c843305ba093c2b5848a87b73efc64b42838376082a0b2c00d020307ac64640fd86f23db2032c51d03c9003685d8ba722162e9c0068f7d191643346438c9304ea0f6c3cb400d88c6328c5d385030a2e147428d8ca519320fd40068c8702ca32240568fa1192e027453c8a7703c64334141810120f6322a006c4631946145c652851d19320fd45d3800d194205d40b483db1911003664c8453194a140c0aa80fd0cde1b5c85b834700ca00340088e971e5f091c88144638132324c648827b04ea321c2318f2f1911445e3cb8109222705ac643510f86f229d2885c1090f2f32243cb8c92a16f114c1a25055870a41623cbc0991e5e32421edc46319462e9c0568c95014229e453b8c9320aa32941ed8c990a3a1e5a1edc155048e0fd41ed8e0d88a6426a1edc3db109601b40068c8f068e140c85c4463974e32547068ca503da322c8858c9908c6426e0b78ca09c1b2e9c056816f19420fdc84d8c9502aa02740298a7914ee07b46458c93035a118c7be827d04e2326429185c301b241ec64b904d216e3834321510b8a523df2231c0ad02aa02641b1845307e6118c11f8c91191e442610c824ea1372e9c1208247191e3254648909b03da322a84dc2c32135440e8598c94a1f7100c65050e59efa433464550e381722942870c3e505ee0e6207fc15d00aa002c7e28fd50d12003c0f0400b8012002c07f4d8381a6360a86fc581194543765a48ca4a1ab086412650cf80da08fc7e25087a10e3242866c1e7192609ec646507b860241ea85dd0bb1925415e82b8186a18f0b4c64950c5a02e42fe1718c92a17709ec6434b5f88062d7a859c27519253d862398f60a16342e464750ada02a0a6a853c2b500fa054a837c2c920de35fa653cca718c20d847784ca786b20d7463a48d59af6083c653489585ce21da448c3e1009e120c0764835906a235444a80e11121235606e80df11a920d641a881701c620ba850c48307ad372e8b08c429a8b372c6a24d55a14235541d98c9ca1430ed41d78c9a9f130ebc7c4509790d224860708920909f173c4274b6788be2d9a814c0a7205103c602180f09fcb011c2e782fd1fc942562e682971545423620483549f8f42e47be82389c9f173414b8a529957011c7e3434180220d02611cc231c62397c0f38c4e9847308c0f581e9180d308e70881ed182925fe4bf8e8e8f1b1e345fa42e785ce32ac45441b183620742608c1e903d63042609ce4f1826308c6024c139c9e07b40f48c12a1030d841ac8c64a0f30d9477f41d7866600a40eb506b803600a4199506186d60da46a250539ee21724815504f841e3422794c56b1e51383e2da85bf0a590b3e29c8363059d308e0f581ed1c1d2ebe6118baf041e3012228c5b508a141267f8852c98c7159c631503b8ace13e2568c23915a2028a813c39d092211da80cc5cf20313cf6495831b12453006600859f09cd332e2398f3c927b332c8aa48d7927a071446b4b1f809a2c7c19948f3838e070c479501d838e3d2280cc22503a1403e2cf8266a00f173c2e6855e9e9313ac39086a91b9a3d227f9d0950d593f9e0c984c69fcb0f1c19a4fd9879a3ef27e9c0af0f1d3f1e2e78aba914f230c07088a69f6b02d40a94c6b98d622127d9c5dd05252d7e184846f075515062a08b5e9f630a2c14781711b32040a48dc91b1de12d7e0e38b5e9f5f15a427d4f95882616227c9c40b21451cb639684ea9c9f30f472781e71c452f9e029805500b22f9a7c7c0290042006c1578dba9f1706b47dc4ce988f233a27c4c2f70732445c18f48dd808a40ba468c8dd038e23427c0c21d04993dce6f582fd012921062e485cb10813db61fd83529ed7131405d84c6944315345104f5f838607144a04a218a8a14fc5104f53806601a27a3cc390212367a0c2c68303093d0e0f2827d036d3c9e0d98fb89e4b100c23991109dc7055c0848ee29e47119c091437386e60d32787c2f907da0d0a783c02f00d12f8604c80a1085d17462e88be1178d3bce2b484f89dd318ac2654eb589a6154427d4cf788020c0c1aa4ce599ca260c42e817b1169339667288c702f22212672c17f02fa20b257bd0690af9075e02681d68f73176c2fc444f8f72113a48bc403074520160268d748fff0f0482947ef8c5611642fb47c782c602ec7d947b78ad609323cbc27104fa245a356c3ed05f20d022efc15f15ed03e629a8fb501f11746085810919c9115e05680f900620f1212ac45704aa177c22f42558ff61ef46bb878308ae0954409809d100a025c2e8819d0fa21dfc0bf85f519ee03843f745d1852a174435686f51dd1174602e805b05120a3c15b825d05361f1a22bcd7708ae016c69c878288af35dc3de87fb013a025c02d878319de067414a8ef31025))) (q (q (ReplayFast.packedGroup 6 0x43141a28c88800b093c5d3811f04a608741138c8f1916079c6468c931e620b4c64480051929047e1298a7914ee0b94649401184a604046518011023e1e5c64c411f823e3234281827c8023047c64685030022326413ec50d0aee3292008c1010a06047c6468011193a00348288155080e09f42048ca484fb328464d83e500de444c1638ba700a609148638c9502c241120aac05f0145004600682dd194a1434008411f8a0604046518f7d2172047c64e8b93049e0ac411c85690ab61cc41c28f6e823f140c0808ca32172323c0068577194a41f408f8c99174e0a440aa8ca08203040428185de823f2e9c0328af882032e9c08f805d0201047e5d38001001a29e453b81eb03da177c6468c8b192641f40d6827d07c609c408f907b192e0da43278c991f420efc7988c888c9f325c20083fb06960f646aa89948c6b06dc0f245df974e07ac0f68c8d1efa322a24ccc912212322a24bc5dd0a590596127820d02c90f1687d8c9a872b0f9c1ac8ade80cb0e542048ca521be20c40324395872a003483e41fd801a101c648839520f900166498c91047e01b41df80ad00ba003413d8005190e32741e2884b03fa193c63b43c5817a00341f1907c877f042485d43958172322405e8c9d068b324c002c27b04ea09f41388c87000a325216ec2dd19210cfe05d83ff20a90b7665183ff14f229dc05e826585ba10bc1328c93017a2e4c17282b98ad6093a132c42f08fe10ca0efc0010bbd047e0568c891922444c64e800d1fa2324a07fc103190d03de0ad90ae802702f47f7400b974e004c648805f19320fb464d805d191a324c04b83e314f229dc0f38c8b049e0ae411387a509320efc2184001804e198464c800107c60fcc1f683451941000600f800b1942000464e801383fa3242000c001194a002c650801f002632247c98c908027002c65083c50026198464c80d10e76321a000c00b19420f14009866119320344643801f192207f464e80010e763222000c00b1942324400980d1190e000464683c504ca198464c850d01fd004e0058ca1078a03446438c9f0016328400f801302ae05746448c950962324485182d72229004e3308c9901a2321c02a8265018203dc652811f206e3a5c009833f000232340688c8700aa03040ef863500c22e9a009c0d1190e09940608e9700aa3f143448fc1000232343308c9903c2004c1a18067174d03de0008c8d001632843308c9901a2321c02a8265003e143407b8fc51f821a240f08c91002607f41a1908d193903de0058ca1004e01bc64d840301ed0d1664d80f788e60eaa000c001072a198464c80d1190e03045d383611e5e140c1a286d31ea244148814001872a002c6508661193203446438265004a327c00080f7174e042464484b10746326c7ea863c80032e9c0688c87072a002c65083c504ca030400088f102ba440a1d1c403199500063308c9906c2002c6508027001a01bc0008c9b00d2100c23983a30c96125c1d686ef0942106a1cac00b19420f140688c8704ca030400f800d193a0e541fe8c8902ae2e9c0848c9f095a125c2398c9b00de23c21e2c01f001a029488980a307fa3272005c00b191a00941e287731fab140c0f243c58cc2326406080d1190e057c22982650ffa3f52005c6611932426c652850d01a2321c0af845304ca03043b9800b1fa903fe07f83c51929426e0688c8702be198464c845304ca030484d8fd5023f009c012806d00de323c64d84050416047c1d55065a0ca326a3b9c6611932034464380c1003e00340529113014632741fe83f919421dcc64d4af987f632723adc0d701b214aa330c0270cc20fec2048c9d194a327c3ad835106fa437a3adc66107f6327464f8409194a0d2c649858115f2328a330c0271eaa43346468c91004a0034330875aa19b2e9c0f5879719451d6e0688c8704ca0304013801f001a29e453b80a30c9e029405c8c9d174e322408481571fae3a5c7a880010c9201a406b80d906ae0dac3ad8ca28cc3198474c8ca49fa30b8c7e88c9ea16307ac5d3509b803e0034052911301460ffc64e452b8a4614ac2e14f7f993a02f46484f2f804a0792132cf7f04ca3cbc652508d86c22e9a132cf7f004a09941058c8f047e440a132c01f1efe009c00c802514f229dc13280d903ca149e29085269eff3234121823d192a323c1528f7ea10f32647df8c9e9eff323411e8fbb191d38061228ca5001a0ffc8434b1182c209dc64a4831805242341a88ca521be1e5e1be8c9e8e6315645108ca28cc30fac1fa8c9d0023193c64c400582ba01548898109000a1e5c32186470d9a19947eb800900221984652883119320f9c39890cf0a0642c23cbd11314f229dc3c78c97060201a41ab836106d63264651851d06a100160ae805522260004002800300663f5c645866f1f5a3df436b85030e6232642948ca50cc30fac1238fc48c7732540ae86bb190d177e006810287b743146444291852205840ad8c9519120f16863901685230d8488983f500b20904036866b0cc23d4436b8291078a143464690e5190e114c1a085de878b01b412083f50522016488990090c76198436b8361216e321c872874b19190a4602c91130cc21b5c1b0800d14f2140c85b8c870206098406a90cd1ba611946454165848238020aac50302aa3234129824f05623f1c2b48559052a324a0aac5030a1a) (ReplayFast.packedGroup 6 0x16c20c8e9d1a1a1e82704c45904a938060ea8bec9bb701745f644cf8b8e133a643cf9101a205ac6c4433b867631e47598f0086770cec6438c6c9b8738642fa8e2097230c9481d4b23972209a42cd85a1164523ce26b81ad09f5235e47988d69b673eac6fb4dab9f4a37aa34ec69d1c710b6e2a282da9b4b0ccc197856722ed36661ad90789b233bdc78183591e11362e78c8ca909312b5e2518ad6995b0ab415443f585ea01641fa8fc29953181c2e1844188861104015475b86921d6c015463b995218ec65683b51b8535e62c08eac9a43132c0b484c483fb07f404a4d1187a63ef211ec04503a90806302896e834f069c11e82009a0f172c0718c1c99bb10141d24cd398ba3edc7a74ad787ca02c407b8ad6999702640508432994f121c4d14b31838a2cc2652d04f0001328e1268e88994344646084c9f817a10ca64ed00d03e9326e0b784031eee009c83f4661838e1514330473b8a8a1cea2c4c4150b1132662a99176912b134c0ef42e785ce225446280dd12591cae734872a915722ac4834add809a2b72098c0dd1b5604c2453cf6b032e131a43ac0b3032d211e89b90d2905720ac45380df01ba24aa415c8751056038c4234c979b5a35f42708da4992b037419c85a11b4d324e6838ea11af132462df877293af095c0e389d6991f16fc130872a9157323c45580e11035323e07180dd109932361058230991716d42d685bb0b820a0a644c3f3216d321e1af9080990b0acc6c54b8d82d22e3221ec4df087931de1f690e898e70ebc87049af8c5e26ba62ec3e71c19314623c90269843029c78347ff87f21ffa608c16b1f052fce05b8fd886f70dec2af458b8c06162a5e8c2611b312e9e1588488972317245f94aaf8bb22aba29dc6010a752e3e12f8d20869b11d45e842d994ea0d341ee41a9816606a2168c2d105b218a220cc5b3083109f6653827d1dd91df63be8ec296230c941eb4b0f836a2c0e2b58cb495f3137c2ac4aed83ca3df426b84fa80fb01f405f4ae9871e2ba41c64adf8aaa439a555ce090bea37da349c1690d2529e6269904894ef0a541454a298b92430219cc5c90671190606f8640935f12047f348f18ad62f2a46ac5cf1a2109f613e8efe916328ac2b78a2c873f11ec2b3839f06460f7a039c0731e3a085a425c4db041520c60368f96900b12fc55547a580960cca3cbc0b903391e3e5cc84fc8ef3071c628848e8ee718d4147474b9bba361c0848c148ac713c42ad436d87260db42b147478b92400239dc1c709c91cc62c4863f0d4913962e587390c161c74354900f09c91ca62e58a2881f334546ec8cbb1b0a38ec71f83b101f11a5e0ab81828d13037407088b08cc3095c3a341278242049c0b784768c9f317c1d88c5c8c7732a46d945df80962eec199458f91aa36422b8cf391ea9139e31790fc8933032c09140438086022a231cf3906a10e8e0e383a304d911266e78bf503ce376a1edc3db1ce239040f38c8487b7304461081ed1c2d0f2612e8aec878b0c6c27143bf89a6154c4d743a3a1b2139a1a2c58f00a10ce606f9000801b003466942eb8c2e189417542e58b023aba16ec16f02510a462d985c105190a2e31782b3202509f6653836718d109962ed82198d760a320ffc56b085d07f67f88b0e83c30844519826683bf15a427f416588720c6c2244155812e337405d880507b9047e2b581b4820315ac63940ff8b7e16c4145401181da35b2007c2b305dd003673c820f1c45002e30c8e2e801302c45c74003816a0ce2000c001174e003c6468243047a079c6488c95191e322c64982d321a9000600180091932000404d800b191a00441f583e5194a326c18190b11606328a005c0011efe002464c8ba707d207f4650400987ce0fcc64e800b1941000e0018c8d21660032001c1df190e00040528ba700a642c40f38c911946322c05e80b9193a3224084815700121b7432180ff00063a5a004c1df190e000405c8c8902ae2e9c084800881ff0004052809b174e1e3c0348c9706c2421a006c00d001e3232032c4b10745003e00780119efe0002007c11f192100360ef8c87192a057400080a501362e9c029800d03ce07ac6458ca3192202f464e80090dba3f1474b86430d12000c007878f00d2078464b83610a062e4464c4009800202f464e81df190e02945d3806d0012323c7eb81ff1ea2325c324878e801b077c6438001174e042464480b9192100162568f3480032e9c6488101194600040028c9d001a323428e8064801b3244000805f001a028c0088c8f034e08f45d38c93000a32748898c910002014c1f18407080210246508c9b194a03fc588815f190d03fe03690090d2e0592008cba703ce1262002cc9100020fec0068154800304046518a7914ee00041328c9d04a60004006907d191a326423183e7174e444c02981e71916324c17182d3191232540ac9109191e433c344874a800332640028253049e0f8c0088101174e09f464690bf191202b40008c9d01fe3294205840505ba328464d8fc100de1de48638c9481ff2e9c12281e71916324c10c82d3191e18ec148863d078900065d390bf191202b41f1809f00a60004006857107f238046508c9b02b601bc7e28fc10e5203fa16ecba705ba10148328c9c84fb040400883e31946047c64e83db174e02b4000800d077e3e8464b8381079233a4215411f974e)) (q (ReplayFast.packedGroup 6 0x1dbe18d8978859f0b3c3b78c5b06ca319a4cec3131389266615a88d4932f0c8c81d499181aa0a3248ac0450092054a21ac4810c5e10d2220c44108ed22962b48f588f1f406c3c7485f819e2e6241fd1770c46185c70a84cb107e1322395c5690e5520fe3298a78903f0b84264449389261322409c5390ee21e1c27c480b88f218a23fdc2910c691fe604c89dc8fdb441c1c547e785f6359a3eecda9021231223edc25d043108de119823d046d1f5e1fd85708743124423b8c510a960e8460447d58d760a4a3e8c1e31cd51f1e3008a248f870b0405143c5878a2642172c2e51e15082623f84ca801f18bc0c9800e836708dc0d9823c837706ec10447bd8b8e43223ddc09b0142065a3dac04720e51ece3d987b507620ebc66a47b59d6e0ed466c4017802e2ee41d783b5176d1ece66d8ecd07663ae211cc2b5047115fe2bf82328f631ae440f433988720ce200ac0151e811eae00a88a48f4300546c54795802a32a23adc0150eb5110600a84408e5700543954793802a323a0d5c0150355004e00a80128f1b00546e34787802a3fda3c2c0151b751e0e00a8e928f0300543e3477b802a35d2213c015084d1dde00a8d1a883b005420e4775802a318a3b8c01521dd1dae00a90a28ed3005482d4765802a3fb23b1c01516e5028e00a80a28e7b005478a402b802a00aa378c17d05991ae607180df107d1a760bc82cc8c9f0c6c42f45d591e210f22bcc0150a96004c02d4547802a02845f091008a83266416a89a110c6309c48a453782ee315a286c0150fb21b7c3e3891e89cb15ac5df44cd85aa1cea236c1c909c9115622a90d6847315ac043823888ab1a7439043c5882a265a184c2b105e10b5630089aa853f267423689a485370f142c6816484ff080c241808704aa0bfc1848f8684ab00546d7419d82c604dc0cb40e9804a080c733409d83c61bc204bc0bd20f9008e6c18102802f193c5d94015802e008c14a8015002e3dbc0114015802a005c704819d0ee1017e17a831c80bb3b1472d850d1db5016e31782b31f9100865fb8c4d0946312200bc01704a9007e2b38b10802f008c3178097013a1e3402d824f002e1d943b487630386064c00782b7057e1c9c3b54017813a1e3402d801f002e1eec07087ec802f007c3e180db00ba008400b81cf012e093c6098539004618bc0c9800f053e0adc15f87ab1a7e0a6a00fc021002e073c04b824f003e017c077805d0046064c266844880bf008400b81cf003e1e1407487870386342202dc02304fe18bc5ed805d00b6115402f8f590b5a16946bb829305aa0b4c2248783099b016c2e8409f8212041451b405f8046027400f80170ad2017c115809f01de39da04fc7950f2615043c3405f813e15a4011862f08aa017c02e8c130ab217742bd8537099a204c3fd87bd101617542a3445580460ac45ed801700423ea468f427f804618bc5ed805d002e00842bc873d05621154314856904fe380222ac73d013a12043b186b908a91cf604b805d002e008412781cf17d915e602e805b0b5a1694147427f9d3a027c02f805d044e15ec611917f0ab1027613f873d013a1dec3c085410ed1027613f857900461dd439e8017003e04ac074805b0f6602746848ce317860b8c0848cf4813b005c011801f025603a45ed809700ba1e3404e808b0ad63d6451b81e715350276011801f02561e3404e805d00b61e84090906d04ba0afc10e8fb30eed1e8601182b117b6017402d8f59047616b42d290328f1b027400f8ce88e7b007c0118bdb013a173c39e4775802e008c00f827f17b602740108fa903aa1cf62b48ce91eb11a8e30286a28af31e0c2bc827f02561ae601080171f52008c5ed805b003e03a40ea8d6d1a7215a425c8f588af304ac22acddb00ba008c02d801f002e0a2416b80e91ada1e0a14fc097049e017402d801700421da40e785d1089109fe09587c30256025c127805d003e005c01081cf01d2345c8b58bc683a711647b7419d8faa00543eb8023012e017c02d801f002e03bc3d882550f4234e407081930d721ed2011c29f033a407c01181d28497424c69741d39bae43fc13f40238042008c00b81d5033a0a7c2ab82968047095487f8c3900461e0c14f8bdb003e00840e9810704fe34bc5458fb905960a5a0e9c05b1b3d008e3c1809700b6092c7a38def03a6025c125802100461c6c61c827f80ba38840f38e4a83a71cf404b824b002a005c01081d30fb607147104023813a025c0cb873d0496005c010877500460abc22a8209199d008e3ba829f0e7a025c125878317b6027c02d8023002e008414b89e914da159c04683a5040a15e43ee827f175d06760108017033a017404b824b039e304a0cec05d012e094c3c1829f00b61f4414b819d0f1a35dc2e8419d97b6027404b819d0596065a3e8c05d012e094c8928c128eff176c3f747778ab2304a3a4c7190d42403c2474419856a021c2b5823a85970ad42b48a6c811f023c034429f859610643e88781053e1dda2f2c15b03050a7e78987490d8a0b2402e805b053d0b2e20c87d100be016c00f8017059603bc69c8d6d0efe12c42f287bb0ff203843dacce71a6a114c69d45e58bca016c00b801f01de35b40bb805d0f690b2e3e8805d00b6007c00b8dbd01de35b40bb82cb0fcd1ed63da82cb85123c4c15b82ca9b7b10643f647a180b635b46de441980ba) (ReplayFast.packedGroup 6 0x2b5247bcf5f11ed38e61018dc1084e1fca6e3c5d91b8d32fe35086f304d2168465f49cb84ba272c4f44e2f9e5641dc78f4db1838628ce71c8a331b61388e1b08ba49bfb07340e5802a98a3176c14b4bfb85ce2a925d2cc5100d12be602c806f07da3f12504c3b512170d6432886cb1f820bd41ca831f0a062be2471c8d702fe1ec63d8890b0386238a3b0c5511f5d1c160da82068e0728244fe44e398e22e943b043b79bfa0d6c1b48bfa86db134478b836d0e061c1438a86e509c616041db4e1b8a9e3e526b9c5cf1ae530762e58c1c96a3072412b8b5089870ed426183949bc30f941d7875887e71b1c0a743418cca1b3422983f3068205326cac03500d23f4c0568de09a4f089c1264c339d2a30cc0f68e1a985b349c61681071b2937f66fe836317f1385e60f8c088f2f1e5c0a9424b849630e263fc01918fd383688a8b609ae7159c78d4d439a022ff40838d7299af176c6a14cd599ae2ec41ae8cd49c132bec7624e0190ca222c19e887c9887301c2708c4297c32f847134ddb84c23d9a675c5b319d5376630c90bc9baf15645108a609b8f15442fc4dbd972643c26ddcff5071536e680b823a9b5f0ad42b5808709062a626d6c5690911367e734802b039a1dd26ccc5571c15135e2b484d7039613fa6c8c60708f613923cbc1630f2d26464c885c29b1f176c31585f899ef33dc7b68f7b2141083e1078e749a4b120c2b38a98949b120c526432b86460cac3bb489b8ef60f723dec8e901c6226a2cecc2f0b3a1ef2223c5c7088d32967be8de8978b2f1421547fb8bb617343fd8288905f329469242bf838a071c417426584ba0afc1324d8b8c2e18941784ceb8b7a17047d843df94ea0b641ef4447888e165c2cc8ceb09d12b164e6831b13d90c5618a8ac49b0b09447998fb49097212c7ba8e6a9b07080c7c74a5d858a0a42041c483010629726bccd510fb1292e2418083149535de7aa8b15080e152a6a8c0cb17312f065dd8b99178129ee53d801320ba0402648c383070a1b7a56cc5af15b12b6e0148ada90cf08b4731454782de151a199c5c70e6d0216042833290c70c6c226464f90d221c418988628b07219c327418d8c5e0632211c60d0c22181c24a84cb0846160c04a84211fc51e862e087a0903f18bc40f4155890605523c9c25f0f25314e0a980cb1c590e8624083a118a51a6615f869920d90c5618d8315133d2f86603835d1c512b261598ac8976f0ad45db44418ef611024f4c25d0fa901462a689e900a2153408e8d5092bb2f8426546418c0a18044ae43458b7a16dc64840518a9a0d1432080509aeb02541698a569ad7045408e849e878b0f1420989b49aa335440284d6788c226ba6aac3a90129351615f820a93a7274c82182888fd32694094438187060e022f0c0e321f21fa42f04d3f8aa638525c3c91908262492533c2d514ce2e1c1b08b949a4342e42bf4c93935e0e142a549cba172272a405c62f1015323e0f58e4a98ab2e4c23a81008d0f151486b41a78d0e069a4d9c45f07191a6610e800e84231a6410848318a8a278a2c5c0451061161e6ec8d850212303a2c2c5850b0d0a7e4d9829e87270e4c2c54bf5a28e363a2e8c5d119f22fd40838d6a934f04145f2489782fe05e444b499d933a269a629c117014518ee6478017020e18ea172c2e51e19163e2c78107175d2fbe6498bef17b129e653c8c5518a60d8c7704c5586d20d6c62a464f90c2193c43143818702132a0cbcd21032e132a5e2cbc507bd2fa65fb8d3f1be52b26303913c888f1ce45f48c2f0e3a111a4f5cac913d5270e6c88d991de20d7c77649b39366278c1898317138526ce18a83171365350e31585fa9017181c4054d3f86ba37d2504d005141134be45890f49a3f15bc5114a298c0628a268dcc4f1bf204246d64d178c0a25aa67ac487137133ce141823098b31844303860f012a3dcc62c4ce38abe338a64fd075193d338e16d8a6099b30cc42bb83da9953079c7364c939926042c0848cf2991f35546a28d4298ff009c1994c7b9bfe31940848db898e331c463d836506ce31fa63dcc7506d23c225f7cea117dd142663d8c148a0f323c28385091d95323e72a85051cc131ee72a83611cb131c677b8ef106d63182637ce4b1dae3882631c32d0ef9075e27a81d698b30f841d34c578a3215c2628c031005e000219dcc2d1902158463842cf859e0cea615cc7b18de15846154be187fa131a5dccbb917c20dac1b28c4297c3313c1b38ebe8efb1df45f0915d189127764ee8eaa97ff15448734be19dba0d646214bdb817610c25e1cf5716c12ee676a8c4906d23ae2590cc0316422ffa5dbc60708fa235243acd2110e92ed62118bb4976716742264b8d88e605bc7cc48e182f623825b9c4f50dbd2c463ec889fa02e106240ecc4f1b5a041c69e4689903a1a2442a47f38dbe1dec08047b1838e071446946b98d721ec444f46e78dce1fca0c6c4790319175624185d48eeb13543ba409d89b602724cbc0bb1719135626a899685470a8c64548a38b96353a132c29504c9055603f81548013056c00447f38fe6228a54dc01d010a012c5e04a799dce31641ae8ee490cf0c5c18a8866919b020c02746418b3218042e988cd0c8222324f4ce3700a1066603f819893bb35e475349a5819639da4d0c73d071520c61129070892715844184469887611a20c6c18d0925))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c68c8055013204ac24c43e58d7239641da88611ca50a8e35c8e5900be39742618ddd09460fa443780a5006e04b41f28e5310c2356403b40d39ca20a8c721405588ce034c09580550132035c12e812081a7034c26a43e5876a35643af40d380be39740ad86b91cb2128c0bb8055014a02641f281830e96034c08143e580be39740ad86b91cb2128c1f4867d073f1c2c246405f80be394c43786b907ca12bc60a8d950c861b1c25980551cb2026406b81230dfe0e7a259c12b00be394c35c8e59182a12bc3a688b6850305640ab8e510502361a02fce5b07ca37743298e55113e017a257c3e500aa16fc2da809916322c74011874a87cb026c3b58e44873f119c0a78e5681270f9472b40559cb6227c0498e5500aa026c02f86b71bb9017e65e8c15005e1ae472c83e710de029458d817709660e7c32886e10dda017c72984af08360eb41d884ef9e4a395a257c6b91cb212847ad8467095e0ec42398e56895f029404c853500ee31dc257405f9842191436486430d9a00bc1da8c5d0a6a414c02f439f9bba16cc60a4093916e2c7458c809b00aa024c72f86531ca61ae472c83b51c8a02e460a839f0b0239842be8e530d7239641da805510de029458c8b1d0a3e2d7c72b83e5083612843fc439f9bba1bb437586471f9a29341cf409386fa315c59d40558d72396472e80550946135202ace5d00aa395444f8cbd012613566ee84c381723912049cc1501261ae472c83e910de029425986ed08360eb41d883b51cae394c17e8cdc896705dc437809909a9024e02c86b91cb20fa443780a51cc2391405c8ddd182a024c72b82f90762106c56b86ed0dd612cc8428e668127398472280b900b2130c04944d58c8e1352261ce45017237740ad8c150d7239641f4886f014a026c2b984c31ca612cc376870d083612341d68467222112ce43780991f82191c6448c210966361a049cddd00d61ae472c886f0132002432184ee80ab22dc72e8055182a024c43780a51c8a02e46ee88991a32042c0968b391841226635c8e5907d221bc052809b149a192c3778898949b21bc04c8c210fea1d2a02ac055116f32f444fc0b51c89015635c8e591cba0fa443780a5013601ac45b8d8700aa057c36e889e916f026c45b8ddd21c6391245bc06b0d72396472e83e9116e002451ec053182922de43786b91cb2029404d889f8dd2226620d83b51ca63efc72d486f90de396a257cd19095e395a437c86f013622647df8e5291331ae472c8367182921be35c850888ab115481b48618d72396404d83ad0762364c72b46d189ea2c7a35cc0bd1c8912be09580cb095d16ce3a5810b208e3462277cc151bba1356610874b0967042c25944c1854a390a259c7f51a3111560ab84098d76361a1cfc5351a310c96437817d10410c8e55f8abd0c510ba62e78a4c854f07142a28454850718b42ab8aca84ff15dc76f425583ee3f7a101c5f51d45077e2978533081215ea0e5c5d90bed06f635c8861116e0374489419f81d20b9c07480ed0ad245dc73481e519b2153c68a8bd903ce348a080c69501d3173c15a8087037a03a43ec80cb02022c0c7948bb71a4a38b46fd80a118b2082c6de410181d21f6406581bd033e08e487881cd0201067e0cf860d01d21f6406580870b9e072c6fe8323073e247c60f82a71712422a0e5c0e90fb2032c0de8419039637043c381df064600ac1019022839710640cf860d037a173c08e8c550505067e30680e90fb2032c2e785b30b6228f40cf877503be17a419283230f1a15720cfc19f01d21f6406580871bfa0c8c1cf891f03962e2409441cb81d21f640658dfd09aa17a4043839f033e06f408a8e390c61067e2d88a3d01d21f6406581bd047243c4080c1cb17261fca074c08709060ad42b485cf020203a40148027003a0e7c3f984b30c120ba2074c101010e0ad42b485cf01d2107c2598f9f1bd503a6043856921b6040444c819f080210145da86df0b9e0ad40de80e904aa13d4277906921e21b447dd8a4d059609fc26082970f1a0b7c1988e9084ab06f444f40e9810e15a486d81011132067c1ce8dfd1e9603a411c419f8322062c15a8569033e046c08e8dfd15a104060de91150202120c04382b50b9e09543188b0f1e522edc83f8dc1004e0ba60778a8484ab06f488a810105d2135412a4101820202ec74a425584aa06f488a811b07550ba60de855716c22dcc44f4255837a37f444f41bd837a095427a891f0dbe0fe41748189831e062405142e984aa39343ec42e18c122e247bb42558906021c20c82550fb20ad40658087090615a46bc8bc109ae04746d642558ad2173c1708dfb0cbd06f604385691cd213546cf81bd003209545d341bd89aa367c0de80cb0fb106f624185cf0ad206240de90f105c20ba4171878314f616bc2db8a6114e639ec2fc84010a5a39c20dec4d5039a39a42b481bc9d2b040448f8325086506f612a81bc8b3316642cd90d08f0b0adc3c24b238b922c8a749c56b083a292c3f94c0d883a0402135c26b181a1a9c2748bb38df22eca73cc1c30d45084e0e182129ceb02b45774867922a219c6fd81d490cf219c0e84a1990da1054442491788e6245a417c5c71431163e2c7882e96ef01b45bb4e718a9a22c2733c5750731392e23384949c83004c20584c88f7b1ef446c4e3b922a073a47bc8f71ebe071c46c4ad59742) (ReplayFast.packedGroup 6 0x48c72c83fd085a0eb4725839682474214091413f829204fc0a482359ca600dc72b805f094212b472c8161828230520a4c357006e395c0328e5505f20fb401d8d1900be01541bf83831cb2305472f80b1006201a432186cd0686141c0b78014827f015409f83fd0dfd04fe72980371cae017c72c8c151fa6190c36381239c96053a045c21b0409019601b8e5700be01543298e5305ee019472c80b1075e022c1ab837d182a397c049c5451a81022e02a848d00cb101c2568a94806f00ec68c8e5b00ca37740458cbd025a001c887808b197a01946ee803b1a3204b400380371ca600fc72d805f046a0eb460a90ed027d022e0328ddd024639740ad808b0782396409180930256022c1e08e5900ca37740918e5d09460fa405883ad05b2106c3758c148247048c7b08e54812701946ee80b100be397404984a30305048e091814902de11cc24f414981160f0472c80371ca60d641f380651bba02c41d68e5d0946106c3768fc102923172091c08b0782396401b8e5306b20f9c0328ddd01620eb402f8403073a3974049815b0946060c20d812b0dd20d045ba8d86811701946ee80371ca6017c02a81611cb202c419780a107c6100c72e809302b6128c0c1812b0116305400c8fd30246190c233839e865f1c2c0328ddd02c23964058805f00aa39740ad84a30126060c095832e812700dc729805f01250b6601b8e5306ae0d6453a8e5482c301946ee82351cb502ae23383aa80cb1e0472d80e71b0e019472e803b1a32030c01b8e5300be015472c80ab1caa10043d540ab86b20f9c03cc14d08a619bc36b8b70806f396c01d8d1900be00dc65e848b1caa01e472c8007015604b46ee8c150a122e9432180e71b0e0d040328e5c81cf034481f40799cb60fe41bf83ca806f00dc72d902d07060dfc72c8e5f080a126201bc3c71b2500be25a8430800f391425d80e7041a001c1ab850905f641d47aa400781ce083460a84bb00f2013401d8d19005e030c6c3800701823964055803700be015409f8c21075a0ec43238e5705fa1dec48b81af1cba390c1f482d91bba0f945cb8e611ca205845bb407997da01e4073cc150076346401780c31b0e05ac06084bb00e2017c38b83570a120bec1a88f55207e177483a90691b12321c15a8ca0805f00bc72d4079841a01541278bec805f12ec72c80ab0076346401b805f182a00bc72b83b1211e04fc32883570a120dac33182fb0ca6397c0738e5d01d62b741a88f5508b638445f68551038e41d483487031b220cb2017cc1509763964055803b00e2017c2458e550a12388c3218665005e37740328e5d029a1022017ce5909760b640178e5d094201e225dce591ca6017c3a68c14891b03ac22e448b86ea29d215cc4bf057237721e5c3bd046a20146ee42d98076346409684a3005d08d660a83f90076346402a80ad046a192434182d9025604b465e832f811600741d242d987f2015421882b980be1284256818302b6397211ac0ad0076346401883f900be01540348357085d063629a8cbc8293114c20440eb81d60bec72c848d1eaa02840c681491cbd06360758e5905f6123453a8e57031a3dec7aa840700aa2c6458e8e45046a0ae419680510aa2273215cc47f05720f7a11ac2fb008e4224197847f103e094a0c6c3ad07620cbc0238cbc829301542c082351cc103ae72c8e53029203ac1f4816f1cb903ae02f8e59182a3f4c32586ef0942050472b8759075a391407584ba8293394c2508e5900be015460a81411cae100405141419fa62c9c6f040eb831a408201dc0ed00761ada049c6810c8e3f4c60a4043875a0f1c049841a8077010c240812b094201c401d8e53182a04dc6ee81411cb200bc1ab80eb0a12185c17d82d91bc900be053805f184200bc3248e5d0d0617920a0c1410076394c0218b19163a396c1bf848b07960cb427884f7184503ae24084cb21ee194c284403b8076029c60a403b8086396c35d8d8700760c3409584a100be015460a874d1cb212fc6ee86970d0219fc3238fcd1842413403b90ed1cbe0eb4064c3fb2015010e02f85b306ae1ae42778e530192010c09580eb075a0f0465e803b182a04fe61080a7170503ae35c851f0191010e06486b900aa03ac1e0804281d730542d986b901920fe41ab8cbd00be015421883ad205208347228ba10145032635c85b3027e032472d8385029203ac0248c22829313bc7298c15006a395c2d9835700be04ac0a48cbd1842029c1d98b828293396c72b86b90b660de472a83ed070a397c60a84ef1ca6017c0a48ddd015a14fc7d0413f8d7216cc09f83851cb504fe6c38e571cb61ae42d9835700be0de460a8e550e1a130c65e897f184604fc7e5470d8d7216cc1bc8e5508a639741fe870b80aa1bfe0b780a289df1ae42d9837f1cb500be058805f005e30843228fcd00ee423c1d684ee8dd702c402f86ed0c8e30847a98cbd1c223f2c72245b5982a017c32385b48d73396460a80ed00be3544729812b0e9a1ade09f8cbc8b6b308465e897f2022308a2d9c45d1cb5147e02a83f9086113561fe843089873fcc61044b386e63952257c5731cc1017e35d8e4500be37745bc828889331604730448d86ea396a1f2c40514a10a8e338811080bf05dc35d874a80ab22dc02f8e5d0986377435c8e5909460fa443780a507ca106c3758fcd00aa01dc0178c1480ab)) (q (ReplayFast.packedGroup 6 0x71c39d859b0f2100e61bb8f7a806f20e40e1884480631514464402f9afa301c0848dd080133ac461f81ed1c4900161278d8a8007396c0018357182a001401b8e5700be0de41be83751cb2397c72980af075e0bdc04940038012396401780031bba015482c8e5a801300dc72b80091ca6305402f83671fa60504321864509421b1c091814f194e3972017c0091ca6305400280371cae017c1fd84071cb239741b38fd30282268c321848707e500262d9800901d60012004c373000b000c6ee80e70009001e152820a800b361c72a80371cae00ec68c805f182a00c4003800500121ab2002c0070076346460a8031000a361c06180371cae395417c83ed00b2000c6ee806f00be0d5c28483631cb6397c19f8e61005e39740af814d045e199c33781a1210a1b5c1cc834721d615d484180a71c8a022c65e402f80062a0c6ee4007807230540028d871caa000c6ee84531cba396c003835715061422003c0031bba12c40b4803b1a3200c401b8e571caa0be41f6805f000e396405780690c861b343638f0f18ee00bc1cc40079caa000c6ee80371cae017c796800708ce0f3463b8cbd0dc2191c61040398076346460a8d87018600dc72b8e5507da000c6ee805f1ca643b403c8e5d02d2396c25880391aae396201cc0031bba05a401b8e5707da017c7e980af0c863e843638c73029e00be2b78467094a3982003c0031bba12c402a84d4800b00ec68c8d87018600dc72b8e5507da000c6ee805f00aa0eb40028e59000e394c87680791cba0ff401740098da61b5c7a8864b011e03ea003c0051cb20eb40018ddd1cb60dfc79b4005875a00dc72b80031bba0ec41d78cbd1ca6011c0d44003947a00140018e59094602c401b8e5707de056c037805f007e00247e28aef0cfa04ac0c380c50006001c65e80431ca601546888047011200dc0028485162e2c6c17d8e5b1f7e02847228f2b1e8a00e41148784807f010c729803f00a6361c04880c50fce39840328e44818b000c284864700063964058803b1a32017c6df8c148123000c0038cbd0086394c02380051cb2128c058815b090a00dc02f80550d02060c09580891a22391410d822501a22dd422081bf08ed014e00180051cb2128c058815b00be015472280651cc2014c7d6868120ad014e01d8d190186010c729803f000a017c02940658006001c65e80431ca6011c02a8b19163a091c1208e511c8642ac10d83d507a60b441284053829a1f9c72a403f8086394c01f8e5a808700dc72b800500063964251805f02c100fe1ab8003000e32f40028e59094602c40ad805f00aa0e0c2da86810dda010c0c14003800a056c01b8e570076346402f80031ca600fc0298e5b00ca0d5c1bc8c151caa02b4034864715f1019602980031ca6001401b8e57007634640328cbd01520ecc29a864d147a03da032c00300ca3954876809080cb019472d409180a600ec68c80031ca600fc002815b006e395c02f823515f2191c0348c1480cb00dc02a8b19163a2c54182801d004e0fec032909d079e12ac30d8145024e2f2c044406587a207fc8174053982a024401d8d190006394c01f80371cae00141f7805f00ca0d5c034864300a639547d083411cb6361c1c2816b1cbe3914009850680cb000c7298b19163a01941b490ed1cbe0fec1a985150a3239842b882470482034a032c0031cb6024401d8d191ca600fc02f80690c921a0c22e82b9025606f2029c3791cb5000e002815b0076346402f80650006361c0298d651f5a1a040628091018d031600280031b0e014c01d8d19018600dc72b83ef02b601bc02f82352105014e22984b2800703141ab8065006e395c00283ef02b601bc02f8b19182a014c056816b025a397c72d83730006395423382f916ea304409f8e7515f212842438fc1068e140c2ae85ef161e10aa09fc05501460ffc730824704821304728400386e639540bb8003006e395c0628c15015a014c1ab8065000a0fbc0ad806f00be39d481b84a1210a31dc1d6842a800703440b5803b00aa028c1ff8e61048e09047228e511c862e4c15290a90566000c650412d86c612ca063c181058e2e4c72240c580ca03140b58c15006e395c00283ef02b600ec68c805f00aa014c01880ad00d2190c32486cd0d8e03dc341818301460ffc1fd8e611caa0be43568f0f090e15d41cd40c5800a00ec68c805f1b0e305401880ad00d2190c1a084b280cb00ec68c812b025a2fcc65e40438256010c7de40059cb6397403280c50a12397409f80550009031672e813f0076346402f80550292305401880ad00d219147e680c507fa12b421683ad079a0632062c05f0076346460a8031015a01a43218665018a361c06181571fad031672e8149000e32f4023813f1346019472a80371cae0fb417c805f0076346460a8031015a01a432186cd0686175c02c806f00aa2c6458b8b1b163a05cc16c828102b239440688763050e3984180850b0056068431980c5018e168c21f42d9806e395c1f682f90d9a0d0c02c806f00aa1b74051840b095d001e01d8d19025a001a11ac0ad1829052602a814907fa04fc11a8432829300dc72b80651caa0fb417c813f1ca608d40a482d9068601640378e590162115428185731692398216cc13f006e395c0328e5505f20fb43678fc10dda052425084ad1cb202c41d7841a8293421401b8e5700aa) (ReplayFast.packedGroup 6 0xfac1ff84d308610fae2a9843f046a0fac1c5443f829610ce1a5857a81ab03545088d39111d0fae27b85530f26154c5b68dd306df03643b8414b89a6154c5bd835709be177476f852f061e0d2c1a48433189e3b541f58ed906ea3bcc75f814b074a00d41b78f891d9d10ce1bc8ed8886317742bd852c885b3d1c6f7426b8636071c135859f0b4213a42c6886288331cec0e38dcc8813261c3b7897a880b15a40808d5487fb371c30b8eb487f317d43be420384063a9215cc0670a920dc415c86d887ab24e44f7896713b244e44474343838e0d0a1dec9f113b624ec0a7887e8283050461c434d81c232fa185cc8f1d550a7674885811d1108e60bf89de842b181439d41e18c5e151c3f44165810e39da09acaa110a504ce2e4860a80df1be40b2406d8c4a0f546a8815280d72044035854d00da2d5c392406d8c0201ac2e2806f00da15942c88fdc825f30447ba820b191600947168292823f09c44e7406b80d6047c202806b077a19dc37a87af0f9a2ac43e7406b826604d43cd8135077a04cc035876702f2037414e812e826b0ef4035806d042a1a6c36082cd02f2078409a884883c3070c42441358b9601ac03681e10b3612a208fc11f080a01ac3c5834d0f5d04ce099811f00de01ac40087990fe23f3c384867b026904ce3df84050fa60ef411c8807026619dc3f886f501c63dc43fe423984721f241568815023e1a5418543bd823e1e6211cc11f0c0a0ef43c485cb04710ef603587f1085a1ac433c8135826a1efa1dcc5c70c150d3609a87cc861711e425e8ba8853b19e436182cc823f047c40a423995fe195208fc4050472047a108c0e113bd047e108811f0369084614e811f042201b418587a88423047c0b0879d00d601b442987ad02fe070c10882cc853b047c3cf87c100da0a72185cdb50f7d0a766da87ae823f01bc08f806b08120a74185834d19c1047e08f806b081201b41858cc7053a0d3208fc11f053a10c21a6c7fd100e121c400430b853a125208fc11507721734587840900d601b408f82a5198617cc662411f9b060464204829d07720ad42e68b0f023e0c2c36f87f30106012c140430b82323a4c2198483077a0fe428683fd08320124185834d1a1910ce074891f061a045460688110fbe20347ed84d10a86412a1dcc3b9053b047414e80e900de01b440687f710210a7614e8806885b19543df43b98772201a204c409100e0474043829d853a1f92204c807010e0ee63f2806f00d620043fe83b91fc22a7214ec81100de01ac1dc86e30e221aac0368565053a1f2211cc40904720ad421644319712424211cc06f00d601b4304843114fa08e454344319bf618247fd820b03b201bc0368acd16661d5c64d8b36881318ac037806b00da10247fe8a7d16663fec3468c9b21ed10263df842d055e10241578430881310243cd87ad0c0a172425444098866038420487c8886701ac03687670eda1954357869b042910c603687a31b6a1f1211ccfbb047110b625e8a6c883711747b74409a02a1952202c81504ca1f243df806d0fc1100e6948d97020e30c2200c8492006214a1fec0bd085615ac5e243f797ea350a0d9c1b304650fce820823a87e31e0c6c543ef9be637e42708dd0826304c445e43e9927e2124373817b11390f960f38e32879b182c6d386a904ae09b40e188de838b24a40e28834879740c417843c795462a9c31443c194123d3a11ec1ad0479024629f8545110d023e0478091175607ac65b409183da02421dbc6a310a50ec6076901b1c3a11940808f28875f21240e3886884d7071c18d826a873b071c1ce42df85be3dec63843ab88ca406a1d1c8cb01c6279a1cfcbeb18fa114c634413190d6248c0988956873b070c476439b8c0a29c21ccc399102e20cc0be88368733225c4708892872f2fd41b58365134e2f321bbcd6f17f2041c67e4325864a21521a3cd130ded0d1618b880886870c6c7a443418aaa382a12ac25502721eea19fc5d913750cbe2a7886485ef20f423f85cd0c5623c44328543065e3ca42a1812d05ee19843e583670e610bde2a182f6865f018c09642f9852a295a17bc84d10360c5c07182e1838e09b41d18bb30d4d0b662e590ca85a3071c424408b8a9a0b5404542b98e32071c60042878902266207bc3b701ed0a0630b8db9001509560b1876884a3041c22b42398c0e0b8210dc5b1043508d626d87d0845f134c3b042298b4e1a5430786130c2218346fd8e3b044a2a640b68607151e07540448e46844716ac3d0421b8b520d120ebc04d03ad07fe2a88e148397172c39b81c3150106fe1908cae837b186c30c8d848353072451941a19abe0d9c6a5418d9b4630f40838d30830741a45c04181838632746bf41619202277c428814f12c5057e3bc85970e75053e421859b184d053621c8b2e829334dc2fa8d5a828b15bc8654141986217d461e413f8a92019c096c1c703ea1d2434741239076236407088e881f7200c22640f79c0a37fc1ae8c0281d715440e540e788fe23c2069c0e31645034606883ef07ee3bf2068cefb07e23c12063c0e3104503162408999039d024e40784fa812307a45d6408f997633040f38bbc8117178c4d140898446040446a4079966223e40e18942806f0afc01b406586ca2f3202fc4751e2101662e788a480ab15342f3405384aa08e2021c47f175100fe39786388077))) (q (q (ReplayFast.packedGroup 6 0xcc0b88a750c3e18740b9808b07bd05ce02a80330b9e0cb404f41718066401c01985cd02e211845cd4171806601bc2e6836308c22e1204fc03300de17342308b7d06d22e6a045ccab07ad015680380338c3e188430a861d00660154076901705c60b9c1e340558066405c2e682e304a100ce0198055013e14e42d285ad0b9a022c14b82d302e629240b881ef03b61f520b8caeb02e2128a0b9c055006617342e7805111ee05cc0c380550b9a0b5429c81c7125624cc491829b09a2251a16ac5cf0b9a289a0c3cc9115fa299435d810915c505ce2e680ad80a2223a045c5cf0b9a28c4045888f10922c240e38d2b10f5027e30f86212032398a045c2d7013d00ce01980ed05ce28da019c0ed00aa14e41ab85cf0b9a02b40ed808b109200cc49481c703dd00ce42485cd111e076c30f85cf0c42185430e8a91078e425413d82c703de2a340e380331dc61784438408b81da187c31086150c3a022c54883c7021209ec546408b820e042c0458af2815b03b402a83570c3e188430a85cd0c3a05cc16a84a107020b9c54883c7155a02b401a8069052e192416382d30d06061c0ac8aa885ab1734076845f05ce2ada0b9c0ed0b9a0b540b9845f15fa042c55b42d58b4a16b42e68d6d20660a5a0b9c0550c3e1854076832309960df426485cf0b9a05cc821809f004a00647d482970696102c3c1805110560b521a5c5cf0b5216942e687ea8647015430f85cf0b52169430a85cd070a131c677817300260dea16bc16b08ad027e579861f0c42185430e8a5308ae042c3fa83c680ab173402a903507aa027a128c19316cd015604f83d505ae027c24685cd06ae16942d68621052e0b4c2a6805516021cfc3a286a10d220c8c573829304a211e483e84010696272a191c5cf04f6040c5928465161a079c53742d7813e0d5c30f86210c2a187481082d707aa15341ff80ed05ce0c8a128c5a50b5a2b9c149825103b607ca1ffc0550e8a1a4439f86a10a9a2c0481082d30b4a16b408a816b15ce0a4c23c81db080209440f943d58a9a2daa16bc0a10b4a16b416b409f8b4a16b41ff80a12042027c16bc2e305ae438c146417195d605ac242409f87fe116c81085cd111e188430a809f05da05c422b409f8b9e1734418888f20ce288481085ad05a605ac7d9809f01da122c08a84950b9a223c0708847022e0f5204fc5cf0b9a20c4447906701c22a4404f8a8c88b717344478b0108f205ac57343ff8b9a12342e780a304a6126422d834b8c3e18542e6834b19060ffc72089b289331734447861f0b9e16942d686210c2a187417182d716d6419c41880e1078e40f4146448d8b9a173c04c809b01721264124848d00a2223c47b8aeb1492128e242810b0fea2a5a24cc0b90132173414b8b6b0932126e2a6888e8933173414b8af31c9e042c22b87f5212912562e785cd12d2071c48240318b9e173401844478636111a22dca2108b512362e7878303a1122e2e7848b147e29145248f8b013d122e2e7848515862bac0838f8b152112162e7810b02122a341d58ac688af115c56941ef911e07bc02a4479821229ba22dc5cd0aee22c45d1445794a6042457944558ade28921fecd1f143d0b5647b8a96811709ec5614073890201ca037c2d51352268c48c83fd0116219448c806f1d6a28d40e0830d133e038421c80fa888305fc20cc34d22a90cc61668a0f0d790bae34e834d0d790b5648c85030a7e172c16a8331219501ce30482ea80df246403789710c46189430784cd0a82185c46a88e50ace26544d585cb05aa070c20c807304ba22e4220811d0b421bf41de44418c4a41bc13382b70d4a26f4154443f8a8a275a219c71d066d01be21985690a82022c2b58e0b0a7209944d18865087e13442208b0b13ae1c7c4a7806f12991106488829b122510fe4a389512272266a219c08b04ca10664d5891912a636c4472408b811626b21fec4cd0a81084e83681f704250fe6071815e820304043178bb7050e003c2c5840487eb1af43a089e087d7071c0a643c387f20b3a1d9c2b318a50c861ff865c834f069c1e1430f8aae1fba185c5d30ea10bae1578ba88587123c86c84188583369c2d08746850b0c2c61c410188fe040402c42239a923162035c06b07e9077e035866a832b01ac81b418f80d61b720a5c06b201104c6035863681ab077c269855301aa3bcc111909909f2185c6e3814b0a9a2dec16181e3061e0d2c5ee85291f4e0c8417582850582028c7f58195031e04c20cacd6d111d04c60bb819517b61ecc09842eb8c4a185c17582ed174202e483e430f8aa636ec18743219a4e3a0c7398e871d2233241d9856113910b0e2a984d30bba0b0a111c4d30aa6035427c86251de6177424d8223050a0b0e89584330a5d088e269855301aa13e40ef85dd1de630a40a586251a4e126c12e860f1ba60b0c30b8dc70a9a173c14781e306420124111875b134206d2190c403111d03560ef814b0aa60c8419484f70eee295c6e980d5046a036440940d58696052c2a985dd0b9e134c2a683751512295c19083290eee374c06a877106df15ec04e41df829615342a984d30b9e17741fe8d3f19320efc190860f0f1a0dbc1ba80d50ee2078c0ef436f9a7e326430783210b9e134c1df878d0aa608d41b7414b8aa6134c2e78b6d087e08d40a58d3f077e0c843b880d90f19052e2a9843f0296) (ReplayFast.packedGroup 6 0x59402b85af0b6e375c04780f70a96324c1bc8ff50a5903de30386bf1ae9023e0c98423135d015e00982490902064c1a5822b00ae39dc4d2822703a6059435d80510262223c0f98b9905ba15146498c7b040e161a02bc11707421cf4238854a8027004c02b829509020acc00981930c5e023c1e58ce3045a157c609408f802608ac671843480af120402d8a5704560d2a009c1650c5e064c15985471cee269403784a102560b1c19680ef1776006c11d8f6f003a12b46bb810317ce023c1e58a771a8a0a543c18013184a33545f480571d820f8c12080a902b606140ef408f82ca12041598e77177608ec7b78d770c5e064c2a389a502062f9c037832d003a302425684cd078e0834047805b17c233541f8857917d2015c7608003043a02a41f1815b03ce09140d18c250926311a047c16509020acc73b8bbb04763dbc6bb862f0326151c4d2810317ce01bc196801d01de00b4266820d025617d407b8c13011e1e0c00982d301520f8c1ed8a7900ea091c0ac8170847705940c9862f00a20cb42a389a5111e0b6c2af829f020631ea103c05103e6071c79e41f393f6223c4a0814f13c506061038b2c826318bc240869906f5043e08e83bc81070fcc11d808308ca1fca07dc2ad0afd031607d80c5144d03ee30089ed0b9203a4467894901c61d5437c8f71140503164a486010866071c16b40958a26146c18a406583063dbc2af405588b201bc02a831306220c644dc886d0a9e019c07087e310860d3489c825b04b219c434786bd12b209940988111021e25e435a815705920af412181f280ab1164037805510da21f449786f70c7e386a02ac06501c2168412b844d01f61bdc36d80e108b201bc2a7806703860dc42278055082605e44ac826512f10196032845900de18ac49689b50a9e019c209818106e20ae447586d913ca1a842b4826704d20704173822f056a29b45db89eb075243d404a406588b22064032405588b201bc2a7806700aa0dc420989c511ce22fc4ac856900e501960378925126a2e1c2a78067068e24ba00ec62b003a43dc03285f501da0b9c57240658c56007487b80ed00c900761ab83c3072e2ee41678b3517760e24424801d00520c1c2038a75167617b42748499012a21dc0628adb1112071c2a483171c69031631580c5107d126613781750932127a274c357059e2cd45dd806585ce01921e1c3572086009c27443978bea0d5c1cb83c316762cd42a8875d1ada2b9456d88491252071c7138c0706ce38aa1cbc5eb0bea0d5c1e18b3b166a101c2a8851d1ad6274c5dd8adb056e05d46b6884910a62fb416287270f0600da1c4cbef07ee0e5c1b5836517f109f613e838900dd13be15a8e6283430cb40268c7f08fe15ac44d4065834241840328bd2834306845ec44e9966a0f0a273c84908b20bdc49444cb90ea132a26dc2f71071014e55081c100a5135623589fe87631804160403180620ec20d9c031036513360188866898700c43eb44c1806236ba25ec031132112ee0188cea896b00c470b44b380623e6a257c0311bb512ae0188634895300c456444638062118a252c03119e5128e0188f4c886b00c421a41bb806206ea011c0310045126e01885d4893300c43ca449580622c3a246c03111e1122e0188772890b00c45814273806209ca23dc0310ae111e601884e688bf00c4295445b8062149a22bc0310f1911460188f42881700c479343ff80623ca21fdc03116990f7e0188bd087ab00c479043c780622a621e0c03114210e560188b8e870300c465a437b80622f2a1a5c0311eb106de01881b6868b00c479c422d806208b2180c03106010c8e0188628862b00c42e142d78d0e28b216ac27108a100d601a804117e10a6e1ef83fb1b350a5e23d83bc84a30c5403741d5806210d40c9806c82cb00c4240862f056215ac04581651e52021c4058a9b1bf60754244421f8efa01ba0f7c54500d643ca0cac53d00dd061e2fa8a60825b1514096413f827e01ba0b9c1c30b9638ba0b8cfcd0329039e209806e815f0c5c037409f8aae1dfa045c03101cd01ae0e3874880af3af4626835d1d8d01560e383448067277c412893e806301ac01985cf0062015404585cd169e2ca4589817116b2157c02b809f1689015e2818033015e2d1c1ca80570da902be01980ae80d700c404580330b9e173403581d1035e087c1068fa9005a01345a78a4f162629fc5a281711e9e0ed41b38b59121601bc5a380af86fa2d4a035c0310066293c58281e71625015601985cf0b9a0152018c0330b9e173401880558ab228845ac40318062140c045803316b22d3c527851d0a2e02bc5a38b5b06c2015453f8b3d04ea09ec5a08acf048e0574035863d02e62d1202ac03316b22d3c02a8b050b9e18842e6861d00e208ec02888f6813f0e0c5a940558066173c2e6809f109e08f40e88b45005a29fc10683c0806300cc527808b169e0dac03785390b022d6c294838d006201520b9cfe5169500c62e685cf20ce00cc5178173052e117c2a68275001e20c464a803082e7173424d409f809a213a045c08b013e173c2e682db1fea0de404f85390b9e16a42d285cd0a5a288204fc17301160e1404f41738066173c2e6855f16b105c601981eb149d027e0198b58811700cc5a94055967a00ce02a808b0066173c2e682db14dd022e0b880330116401c1b9809e8117)) (q (ReplayFast.packedGroup 6 0x3940f0823b030a195c06d86a30382090c15a822d040204cc36285c90e9e1c0482f86e5059a05dc0a9807101021f840ef8de3023610fc0f985690f0e3ebc27f8539061a00fc2b083ba80a728e4054811500a6061208ac0a901cb068c0ef8db1030902a608a823a80ef056439c869b183a3c7c10b80e5047e02a403b82bd0d661932029c60500a504560ea8114866703641d9431980ce2f52177c191214d0b3e2b485bd070e1cac8124199980e35f40838d0a8313026c1598189033102161968a7506e60bec04242b996c63ad4196429b853610aa119c23306c60d7c624423386b2313a046c08d1a6501ee1328185018a172c14f87370dea08a4119807b1ee107860f0829f03e60ccc38a81df09a2123c0c241e1830a031410e829f03c2341c06981c1061a225489782b90a720b620f0c1df018a172c0f0897b0e821af434e80ac85930b1c0e5426f82c63c8a131cbd31abe0d8c6a641af804a098c0d78bd71e4505a60b48dc4844f1b146f842238446038c11342698eee0c52116c37b0c0628e43a78701045a09a4114846903bd09a6241824084b701f4658422d890208b41bd4115822a08a42e4810f0c06031416482af0c12096c17487230c622e2c1c8842719fe428212dc0c50c1206d421a81df021e08a421d85c904f20abc37e825b04de09a2152c2a5098d0b26062843d03e50a964ae83bc83ab185c06281d484f303140d141f9855207e4087426f84ba180c0b941fd836a031608780c503fa07cc0ef824104520b241ab40c5818a077a0fec1df0c02043c0748241030a172c3aa8707054a3c5a0fcc1f70725061e0338c74824720a44418c1710b1041618c864e811b2f241ae8d3480f70614071821c800b0014173401f9cf2214a00cc2c712523dbc52b8313030d001606d862f090239dc0c982b3001e007c26480b7068e00147bb8019084e0232002c0db0c5e064c24082b31cee001414a862f0902064c00f84c901b639dc007843507a2237405b808d1582359c64986bb015a2fbc03d81f3077e14fc167407b80f6048c0828bf909c22fc2091cbdf09c22f9203dc0db0216041c1bb84e11ad1007e06d8193056639dc317801f016a0bc414a800f01b6064c159862f1cee007c05a8c8505e207e421a807f00f6026c0b7872304f209bc150831502460ef408d41238f0e15b200fc0db09020f3473b83d708c202b45c6800f095a05bc0fe83970e46048c0948019011a007c0f981df030a06a4070822683fb1f0c17741f99ffa326c0fe81f90cb615840ef43d78566064c73b84810c5e0a5452b800485df003c0c9862f0566093c17743cd83263dbc05686bb19dd00161788323016a08ac00243cb94be0d7c531420f975e0d8c107436d8a721dfc510435986c23b52116c22d090e08ca1abc43b06d90c7e1ab831e863b0d5c18e406986ae01a2037c35900dd0d7e1af806e86bb0d74037436186c201ba1b3c36700dd0dae1b5806e86c70d8c037406780ce01ba1b2c36500dd0d6e1ad806e86d30da403743c7882e01ba19ec33d00dd0f0e2a7806e877b119c24f43b388ce11121d3c467074d049623381248253119c0944117822e0ef21d4c47507790e8623783bc872f12441de438988e60ef21c3c44307790dee23e83bc830318240c0437188ae12aa1a5c0ed17f50d1e0b68ad484c3098425e431989be160a18bc4d30bba056a107ce1f041e3332189c54300dd0c4648689851296275c4c443079bea17d470142e3870e270c03742df927e058446b86a285bb0b7c03742db98c601ba028c17d1145004e028801283e701440f940c580a2031216bc0510799048e028812285a701443de42cf80a228aa164c051158908060288200858f014441542b980a222c2152c0510e250a7e028893684d30144491425b80a225da12cc05111d1090e028898e848301444e6423b80a225ba119c051140508b60288a1c845301444f6422780a2257a111c0511159087602888ce840f014447741e180a2230a0efc0511459014e39b874f1ed21aac02941d981c2195a0eac051087a358c0f941c983921a8a0d1c05111fd0616028894882e30a94342411b82360ef20b2c45507f9056e304825d062904c61da8000825f026c3048222823b138c0374101944a23e44b58db1128502162b583dd010a0f5a07bc483023204745e040d189520ef2060c5b90975023e23b83bc803b3dbc03786230c1e064c0ea828b02da109c00e407d862601ba02cc52507da034202bc66900ae0acc02c800f010e259407b8a6b0c0e291c7fc81d91476290c0828c6a80b3183c3048dfb0911015e52b866905c608a2007c4810c5e003c2b4805901d22edc23c807d03c2015c240800f00b215a4074807d08f218bc5db81e102020acc56c8a5705a604bc119407d8c5e003c5db848100b215a40e9807d19320144697840480fb003c2408059032613bc02bc2250cd1004e4af86571255003e028808f0026015c0c981d3001e016c13b888f085a12b40ad819300ae023c007848100b609dc00981d3111e10b4256807d030a17440f9816502560b1c29c813104ea1f0c224849119be0ecc0b88f3b040e03046028af11af506160c9862f09020acc266417193da33b4516415b8026023c02b800f02ca056c2488407071606940988e2c82b7064c02b807d0f86003a047c01300ae003c2a5842908421f0a02bc01303a6) (ReplayFast.packedGroup 6 0x9c06f837d1c15009e0098001000a10e422586fb0d5209942004019807203f469983671a6d001643b80131c16004c00780ed01be155c021815f13c900064ea800f0086000407080c6800321f40098019000a27fc00780ed0002155c29f8d3c8003004c021800503a6003c1a580ed0b963dbc013820d1c1614e41c2837d070634dc5e48d351a66018462e8cd305ea1b3c00086c900ae342c0e38b6f0a020c7a02bc00f01da3f2c6944027801e03b402181d1073a342a002c013001e0d2c0218f6f08ba00141604021815e0b8200cc01900b6003c45586050041007600782e68033004c00c8adf00b600745ff800f004e015c2328b1f151634cc1b38bc880af003c0768d0a804f004c8738bff001e38ac3a181488033004c56f805b003a2ffc00780430386071c68b802700ae03441e380f301ce049400c8955136e44e44344125808620e4476913911a103ce0d1804281a3004c873800f01da052202bc0430b96430c4ad40278026010c0e38bff001e24a2010c01317fe003c021873b1251007600e80131ede12fc0078bc2803b004c0078f6f003a001425684b701da34ec0108d351f220044673845310f9008653a8b15004e0c14093401d802610ac00e8ccb001e176c70582f9004213b4195831501b20482010c00f18fe048200ec0130856007464f82b10ad6015c17c80f2803b004c0108bff0c5a0c240e880d100f20072068cd8b1bb20a6a010c0130bb6004c02b8021199610ac007862d0bf2156c2b38bc5017a034427f8f9104350346009800f0c5a0c2470e812080af332c215800f024a0a5a010cccb0856003c1e787ff016e3cd47a2401d9c52389c1ae8c06801f004c132801301a2003c0bb82b30086172c316801d10a61814538886d00ae223441e81fb035206041748888803b010c00e896101c20ec44b6401d802603440078177056618b401081471b320be417480670039008600986051c1614e402185cb004207640214147808607644f240d1801e064c02189df02c2095c442884313ed00862368a7111d6015c4da401d803a003c0c98177008631240ef83c4803b004c7b7801d070a382a00ec013001e064c20d400f802600847b7801d001e117202dc265002500760098021003a016c19682b30c5a0bc477c90751f0a3dbc10f845d1eaa2eec7d1406d8666043a02dc06d00260acc31682f117422ffc0098021003a3d8c1328e0b0ac604a402d406d80262ffc00982b30c5a0bc483a80211df207e2010c01304ca004c31682b305da0bc435d816d15be074c00e82b700863dbc705821b14ae0084127806d0c4608ac0a980db215a214c0b081f3082a2562036c0130bb60acc5df805b028e04a47e383de8043004c31682b305da0bc452b8adf1b3205b400e82490026176c2b6805b02520364257401d802618b415982ed05e20adc021848300ae00740e98adf050612540b686bb083a41d412784cd081a062403f80f301b61094065806d215a079409483d910a605840018389005e079c010401d8026007420d405b802618b406840438086016c49241f38a720e14119405b802607cc121805a83e724b44a381f3063610e450541f38026249c021891d00b607cc18d8d99126107ce009805b03a624fc021891d082a3dbc705801307060e1448d417580ce08a202dc013052a004c02d80ed1ede1174002884901bf019c5e4405b802621247b7845d008618b4159800f03261204120805b0516295c5d48ef921ee05d406f821f1d0207ca06fc407166a2d745dd8d6c8087004c7b780df04b2117414a801d80260acc52b801d0085096606f805711b6004c06f82831286004c0e9862d01be12544a3853b054e0d044814057802618b402b83fe848736644a1401988fe006206fc84901da24b412088a901be2a9419c893484830a54009423f815e24b200cc01301da0064272423b97920d8469a423980963692119c01315561f742fa8c7902123722116c067078631e2108c211127d08a61e18bd88033006451d42239b4210aa10ecf55004e09ba10bce3f18160da471941fd86d20d6c633406f80de0dac1b2835f18b501be0fe8c6500de31b2109cf0106ba31e2103ca6114b60d945314201879629820fec36706c23bba0fcc353043d03961198c450466039476441f382a601b43da41e1855a0abc1cc41df81c20d3415141858a7e06140ef89450a7e262c0bf82cd0d7a0d344f341df8786151406a89430a8a261c0eac17f059a1af41a689e4830b24fc29f85450786277c070818501aa068e1d88a12830b277c07083b1142d05661e08b98826730d44424115802617641a283b3094503961b58ec2818b25ec11c8324815b04dc0cd40a9802601cc1c0842a80f7039c81c40778b960f1c81c407186aa09f201fce4b1da5004e0c280a9007e01c41118012807f00fc03d829f015a172c8158076815b077c30080ad0b9600fc39c869b042502b610680a900e2172c11182d6815301c4163865680ef01c412c82d31ee2081a038c07104520384056407180e20314009c01304020b02038c03f00e207f413c829f000a070c13686a9026608a2038c1a31cf208ea029c5cb0c161aa45508076807f00fc1148053030a17240ef86010c161aa410e8e7f0475014e0ef8601007e07840d182c9030900fe0298243045209042e481df053e3cac15b803f04760abc12e81f8807f)))) (q (q (q (ReplayFast.packedGroup 6 0x956000825485ef0bdc00941ff83fe004a0c1c001030506f600081bc86af000462841678002059a1a6c00108210d1e0008e0c8577000415d43418002349a19cc00120d10cce00090208657000452e432580022c4218fcd8f00250c6e6e3801286271fec00941978002065a184c0010d110be600087ba833b00040ce42f180022602176cdc300250b2e165801285d3000445342e180021ec216bc00115ed0b4e0008f80859f3ad400942c980023392163c001132d0b167748012857b1fbc00942b380021eda158c0011a910a9e00086848547000488a429f9326004a14dca6d00250a562358012851734340094283955e004a13cca35002509ce0008b9284df2a24009426588b2004a131c5f7002509662f8801284af18ac00942538bd2004a127c5d9002509360008978849300044594243800222d2120c00112f508ce0008972845f00044844229800225d2112c001058908760008252833700040cd41fb8002215a0fcc00110b507ce000885c83d7000448741e98aa2004a0ecc5550025074e000824c837f155c00941a98bea004a0d1c5fd0025064e2fd8012831300044694181800220ca0bdc001130d0586000898c829300044c541378be6004a067c001129501260098557026e052402481ad1fd615a45318c791026033c0668dd31ef905260008013186e0934734822f03c904de0098557026e0374605413781da05ec61b40a78126029c09b814902c203b40bdc03f000240843fa901b18a2033408c82c50525058606e8e1303d638fa0a4c1371c92029c0f58ea8826f024c01f814902c209ec6ce81091bda04dc0764161802600040538063012600fc2ed827102a6058442f83011ba6117c1c687ed0be603b41ff824c82c3004c01f809300c6029c0a481530bb609ec1c7838b0a460f0400080932036094c05c823303da36040848dd48293024c0a48153884a07920a4c0a7012600fc03180131092176c13880cb07160d24291845f01da0f041d98657021e214a065c01303c6176c0258301019600aa053c013012600fc2fa8555014e0524753800100c641a422881e510be00a40384149802600fc2fa8e6c814f024c0f380130aae00fc2fa83ab1c79024e00981490002024c1268d2c8127000400980a7034611ac0c9817b1abe2ad401f81811a5a024c810849d1aba05846ad85f303120dec15a83ff02a60c8c04090728347064c6af8ab5007e068c6b08d2d012606a40df8d4d0a0a151451141bf84e60d520d4cd5f1a5a024c0c083f70121068e2be8193800241a469641898002066c6728d0082f700046af80a71a5a024c0bd81811a0225f40bf854510f5060600090171a5905ee2a289f30a7e13540094161890e151450a40a7814e004a049c00101260584269824d20d2098c57d8ef281270004009816109a617646af8ab516f609342b481bf01262f4c0f58d1d06e20ccc167416180022f4c6af824d0ad22bb40f58d1c8187000480b406b8002004c01f8c51090218ac4bd806b018617dc5028ee88187004c438803f0bea1164116406b8002004c240803f013e0f0c035815d02ee09340618ee882bb004c3158a63050d051e00985390fde0c4a086c0391181040601c882081fb00044be40ad800202b206ec0dd1cde07b460c40dd83d2079c63c40c38bea3aa2034c01300d200fa053c3c30292357a034cc790bea31d2022c039114100fe00980fd01ba00fc71580450aae21240e3810c808b3b5401f8e2b03da312201fc00101ba00fc06a81010d7611941068da9203634dc7448225202e36cc66d403f8d76004c06e803f1daa155c6d480130bb62b6c23281c101ba2d9407e8849194a170412e87770816214c0168045189234dc3938cdb014e030c0ae90b500d100fe00980dd16ca03f429c85ff0bb61ee408086bb012200fc30b821b17220b3c3c98314824f000469041258bb6004a086c0fd11110376768845d01fa037201fc0fd026600fa085cb990bbe004c2f584ed078103f60008c4901fa37dc08587dd1a6e1fd48108e8881fb000480b8e8881bb004c08080fd1a6e037466b41018002328a07ec01301da12045dd862b16ca0a1c1ff91071d72041422c846b098a2d0c13e40dd8026116406e40f58fb20b9a06ec0010026212453180dd0786093476a85ef08ba0b9c43b83ff00a903ce0bf8bfc81bb004c74485f507863aa2068c1010626303c0338849107a214c5a8888c818f00040e88079049a2c1a03dc00103a201e41268e2080d70f0c39a406194e221b202bc05700c2277c49f85cb00d626fc03d804280d701ac03dc601143501ae000898301d223d41d6812b0b96182c79586c5059a070c029406193be24fc50a805b815e0c4c80e4057927e231c01c80e30762286a028ca751eaa0c1410e808e80730004496897b01da00e44ef819b018a015c06e8a9300a1015e00085cb12f61bc435e874110e500e601c887680870f0c03d4039800224b44bd817901ba00740098001125a03744bd8179013e00042e5897b059a057c1fa4027800225ec2c989de803b019c33982cc801f004c0338175179217d45ea4005800225ec496806b22a900060098295003a004c000800f01da010c0028439004e037c0e9844b22721bec33a8039021a09940b0817b115d00e6009800f01da00e469a802701be074c00080f508a634ec34980108073004c7b7800f01da) (ReplayFast.packedGroup 6 0xc0426e40cd94ae04945cc80cd091503ae0558033070603aa077c4cf111503ae52b8125066612ac4bf40d989be0ddc15f40d7824a37a412e8099056236da065c03308ba032c06b888b037e22342b7853f04fd035e06581bf01b2035c0758945128e15bc0c2827e81d7172c0a7824101bb0c2c35e8df081b3035c49f8885029e277a06bc0d710f224fc4ef8211076227d206bc0fd10fa24d40bf841913a9032e065887b13a224c407083b113f1032e4448a1502f6279405c8942817f0edc42440bd83a6074446b8e1881070ad42b58087010502e688f82270df502de0e880371c3102ce0578f4881571174019408d95b61b440468bc91a662c541b3803e815330c4742835d1d0502562b583e080bb222401d884880673a2c019826f03b20ce4139803f01563824059403380663a2c19c805d012a09cc01f4095881e02540df8ae8812b2da44a2873b1445017619c8273012a00fa019c577016e3b1402e8edb00663b6405480b90c2e02f205cc0b9017b04940c940a9837e0cf405440b98c3601ec7be8126816f00cc76c81250326185c30d80b906a60d5405b81bf15b6049c03d40b986723a2a05bc35306aa06fc56d8cf0806714e401940b39d760d9c62540ab86c2312a054c56f14010256625836706c23aec5708ec480ff0a3c144825d05e1017e06c80d7062900ce09281a280373a6c0658140800303bc05c855b01de03ac04d802901720d3c04a8099004a006c3c3800104fa00cc02f84ff0c460374215807f054a043a03fc001003600943c3805f09fe188c05c80eb01de026c014834f04fa00cc06e807f0855017e05c80eb01de000404d8029069e09f4019801b004a1e1c27980a900be03ac012809919d201fe7b5866d0515017e05c809b000200a41a7827d01de13cc0758033015210ac03f8223024a017a03fc627035e0a5a02fc09b005202ac07583a91b1900ce26b809b0132185c30c825704a6088c6c681b500bd000601980b901de13d400090b9016d00ce05e80ef09ea31ba000c0ef09e213d46ef80bd01d6182404d802901720d3c04a8025017e01fc07883d3058a047412c83230a7200045ca80171c0e00cc03b8358800302cc1ac800103860f1c0198d08823b00fc11d83c7006502f607780eb013600a405c834f017a02d413e906b09ea13c40e982ad1a1d03be0778e6903a602e4014811d1bbe00940778775035a0a12077c0b9005241ac08e40eb817203ac014811d05620264012810320d600a400d81250eee098c149861711e503ae01280b90ab600a404d834f012a0264075827d1bbe01fc09040eb817204bc85c80eb016f02dc05e8231012a0264012801b01de040c6778ccf107904be00d80290eee049401282b101323412075c01b00521ddc0928025056202640d68d0481970d74101407f81d201fc0e980be8173078c014809b004a006c0d58fe9050502ce29c839306c20c1a04ac02901363d5404a40a7878e015a04ac0bb012a0b7411a8095817602cc09780b9012a09f483584f5003600943c38ddf061a00a40928777062a10dc0cd80e90e0a299c6678c2f11d5025604d80bb04fa41ac278801b004a1e1c6ef80b3025e0264014825703223cfc23f82e9015600a400d83a1024a09a2024c2710129005e00b814308ba0122038c1ed03c1012e138845e8093024c01f801714c60d5c053804904c603ac2ef827d0a220f0428e83ab0a72061c025810500e230dc15980ca814f005c049815102b2029c13e4159812600fc00b8357009205441318a6302a505460a1801708b9050e01f801706ae024c5318257028606a40768bbb02b20d440f681e11d02177c42f8d73006203a46b1815103a606ec75481d3032a083c47d41ed83fa084a0f0cc5f1dea0d8c7754159807e005c0a181a90126095c0ac815d97763a04018823882b3024c21280ed02b207fc0ae871a82b300fc00b81430352024c07683ab042e056462f81ed1de9056611681050dbe00da0a1c0170126050c01f8a6306ae056413e825701da2eec2408de70989056612b826302a7177c27681588287095c07585df04fa050c31184c517762cd20a1c25701d60eac12782630a72298c13e851d00e230dc0e980ed056a0a6a079c5c108f503762b3855a81970eac0778f3b0096224408240a797760d42038cca90195012e62f83e51cc9012601f8259026e185c049801714c603b45dd8c751e120d8c1b48eff1de2012c42f87a51bca1ddc6e98cf6802f005c04980a714c6012401f83ab01da2eec60580dd04b230dc0e983ff220e00fc19c81d9035201c2065c03f1c7e06a471e40178126029c0248c37007e054c14a8f8b1816298c13881e301da03cc06582bb002d032e0ec8e9908b6217c1c54017828600fc13881d918f23e2c6058a630196317c1c7838b09c204dc00b40f394b2235c01b80f305c1005e53182b507fe0c8c5ee82d3002e30ac4e04001800207820c2c0010309031600080c48027136c0094307860e004a15cc2b900250e4e590801282470004091431180020c42097c001025d027e04f80128723139c00940fb800203ea1c4c0010995015602a8012870f1ee400943778002238a187c30f002501ce0398012828305040094373800210221b8c0010d3d05c6000817086cb000438742038406004a1adc0010f2d03ae0758012867f0cfc009435980020fa2140c0010501)) (q (ReplayFast.packedGroup 6 0xb1c033839f18c209444fe4041800616f409285b9007e120412a85c103b207a412c8539054213141398321098645fc0ed8f750462070403381f10d1e1a841968cb900823182036c4c50022101c1de403f83b20d1c06180a71d4d00f601b82ec80671054117402f854605a2010c03901da00bc061802102f22a4c16686bd0d8a1bcc7b883b905d624c2010c00306660ce41ab88490042034c0af8273014621a404980b5026100be01c80ed153e00bc4248d0705a22222010c849053e0084444402f81da2a7c01f4025800603b41ab820d05ce0094017803303a62a7c036803d007f00fc01c406d861e019c5e3403d83a200f4684403f82f224f2019c2e701da08340e9819b153e33e40e58358805f212410682e701da074c54f81ca804b0b9c1208025005d00860a38020805f21240e1814d01f9009612082e703d6070c13686a70df2447c07e4023940e09e200cc733042100562b790628023000c13e81a900de01c2005c1bf1721000e00180db001600cc132801100321aec0118339005e107c01f80151861008e00880030016008c04c8333004a01b4153820d0032004400180db001600cc132828900fe2c7c11e821f213e12dc2178d6d09de0e4203fc00b0066004410680190006036c017832508060e42036c33301b602dc0e88d6d0332062c0e24025824a0f22011c0190066002c132831f0022156c00180db04ae008c6208025005e022c20180b6805f00cc132832d043e3a0c84f8d6d02090096019826504ae074c04b808b05b5008e00c803300160994008800301b6008c01281d3012e030c10f80f506590096008800301b6002c051802509021d941778d6d016d008e1128288803300cc0058265063e00442ad8a57024a147428885150182056c00c828315b62fb41998225005d006609280c102b602841b8802e8023295c005803304ca095c092831b003201b41a9846301420974011801080db002c12b8a57000601b414382e680db002c12b831b006609940e9806d00ce30c2036c1d3001600cc1328e011d09009617380028033095c18d86bb0435000e005801900060eac00580330032000c5dd8265063e156c012851d1eaa0ce45f640258066002c00c800304ca177c10f82730151000e0198265063e156c0468d0b063e00cc1328bc91a52079c19c83330006147404b823b007d0066012800b063e00cc13282570636295c14380ed1792037c00c8e011a690096012800a809f0414057807d12410106057899c806b0ffc196402980722312012c31f006609940e98b3f1a52042c5dd8c311d060d9c1ae803f162a3a1200ac3611d09002e06280ab002a00940058125006603540ec8387013a18643ed80290d760a441468e0f06920dd43bb80350082074c10e90a701b6013c424865710a5013e005801503b2049401280330d760a3470780d50fb600a41a48777013a0dd401a81851a3501061c3861b0c32245452b8125008202dc14e8d1a808302042524035870e186c30b80c304aa02b402781c1036208dc0fb8035109206e44294035853a2072014c1d9006604941bc8e0f043100567fa800b007e005430d82b5070e0c6c0ec83c7017900560058025002a058c0b7816b022e044c19982890a2e14a4072838b173235b401440158016295c0128125002a143c28b802f80460a2200ac02514ae002c01781e3002900be092828901fe008a00ac3870c32002c52b8025005e0494294852101ca0e2c13080d502062e640948291006a1dec04787f9002900d630c804d008e0a041ad80b700f20662017c1250fb5009652b800b01560764012816d0d76089412e8c41005e116c294838b05fe01b2017c00b01560764012802f01860a74747402f801602ac0ec83870c3618640b686bb044a31040f1861701aa05c40da823701f60aec7314025854e02ac00581d9070e186c30b80d514ae049413980250b7a06d40b881b2805304cc7464025801600cc1bc81d91fea125a008c3710625002e09280cb09be1aec012800b08ca329480d825d1ada212410a885280171aec10d8025001604940558033019600a41c2837d14ae00fc0178af51be62fdc6e88df5006a0b4417a868b002235b409583c11e7632cc1da875f0ca23f043658c5d20a60c72017c0cb0d7600940178be31afa0b446b6842503ca079c001402f806602ac065800b0d7600940148385007e02c41be84df005e21240e38e291c4e301c1f3805d1f4100be0ab8033024a00a41c2803f01620df45f38a570a72086c2e381091ada372c0178a55188a10941e0804101b20f9c79d820d03ca2ec400183b505e609148654029992e0fbc03f8109005101fe26f8849038e024471840299886313a012c1250d7601fc151819b0436030c0f280250052097c6d5828d062a059c1d9810e818b03b40cd834b05ce33ec06282c106b1002e35d830d0196002c17f8291056e03340b6806d065503362e3819b069600442678122801700cc0558383070e185c52b837f0196137c09280cd01de035c17e800b149603aa005c38714ae049419a8047001612ac03f40ef861a032c0cd834b002203ba075c7770915035e06680eb006602ac1c183870196137c06b82a31ada03c460681bd016d03c601980ab06fe286401f40d7806602ac1c183870c32185c52b837f024a032c26f849d0146023c73e81a50252035c12e828b036e) (ReplayFast.packedGroup 6 0x7640d480ed004a00040208848801b000c00d8007000a07640f481a901da009400088350632004a000c003000a06a40ec8007003611fc12c8009032e00041c480c3001a07a404a8b1f1919006e003819a801b000c00281d903d209640d4819b01da009404581d1106a0c6400d4007800600140ec81e9001a31fc12c83ff03ae06a41278153003640fc003401b83a600f2006c003000a06a40ec800904fa29d409c83d88013000c00281e903b2002429c81a901760324032832d0035002e02281ef0219002600281d9068e107c3b28003000a07641a3847f150609640d4816305d10016001800d001620bc01b8005097e04dc1b28009092a38dc29b400d800600dc00284bf026e0d940048495001611741bc884b018643c416f4009806e001425f834c800b00140cd800906f6180c005848302ee20bc015803f087630bc6a78372801300140cd813b000600dc00282a3026e002419185b71f1a46046f5830308610026001824f0c1e00240068271068a0c04008c38b0021003626c8037000a093c299834908b9002600680030012002c0e890a5182500ae0048005036a066a006c009000a066c0da800303c609ec002819b001242940058177001a00ac41781d1018e00bc39b8f69023628a403c8c051af6041c028400d80060024006860f006e00140cd800b02ee20bc063802f0066012c016845c80670b7c06384a703a210dc617830d119a353c17080330e5202fa017cd4f048100b61c583270ad9003600280ac801300140568005033604f40018037000a066c006825d04aa0ad409b84850c1204ac151824f06460d6c2bd87ab0232043c04e80a5005e0e9c004834500560ecc0258c13227601341108cad04ee00b409982110c7633d2016cc3b05c90026001825d053208342188531035609d413d802d055208845f38059001230cc12387530296063c32c864d221a01d4668400d800600dc00282a3033604dc0b3800d0dbe3dcc1ff400d800a002c0bb800d007f0904320803f066226c201fc641008e277a006c005001605dc01f800c808f20bc538403f905e011c01f893f0736241a023c853110a1814030403f81c209ac50a81d502f500364df8925137221b405c824c800b002c01b824f02ee0af425c803f14ea003404288fd0d7609540238f5d000a0154424863b1249011e0018037049e0af425c803f14ea002c006808511fa081c0bb825d068a11ec04d82f90672067408c810f0766012c4f482b70c0620bc89d80470876013c61740478c062acc120400d800600dc12782bd007e002c09b817703a201240ae832d20d631fc55d81d3207e011c102805f001a163c197405f83a2001402f82e100de342202fc05f00da212202fc07f0025012601b824f057a00fc53a84b90962002c103816304aa0f640248f45027615b414d4049857a097423d82f90ada01ca01fc003049e00dc15e800b026e004402f804903a6080416a84b3049e0af41868c13007e01e4068406f831203840c0405f8006093c15e8037026e00440ae800b04020b54259805f07f6011c19682350972009441a848d0416030c118405f8126017c1af836b179d017e5ec83611aa50126835832d07fe021c0d0865e801700dc02f82a309a601bc00583750861002e02f84d300de002c1a682a3009205dc27e8ef303823de470e81b51c6e02fc1d2878f207e04e431d807104821ca41174071927a26d2037c03708ba017e001804909a600dc09b824f02ee120415e84bf00de017c157811f062e39ac1828d7080bf000c09b824f09020af40378e3700be172c6a7807080ff038400e4071848203f4038806701c2044433886f3223d01c642981811b6207e2037c4d3133215a477980e904020bec15c405f9c6e017c496406d83a60f0c0c6405f8b921d5430586f90d8a017c21c8f65004601f42b3892480bf0b3407e4051826a2122024c4d3006e093c0cd82f9057a12c425c8051086100de01b824f04c6095c061819b00be01b40248163083901b6127826304ae0a8c061834d0af6277202fc003049e098c12b82a30336030c01b860d0c2e0d1c024805f059e09e40e68afb05aa0f5202fc24f04c6095c1a380370186066c024832d05c60a8c30680f30006093c1318257068e00dc061819b00920cb4171860d00960a12024c0e9010500de127826304ae074c01b834718723a9c1b58eaa806f093c1318257054600dc024838c806f093c13182570546017c1b7803680bf093c131825705460e3c024c0bb0f5500de001824f04c6074c30686170092074401b804b182500de12782630c2e01240e881d300be00dc710405f90be1aec0e9824a80930ca40e782ce808320d418c400783d2001c03d403f80060abc08f40078006076412c81e9007e001c17c865d065a030c1738ea717aa0d9c6a3403f94d20ffc1738318800f000c10681d903d2140c092832d008201fc01f860904ba01241ca84a30526004425a800700ce017a01fc03f03b207a4196807f00820ad4106812500de01c403685bf0a220a4c00883710cb901fe0ec851506420042038c00303d2078c02480c30c1e08da036d17f17ba01b2037c18b056a049406182251eea0a4c2dd829b044231ba036c1d900ce140c02f4005800a279202fcc2d0676069c60d4041800600fc2408041021e16f409285b900be17040ec81e9065a062c12c806d022a))) (q (q (ReplayFast.packedGroup 5 0x4c00b800f1119004e09580390036038c01180210026222200ec067004d005601181d3002a23e441e8017003900560e9800d0036070c00a81d105d9005600d81c3002a006c35282670b360cda00ac017001a14e4348863f03ea019c00a888c8007000c00640238076006e011800d003607a44a24023801a006c0df8023001a0014281855b141a008c00680050a7e009449f850303a60b5c5ce8b9f059616540224025804600940ca81eb10920f1c2c28ffe8063156c0064025802e006e4a1800d0036137c002807a804715bc4a3401b801a006c0ec89450a72171c4a3801f8c02051200dc23f1092003400180050a72137c033801b14d200d4630401b925a03b41738ab90b3900660ec800c802f06fc0064011800a003600688490022005c12b88770032049404f826307860154074847f033e00c417380891a61006641e887704ae21240928263004a01542b38381003d005e008800d002e00642b4888510ee210400d87391a9e18fc16480e910da162429f887d111610e4011401b801a18044464019909220f40128e7910a6097415781730c06043a00bc00d03e5004601980110ad6005c043801b001a212400c80db0cae03dc4294033801a2124444802d818e1cea00dc011002e003442482571112126c00d8853039220f200dc2570906083415a856b05ee2b6415e4011801a21240088889143207ba008c00d024a005c15e83c3065a04145bf8e9f06720ccc0e98183056a004477a829b06a63d541818b5d01ce0d04115800117760ebc07c40198ad6021c15a84830fb20c941ad82a308ca0fcc0aa87aa802f00340808849002e038c0af8888802f20b4006c019001a038412085cb002e03741084019801a005c49681eb0b921e9c00c4017802e049415e802e802f003406d82e7024a120417782bd00ce0f0c10e8c3c801b0034092802d001a07ac00b8067078600740618c02802f00340bf893f04ae05dc00e801b170e060c00b402f83a60072016c2bd03d624fc0bf892d126a2904166402b859603b2013c17903bd007603383c302810036006802d003a26d401589df004e07746f8402b936a049401482bd00ce0f0c09f80e700d6060c61e401d8b96007406e89de803b049412b82bd00560072016c00d0026095c09282bd04c6007402a802b82ee006e1e18067187a05d419981d3098203b2009c14f088227da006c24107620582004c5990581001e1e380e70465000e12c8002800b06a400140018006001c00281a903b207a4000832d01863a6a003c003000a06a40ec800706ce0aaa003c00503d2076400080090a7201a403381048003000c00281a914d2000c0068007000a) (ReplayFast.packedGroup 4 0x24a441380ed001d005600d800900160434018801d01c6000400a817d0042220200ac01b021a038c006800501da340a005c03100060054006800500360004104840f0016071c0068539015e1cb200ac00d0a72006c0e380b313be0f1c0f740138052016c00d40098006003429c817b001209040038013015e076400a849b06210056006817b0482004c05781d9000e006c1fc82488027000c00d817b038e003429c80090482001c33084eb0e421aa400981d9019e126c59582488027006c0bd8009001a14e40e384eb0e421aa401880010026071c13680db0fb20c22009c17b005a006a004c17b001a14e41208009015e407400d4009801a14e41208007003607641a18228800f004c12080070046006c0fd80e10011001e0068005002a007c0748017002629a416580070856061c0f9401f803e008c009817a803f007c00d80130482038c00b80ed001e07ca00fc2430027006c0118013003e009c4f28a15017227f2013c0130036008c28187c700620db40b282d8803f0174009c00d000a005400b8013003e019c0138a69059603b41738bd4804f006c00a8013003e009600b8067001a001402b817f03be00a41e380e90856061a00fc003001a001400b882d10ee03a4534899910da096c1bd40138036172c095803901c6003429c80ed003e)) (q (ReplayFast.packedGroup 3 0x400681e9000e222c0048001001a07a400389e6801300bc00d80e100120004006800514d200ac007400980ae000400681e9000e0524000800d03d2001c44580010036009400680050a72006c0e98b5500ed000600d80010b2e0b0c3e34001802a007c018801d0002002c095801b0012172c021802103a2074c03c88f91b9e014c795402181b61f6484b4015803e00c4000800b0036172c02181cb11f20ad44e28013002a15ac04383331f39007e39d801a803b006c4f2813f10ed000e001833e802b000c260401380060ffa005c0130016006c0868929002a22ec03e8b22802b043400d8009003a2222005c00b002a) (q (ReplayFast.packedGroup 1 0x27fa001c0090036002c4f3800300c60034002807b038e004c22389c68017002451140038022006c09680010012000c61c82d702ca3202004c0170003) (ReplayFast.packedGroup 0 0x20064003801b0016279c00183a307d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28186 : (runProg 6 (evenMask 217) (s28186,get4 s28186 0) p28186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h44 h46 h54 h56 h63 h64 h68 h76 h77 h84 h87 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have good : Claims4 f s28186 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4647 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R Z6790 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7469,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z290,(R Z4883 u76 76),Z290,Z290⟩,⟨(R u91 Z1379 91),(R Z6060 u24 24),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u126 Z2390 126),(R (R Z6880 u44 44) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,Z7668,Z3471,Z3471⟩⟩,⟨⟨(R u91 Z531 91),(R Z5333 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u65 Z1695 65),Z6342,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2612,Z7077,Z2612,Z2612⟩,⟨Z3733,Z7825,Z3733,Z3733⟩⟩,⟨⟨Z779,Z5632,Z779,Z779⟩,⟨Z1856,Z6632,Z1856,Z1856⟩,⟨(R u56 Z2884 56),Z7210,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4741 u76 76) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1109,Z5855,Z1109,Z1109⟩,⟨Z2061,(R Z6817 u68 68),Z2061,Z2061⟩,⟨(R u126 Z3206 126),(R (R Z7518 u24 24) u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4942 u90 90) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u77 Z1481 77),(R Z6128 u24 24),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2454,Z6898,Z2454,Z2454⟩,⟨Z3564,(R Z7713 u24 24),Z3564,Z3564⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5367 u90 90),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1741,Z6422,Z1741,Z1741⟩,⟨Z2652,Z7104,Z2652,Z2652⟩,Z3783⟩,⟨⟨Z811,(R Z5674 u107 107),Z811,Z811⟩,⟨Z1908,Z6708,Z1908,Z1908⟩,⟨(R u57 Z2947 57),(R Z7245 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1145 7),(R Z5963 u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3337,Z7566,Z3337,Z3337⟩⟩,⟨⟨Z387,(R Z5015 u106 106),Z387,Z387⟩,⟨(R u91 Z1585 91),Z6168,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2499,Z6969,Z2499,Z2499⟩,⟨Z3617,(R Z7747 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u77 Z684 77),(R Z5406 u90 90),(R u77 Z684 77),(R u77 Z684 77)⟩,⟨Z1787,(R Z6498 u24 24),Z1787,Z1787⟩,⟨(R u56 Z2677 56),Z7145,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3860⟩,⟨⟨Z864,(R Z5739 u117 117),Z864,Z864⟩,⟨Z1954,(R Z6733 u68 68),Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z7276,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4371⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4839 u76 76) u106 106),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6008 u68 68),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z6859 u44 44) u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3390,(R Z7596 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z456,Z5240,Z456,Z456⟩,⟨Z1646,Z6216,Z1646,Z1646⟩,⟨Z2576,Z7024,Z2576,Z2576⟩,⟨Z3665,Z7769,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,(R Z6542 u28 28),Z1825,Z1825⟩,⟨Z2735,Z7166,Z2735,Z2735⟩,Z3931⟩,⟨⟨(R Z943 u27 27),(R (R Z5775 u106 106) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1976,(R (R Z6753 u24 24) u68 68),Z1976,Z1976⟩,⟨(R (R Z3092 u44 44) u64 64),Z7418,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4518 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5827 u63 63) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2022 71),(R Z6798 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7481,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1388 91),Z6084,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2403,Z6886,Z2403,Z2403⟩,⟨Z3501,(R (R Z7692 u24 24) u28 28),Z3501,Z3501⟩⟩,⟨⟨Z551,(R Z5341 u90 90),Z551,Z551⟩,⟨(R u65 Z1703 65),(R Z6362 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z7084 u24 24),Z2623,Z2623⟩,⟨Z3741,(R Z7844 u44 44),Z3741,Z3741⟩⟩,⟨⟨Z787,(R Z5643 u117 117),Z787,Z787⟩,⟨(R Z1866 u68 68),Z6644,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),Z7219,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4746 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1116,Z1116⟩,⟨Z2074,(R Z6822 u68 68),Z2074,Z2074⟩,⟨(R u126 Z3210 126),(R Z7524 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1495,Z6134,Z1495,Z1495⟩,⟨Z2481,Z6909,Z2481,Z2481⟩,⟨Z3570,(R Z7725 u24 24),Z3570,Z3570⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R Z5376 u90 90) u106 106),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1754,(R Z6450 u24 24),Z1754,Z1754⟩,⟨Z2658,(R (R Z7118 u24 24) u28 28),Z2658,Z2658⟩,Z3823⟩,⟨⟨(R u1 Z825 1),(R (R Z5701 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6714 u68 68),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2951 121),(R Z7252 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1222,(R Z5974 u68 68),Z1222,Z1222⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z6843 u28 28) u68 68),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3355,(R Z7583 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z415 65),Z5045,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6180,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2504,(R (R Z6982 u24 24) u28 28),Z2504,Z2504⟩,⟨Z3633,(R Z7752 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z689,(R (R (R Z5417 u63 63) u90 90) u127 127),Z689,Z689⟩,⟨Z1794,(R Z6508 u24 24),Z1794,Z1794⟩,⟨(R u20 Z2682 20),Z7149,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3864⟩,⟨⟨Z882,(R Z5748 u117 117),Z882,Z882⟩,⟨Z1961,(R (R Z6738 u28 28) u68 68),Z1961,Z1961⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7285,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,(R Z4853 u76 76),Z163,Z163⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z6016 u44 44) u68 68),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2316 u46 46),(R (R Z6865 u44 44) u68 68),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3425,Z7613,Z3425,Z3425⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5275 u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1652,Z6232,Z1652,Z1652⟩,⟨(R Z2585 u54 54),Z7045,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3689,Z7797,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z740 71),Z5575,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1834,(R (R Z6555 u28 28) u44 44),Z1834,Z1834⟩,⟨(R u126 Z2816 126),Z7188,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u20 Z974 20),(R (R Z5784 u106 106) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1986 7),(R Z6759 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3102,(R Z7436 u24 24),Z3102,Z3102⟩,(R Z4562 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5837 u63 63) u127 127),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2041,(R Z6805 u68 68),Z2041,Z2041⟩,⟨(R u126 Z3198 126),(R Z7491 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4921 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1392 91),Z6110,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2429,(R Z6890 u24 24),Z2429,Z2429⟩,⟨Z3512,(R (R Z7696 u24 24) u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5352 u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1714,Z6404,Z1714,Z1714⟩,⟨Z2642,(R Z7091 u44 44),Z2642,Z2642⟩,Z3757⟩,⟨⟨Z799,(R Z5653 u106 106),Z799,Z799⟩,⟨Z1871,Z6668,Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z7227 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4770 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1123,(R Z5915 u28 28),Z1123,Z1123⟩,⟨(R Z2080 u120 120),(R (R (R Z6829 u24 24) u28 28) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7529 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4981 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1541 126),Z6144,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2487,Z6915,Z2487,Z2487⟩,⟨Z3595,(R Z7732 u24 24),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R (R Z5384 u90 90) u107 107),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨Z1761,Z6468,Z1761,Z1761⟩,⟨Z2662,(R Z7126 u24 24),Z2662,Z2662⟩,Z3830⟩,⟨⟨(R u65 Z845 65),(R Z5711 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,(R (R Z6721 u28 28) u68 68),Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z7265,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4819 u76 76),Z88,Z88⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5988 u24 24) u68 68),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2204,(R (R Z6847 u28 28) u68 68),Z2204,Z2204⟩,⟨Z3375,(R Z7588 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5194 u90 90),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1634,(R Z6192 u24 24),Z1634,Z1634⟩,⟨(R u57 Z2512 57),(R Z6989 u24 24),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R (R Z7759 u28 28) u44 44),Z3645,Z3645⟩⟩,⟨⟨Z695,(R Z5528 u117 117),Z695,Z695⟩,⟨(R Z1815 u107 107),(R Z6516 u24 24),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2694,Z7155,Z2694,Z2694⟩,Z3874⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5755 u106 106) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1966,(R Z6742 u68 68),Z1966,Z1966⟩,⟨Z3018,(R Z7401 u28 28),Z3018,Z3018⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z4862 u76 76) u106 106),Z247,Z247⟩,⟨(R u91 Z1369 91),(R Z6023 u68 68),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u77 Z2334 77),(R (R Z6870 u44 44) u68 68),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3433,Z7632,Z3433,Z3433⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1658,(R Z6308 u24 24),Z1658,Z1658⟩,⟨Z2598,Z7050,Z2598,Z2598⟩,⟨Z3707,(R Z7808 u44 44),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5597 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1844 u44 44),Z6576,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2828 56),Z7195,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4002 u76 76)⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1993 7),(R Z6779 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3115,(R Z7442 u24 24),Z3115,Z3115⟩,(R (R (R Z4587 u63 63) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4735 u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z5846 u63 63) u127 127),Z1103,Z1103⟩,⟨(R u56 Z2049 56),(R Z6813 u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3202 126),(R (R Z7512 u24 24) u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4931,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1447,Z6116,Z1447,Z1447⟩,⟨(R (R Z2450 u107 107) u127 127),Z6894,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3528,(R Z7707 u24 24),Z3528,Z3528⟩⟩,⟨⟨(R u77 Z631 77),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1727,(R Z6410 u28 28),Z1727,Z1727⟩,⟨Z2647,(R Z7097 u28 28),Z2647,Z2647⟩,Z3776⟩,⟨⟨(R Z806 u76 76),(R Z5666 u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1894,Z6688,Z1894,Z1894⟩,⟨(R u57 Z2943 57),(R Z7239 u24 24),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4778 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1127,(R Z5959 u68 68),Z1127,Z1127⟩,⟨(R u57 Z2086 57),(R (R (R Z6835 u24 24) u44 44) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,Z7550,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5001 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1574 u27 27),(R Z6155 u44 44),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2493,Z6952,Z2493,Z2493⟩,⟨Z3611,(R Z7743 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u77 Z680 77),(R Z5395 u90 90),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1765,Z6488,Z1765,Z1765⟩,⟨Z2666,(R (R Z7133 u28 28) u44 44),Z2666,Z2666⟩,Z3840⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6726 u68 68),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z7270,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4833 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5996 u68 68),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2285,(R Z6854 u68 68),Z2285,Z2285⟩,⟨Z3384,(R Z7592 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5206 u90 90),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1641,Z6202,Z1641,Z1641⟩,⟨(R u121 Z2547 121),(R Z6995 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3653,(R (R Z7764 u28 28) u44 44),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5541 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,(R Z6526 u24 24),Z1819,Z1819⟩,⟨(R (R Z2714 u84 84) u120 120),Z7161,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3878⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5766 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1972,(R Z6746 u68 68),Z1972,Z1972⟩,⟨(R u121 Z3046 121),Z7409,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4486⟩⟩,⟨⟨⟨Z270,(R (R Z4869 u76 76) u107 107),Z270,Z270⟩,⟨(R u91 Z1374 91),Z6032,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 Z2377 126),(R Z6876 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3456,(R Z7641 u24 24),Z3456,Z3456⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z5302 u63 63) u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u1 Z1672 1),Z6328,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2607,(R Z7071 u24 24),Z2607,Z2607⟩,⟨Z3713,Z7818,Z3713,Z3713⟩⟩,⟨⟨Z770,(R (R Z5607 u63 63) u127 127),Z770,Z770⟩,⟨Z1849,Z6600,Z1849,Z1849⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z7200,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R Z4022 u76 76)⟩,⟨⟨Z1027,(R (R Z5803 u107 107) u117 117),Z1027,Z1027⟩,⟨(R u71 Z2007 71),(R Z6785 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3119,(R Z7451 u28 28),Z3119,Z3119⟩,(R Z4614 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1054,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R Z6791 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7470 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z291,(R Z4884 u76 76),Z291,Z291⟩,⟨(R u91 Z1381 91),Z6068,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2394 126),(R Z6881 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,(R (R Z7689 u24 24) u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5335 u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1698 65),Z6348,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z7078 u44 44),Z2613,Z2613⟩,⟨Z3737,(R Z7828 u44 44),Z3737,Z3737⟩⟩,⟨⟨Z780,(R (R Z5637 u63 63) u127 127),Z780,Z780⟩,⟨Z1858,Z6636,Z1858,Z1858⟩,⟨(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R Z7211 u44 44),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64)⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4742 u76 76) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,(R (R Z5856 u63 63) u127 127),Z1113,Z1113⟩,⟨Z2067,(R (R Z6818 u24 24) u68 68),Z2067,Z2067⟩,⟨(R u126 Z3207 126),(R Z7520 u24 24),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R Z4945 u90 90),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1484,(R Z6130 u28 28),Z1484,Z1484⟩,⟨Z2463,Z6899,Z2463,Z2463⟩,⟨Z3566,(R (R Z7714 u24 24) u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z5371 u90 90),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1744,Z6428,Z1744,Z1744⟩,⟨Z2655,Z7105,Z2655,Z2655⟩,Z3801⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u69 69),Z6710,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2948 57),(R Z7246 u24 24),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4792 u76 76) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R Z5964 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R (R Z6840 u28 28) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,(R Z7568 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),(R Z5019 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1591 91),Z6174,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2500,(R Z6972 u28 28),Z2500,Z2500⟩,⟨Z3618,(R Z7749 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u77 Z685 77),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u77 Z685 77),(R u77 Z685 77)⟩,⟨Z1788,(R Z6500 u24 24),Z1788,Z1788⟩,⟨(R u56 Z2678 56),Z7146,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3861⟩,⟨⟨(R u20 Z875 20),Z5741,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1955,(R Z6734 u68 68),Z1955,Z1955⟩,⟨(R u121 Z2964 121),Z7278,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4843 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u121 Z1279 121),(R Z6012 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6860 u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3415,Z7605,Z3415,Z3415⟩⟩,⟨⟨Z459,Z5241,Z459,Z459⟩,⟨Z1649,(R Z6218 u44 44),Z1649,Z1649⟩,⟨(R Z2581 u54 54),Z7039,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3671,Z7773,Z3671,Z3671⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z5552 u107 107),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨Z1828,(R Z6548 u28 28),Z1828,Z1828⟩,⟨(R Z2740 u54 54),(R Z7168 u44 44),(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u91 Z958 91),(R Z5777 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1977,(R (R Z6754 u28 28) u68 68),Z1977,Z1977⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7419 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4549 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4690 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5831 u63 63) u127 127),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u71 Z2023 71),(R Z6801 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z7483 u44 44),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1389 91),Z6092,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2423,Z6887,Z2423,Z2423⟩,⟨Z3503,(R (R (R Z7693 u24 24) u28 28) u44 44),Z3503,Z3503⟩⟩,⟨⟨Z557,(R Z5346 u90 90),Z557,Z557⟩,⟨(R u65 Z1704 65),Z6374,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2625,(R Z7085 u28 28),Z2625,Z2625⟩,⟨Z3750,Z7846,Z3750,Z3750⟩⟩,⟨⟨Z788,(R (R Z5646 u63 63) u127 127),Z788,Z788⟩,⟨(R Z1867 u68 68),Z6652,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u57 Z2935 57),Z7222,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4071⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4749 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1118,(R (R Z5868 u63 63) u127 127),Z1118,Z1118⟩,⟨(R Z2077 u120 120),(R Z6824 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3302 126),(R Z7526 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4969 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1530 126),Z6136,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2482,Z6910,Z2482,Z2482⟩,⟨Z3589,(R (R Z7728 u24 24) u44 44),Z3589,Z3589⟩⟩,⟨⟨Z652,(R (R Z5380 u90 90) u106 106),Z652,Z652⟩,⟨Z1757,(R Z6452 u24 24),Z1757,Z1757⟩,⟨Z2659,(R Z7121 u24 24),Z2659,Z2659⟩,Z3827⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6717 u68 68),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2952 121),(R (R Z7253 u28 28) u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4815 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5976 u68 68),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R (R Z6844 u28 28) u44 44) u68 68),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3359,(R (R Z7584 u24 24) u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5050 u63 63) u127 127),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6184,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2506,(R Z6984 u24 24),Z2506,Z2506⟩,⟨Z3635,(R Z7753 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z690,Z5516,Z690,Z690⟩,⟨Z1797,(R Z6510 u24 24),Z1797,Z1797⟩,⟨(R u56 Z2683 56),Z7150,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3866⟩,⟨⟨Z897,(R (R (R Z5749 u63 63) u117 117) u127 127),Z897,Z897⟩,⟨Z1962,(R Z6739 u68 68),Z1962,Z1962⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7289 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4422⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4857 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1312 u28 28),(R Z6020 u68 68),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2318 u13 13) u46 46),(R Z6866 u68 68),(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3427,(R Z7614 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z5276 u63 63) u106 106) u127 127),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1654,Z6294,Z1654,Z1654⟩,⟨(R Z2586 u54 54),Z7046,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3690,Z7798,Z3690,Z3690⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z5576 u63 63) u127 127),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1837,(R Z6562 u28 28),Z1837,Z1837⟩,⟨(R u126 Z2818 126),(R Z7191 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3994 u76 76)⟩,⟨⟨(R u20 Z980 20),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1987 7),(R (R Z6760 u44 44) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3105,(R Z7437 u24 24),Z3105,Z3105⟩,(R Z4570 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4730 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5839 u117 117),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2042 56),(R (R Z6807 u24 24) u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3199 126),Z7496,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4924,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1393 91),Z6111,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2431,(R Z6891 u28 28),Z2431,Z2431⟩,⟨Z3519,(R Z7702 u24 24),Z3519,Z3519⟩⟩,⟨⟨(R u77 Z626 77),(R (R Z5353 u90 90) u106 106),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1723,(R Z6406 u24 24),Z1723,Z1723⟩,⟨Z2643,Z7092,Z2643,Z2643⟩,Z3762⟩,⟨⟨Z800,Z5661,Z800,Z800⟩,⟨Z1879,Z6672,Z1879,Z1879⟩,⟨(R u57 Z2940 57),Z7231,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4771 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,(R Z5956 u68 68),Z1124,Z1124⟩,⟨(R Z2081 u120 120),(R (R Z6830 u24 24) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3317,Z7541,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z362 71),Z4986,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1542 126),Z6148,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2488,(R Z6936 u28 28),Z2488,Z2488⟩,⟨Z3606,(R Z7739 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R (R Z5388 u90 90) u107 107),(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨(R Z1762 u106 106),Z6472,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2663,(R Z7129 u28 28),Z2663,Z2663⟩,Z3831⟩,⟨⟨(R u65 Z847 65),(R Z5715 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z6723 u68 68),Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z7266,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5990 u28 28) u68 68),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2207,(R Z6848 u68 68),Z2207,Z2207⟩,⟨Z3378,(R Z7589 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z427 65),(R Z5195 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1637,(R Z6194 u28 28),Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z6990 u24 24),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7760 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z704,(R (R Z5531 u63 63) u127 127),Z704,Z704⟩,⟨(R Z1816 u107 107),(R (R Z6518 u24 24) u44 44),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2695,Z7156,Z2695,Z2695⟩,Z3875⟩,⟨⟨(R Z913 u84 84),(R (R Z5759 u106 106) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1968,(R Z6743 u68 68),Z1968,Z1968⟩,⟨(R u57 Z3020 57),Z7404,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4864 u76 76) u106 106) u117 117),Z267,Z267⟩,⟨(R u91 Z1370 91),(R Z6024 u68 68),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u77 Z2336 77),(R Z6872 u68 68),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3434,(R (R Z7633 u24 24) u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z5292,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1659,(R Z6310 u28 28),Z1659,Z1659⟩,⟨Z2599,Z7051,Z2599,Z2599⟩,⟨Z3708,Z7809,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z749 71),Z5601,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1845,Z6580,Z1845,Z1845⟩,⟨(R u56 Z2832 56),Z7197,(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4006 u76 76)⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R Z5796 u107 107),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u7 Z1995 7),(R Z6780 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3116,(R Z7445 u28 28),Z3116,Z3116⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4737 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1105,Z1105⟩,⟨Z2052,(R (R Z6814 u44 44) u68 68),Z2052,Z2052⟩,⟨(R u126 Z3203 126),(R Z7513 u24 24),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4935,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1470 u13 13) u30 30),Z6118,(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R Z2451 u127 127),Z6895,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3531,(R (R Z7708 u24 24) u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u77 Z632 77),(R (R Z5363 u90 90) u106 106),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1729,(R Z6411 u28 28),Z1729,Z1729⟩,⟨Z2648,Z7100,Z2648,Z2648⟩,Z3778⟩,⟨⟨(R Z807 u76 76),(R (R Z5668 u106 106) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1897,(R Z6694 u44 44),Z1897,Z1897⟩,⟨(R u57 Z2944 57),(R Z7240 u24 24),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4782 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1128,(R Z5960 u68 68),Z1128,Z1128⟩,⟨(R u57 Z2089 57),(R (R Z6836 u24 24) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z7555,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z369 71),Z5006,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1578 u27 27) u63 63),Z6160,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2495,Z6957,Z2495,Z2495⟩,⟨Z3613,(R (R Z7744 u28 28) u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u77 Z681 77),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u77 Z681 77),(R u77 Z681 77)⟩,⟨Z1770,Z6492,Z1770,Z1770⟩,⟨(R u56 Z2667 56),(R Z7134 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3854⟩,⟨⟨(R u65 Z854 65),Z5730,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6727 u44 44) u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z7273,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4834 u76 76) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1245 57),(R Z6000 u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6856 u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3385,(R (R Z7593 u28 28) u44 44),Z3385,Z3385⟩⟩,⟨⟨Z440,(R (R (R Z5207 u63 63) u90 90) u127 127),Z440,Z440⟩,⟨Z1642,Z6206,Z1642,Z1642⟩,⟨(R u121 Z2548 121),(R Z6996 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,(R (R Z7765 u28 28) u44 44),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z714 7),(R Z5545 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,(R Z6530 u24 24),Z1821,Z1821⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7163 u44 44),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3879⟩,⟨⟨Z917,(R (R (R Z5767 u63 63) u106 106) u127 127),Z917,Z917⟩,⟨Z1973,(R Z6747 u68 68),Z1973,Z1973⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7412 u24 24),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,Z4490⟩⟩,⟨⟨⟨Z284,(R (R Z4870 u76 76) u107 107),Z284,Z284⟩,⟨(R u91 Z1375 91),Z6044,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2382 126),(R Z6877 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,(R Z7644 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z515,(R (R Z5306 u63 63) u127 127),Z515,Z515⟩,⟨(R u65 Z1689 65),Z6332,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z7072 u28 28),Z2608,Z2608⟩,⟨Z3715,Z7820,Z3715,Z3715⟩⟩,⟨⟨Z771,(R (R (R Z5616 u63 63) u106 106) u127 127),Z771,Z771⟩,⟨Z1850,Z6610,Z1850,Z1850⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z7204 u24 24),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4026 u76 76)⟩,⟨⟨Z1032,(R Z5805 u107 107),Z1032,Z1032⟩,⟨(R u71 Z2010 71),(R Z6786 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3120,Z7454,Z3120,Z3120⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4670 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5819 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u71 Z2019 71),(R (R Z6795 u24 24) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7472,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z292,(R (R (R Z4888 u63 63) u76 76) u127 127),Z292,Z292⟩,⟨(R u91 Z1384 91),Z6076,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z6883 u68 68),Z2401,Z2401⟩,⟨Z3473,(R (R Z7690 u24 24) u28 28),Z3473,Z3473⟩⟩,⟨⟨Z547,(R Z5338 u90 90),Z547,Z547⟩,⟨(R u65 Z1700 65),(R Z6358 u24 24),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,Z7079,Z2619,Z2619⟩,⟨Z3738,Z7831,Z3738,Z3738⟩⟩,⟨⟨Z782,Z5638,Z782,Z782⟩,⟨Z1861,(R Z6638 u44 44),Z1861,Z1861⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z7213,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4744 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1114,Z1114⟩,⟨Z2069,(R (R Z6819 u28 28) u68 68),Z2069,Z2069⟩,⟨(R u126 Z3208 126),(R Z7521 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z334,(R Z4946 u90 90),Z334,Z334⟩,⟨(R u77 Z1487 77),(R Z6131 u28 28),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6900,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3568,(R Z7716 u24 24),Z3568,Z3568⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1750,Z6442,Z1750,Z1750⟩,⟨Z2656,(R Z7107 u24 24),Z2656,Z2656⟩,Z3805⟩,⟨⟨(R u1 Z817 1),Z5696,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6712,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2949 121),(R Z7249 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4793 u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R Z5970 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6841 u28 28) u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3352,(R (R Z7578 u24 24) u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6176,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2501,(R Z6978 u44 44),Z2501,Z2501⟩,⟨Z3619,(R (R Z7750 u28 28) u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u77 Z686 77),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u77 Z686 77),(R u77 Z686 77)⟩,⟨Z1790,(R Z6502 u24 24),Z1790,Z1790⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7147,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3862⟩,⟨⟨(R u20 Z877 20),(R (R Z5742 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1956,(R Z6735 u68 68),Z1956,Z1956⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7279 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u121 Z1280 121),(R (R Z6014 u44 44) u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6861 u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3422,Z7607,Z3422,Z3422⟩⟩,⟨⟨Z460,(R (R Z5257 u63 63) u127 127),Z460,Z460⟩,⟨Z1650,Z6224,Z1650,Z1650⟩,⟨(R Z2582 u54 54),(R Z7042 u24 24),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3675,Z7774,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1830,(R Z6552 u28 28),Z1830,Z1830⟩,⟨(R Z2744 u54 54),(R Z7169 u44 44),(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z3982 u76 76)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5778 u63 63) u106 106) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1981 7),(R Z6756 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7420,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4691 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,(R Z5833 u117 117),Z1076,Z1076⟩,⟨Z2024,(R (R Z6802 u44 44) u68 68),Z2024,Z2024⟩,⟨(R u126 Z3195 126),Z7486,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u91 Z1390 91),Z6102,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2425 u63 63),Z6888,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3505,(R (R Z7694 u24 24) u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5347 u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1712,Z6394,Z1712,Z1712⟩,⟨Z2632,Z7088,Z2632,Z2632⟩,⟨Z3753,Z7852,Z3753,Z3753⟩⟩,⟨⟨Z794,(R (R (R Z5649 u63 63) u117 117) u127 127),Z794,Z794⟩,⟨(R Z1869 u68 68),Z6656,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u57 Z2936 57),(R Z7223 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4750 u63 63) u76 76) u127 127),Z35,Z35⟩,⟨Z1119,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1119,Z1119⟩,⟨Z2078,(R (R Z6825 u44 44) u68 68),Z2078,Z2078⟩,⟨(R u126 Z3303 126),(R (R Z7527 u28 28) u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4977,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1535 126),Z6138,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2485,Z6911,Z2485,Z2485⟩,⟨Z3593,(R (R Z7729 u24 24) u44 44),Z3593,Z3593⟩⟩,⟨⟨Z663,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z663,Z663⟩,⟨(R Z1759 u106 106),(R Z6456 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2660,(R Z7123 u24 24),Z2660,Z2660⟩,Z3828⟩,⟨⟨(R u65 Z840 65),(R (R Z5707 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z6718 u68 68),Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z7255 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4816 u76 76) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5984 u68 68),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2161 u46 46),(R (R Z6845 u28 28) u68 68),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3372,(R Z7585 u24 24),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6188,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z6985 u24 24),Z2507,Z2507⟩,⟨Z3642,(R Z7754 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z691,Z5521,Z691,Z691⟩,⟨(R Z1813 u107 107),(R Z6512 u24 24),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7153,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3868⟩,⟨⟨Z909,(R (R Z5752 u63 63) u127 127),Z909,Z909⟩,⟨Z1963,(R Z6740 u68 68),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7290,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6021 u68 68),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6867 u68 68),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3428,(R Z7623 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z5279 u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1655,Z6296,Z1655,Z1655⟩,⟨Z2589,Z7048,Z2589,Z2589⟩,⟨Z3691,(R Z7799 u44 44),Z3691,Z3691⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R Z1839 u44 44),(R Z6564 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7192 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z3995 u76 76)⟩,⟨⟨(R u20 Z986 20),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1990 7),(R Z6761 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,(R Z7439 u24 24),Z3107,Z3107⟩,(R Z4582 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4731 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R Z5842 u63 63) u127 127),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2044 56),(R (R Z6808 u28 28) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3200 126),(R Z7497 u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4927 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1427 91),Z6112,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6892,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3521,(R Z7703 u24 24),Z3521,Z3521⟩⟩,⟨⟨(R u77 Z628 77),(R Z5357 u90 90),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1724,(R Z6408 u24 24),Z1724,Z1724⟩,⟨Z2645,Z7093,Z2645,Z2645⟩,Z3763⟩,⟨⟨Z804,(R (R Z5662 u63 63) u127 127),Z804,Z804⟩,⟨Z1888,(R Z6675 u44 44),Z1888,Z1888⟩,⟨(R u57 Z2941 57),(R Z7234 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4774 u76 76) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,(R Z5957 u68 68),Z1125,Z1125⟩,⟨(R Z2082 u120 120),(R (R Z6832 u24 24) u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3319,Z7544,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4990 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1546 126),Z6152,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2489,Z6939,Z2489,Z2489⟩,⟨Z3609,(R Z7741 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R Z1763 u106 106),Z6476,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2664,(R Z7130 u28 28),Z2664,Z2664⟩,Z3832⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5716 u63 63) u106 106) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,(R Z6724 u68 68),Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z7267,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4828 u76 76) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1235,(R (R Z5991 u28 28) u68 68),Z1235,Z1235⟩,⟨Z2209,(R Z6849 u68 68),Z2209,Z2209⟩,⟨Z3380,(R Z7590 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5198 u90 90) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1638,(R Z6196 u28 28),Z1638,Z1638⟩,⟨(R u121 Z2541 121),(R Z6993 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R Z7761 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z705,Z5536,Z705,Z705⟩,⟨(R Z1817 u107 107),(R (R Z6519 u24 24) u44 44),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2700,Z7158,Z2700,Z2700⟩,Z3876⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1969,(R (R Z6744 u44 44) u68 68),Z1969,Z1969⟩,⟨(R u57 Z3021 57),Z7406,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4474 u106 106)⟩⟩,⟨⟨⟨Z268,(R (R Z4866 u76 76) u106 106),Z268,Z268⟩,⟨(R u91 Z1372 91),(R Z6028 u68 68),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u77 Z2339 77),(R (R Z6874 u44 44) u68 68),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3439,(R Z7636 u24 24),Z3439,Z3439⟩⟩,⟨⟨Z493,(R (R Z5297 u63 63) u127 127),Z493,Z493⟩,⟨(R u1 Z1663 1),(R Z6311 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z7068,Z2602,Z2602⟩,⟨Z3710,Z7810,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z751 71),Z5603,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1846,Z6584,Z1846,Z1846⟩,⟨Z2838,(R Z7198 u44 44),Z2838,Z2838⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R (R Z5798 u107 107) u117 117),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u7 Z1996 7),(R (R Z6782 u24 24) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3117,(R Z7446 u28 28),Z3117,Z3117⟩,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4738 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1106,(R (R Z5852 u63 63) u127 127),Z1106,Z1106⟩,⟨Z2057,(R Z6815 u68 68),Z2057,Z2057⟩,⟨(R u126 Z3204 126),(R Z7514 u24 24),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4939 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1472 u13 13) u30 30),Z6124,(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6896,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3534,(R Z7709 u24 24),Z3534,Z3534⟩⟩,⟨⟨(R u77 Z635 77),(R (R Z5364 u90 90) u107 107),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1734,(R Z6412 u28 28),Z1734,Z1734⟩,⟨Z2649,Z7102,Z2649,Z2649⟩,Z3780⟩,⟨⟨(R Z809 u76 76),(R Z5670 u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1899,(R Z6699 u44 44),Z1899,Z1899⟩,⟨(R u57 Z2945 57),(R Z7243 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),(R Z5961 u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R (R Z6837 u24 24) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3328,(R Z7557 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z370 71),Z5010,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1579 u27 27) u63 63),Z6162,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2497,(R Z6961 u28 28),Z2497,Z2497⟩,⟨Z3615,(R Z7745 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u77 Z682 77),(R Z5397 u90 90),(R u77 Z682 77),(R u77 Z682 77)⟩,⟨Z1773,(R (R Z6494 u24 24) u28 28),Z1773,Z1773⟩,⟨(R u56 Z2672 56),(R Z7135 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3858⟩,⟨⟨(R u65 Z856 65),(R (R Z5731 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,(R Z6729 u68 68),Z1951,Z1951⟩,⟨(R u121 Z2961 121),(R Z7274 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6002 u68 68),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6857 u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3386,(R Z7594 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z452,Z5229,Z452,Z452⟩,⟨Z1643,Z6208,Z1643,Z1643⟩,⟨(R Z2556 u117 117),Z7009,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3661,(R Z7766 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5547 u106 106) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,(R Z6532 u24 24),Z1822,Z1822⟩,⟨(R (R Z2717 u84 84) u120 120),Z7164,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3881⟩,⟨⟨(R u20 Z918 20),(R Z5772 u106 106),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1974,(R Z6749 u68 68),Z1974,Z1974⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7413 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z287,Z287⟩,⟨(R u91 Z1376 91),Z6056,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2384 126),(R (R Z6878 u44 44) u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,(R Z7645 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u65 Z1692 65),(R Z6334 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z7074,Z2610,Z2610⟩,⟨Z3716,Z7822,Z3716,Z3716⟩⟩,⟨⟨Z774,(R (R (R Z5624 u63 63) u107 107) u127 127),Z774,Z774⟩,⟨Z1852,(R Z6614 u44 44),Z1852,Z1852⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7205 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R Z4030 u76 76)⟩,⟨⟨Z1038,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1038,Z1038⟩,⟨(R u71 Z2012 71),(R Z6788 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3121,Z7461,Z3121,Z3121⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4671 u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5822 u63 63) u127 127),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u71 Z2021 71),(R (R Z6796 u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7479 u44 44),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z293,(R Z4889 u76 76),Z293,Z293⟩,⟨(R u91 Z1386 91),Z6080,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2402,Z6884,Z2402,Z2402⟩,⟨Z3500,(R (R Z7691 u24 24) u28 28),Z3500,Z3500⟩⟩,⟨⟨Z548,(R (R (R Z5339 u63 63) u90 90) u127 127),Z548,Z548⟩,⟨(R u65 Z1701 65),(R Z6359 u24 24),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,Z7080,Z2620,Z2620⟩,⟨Z3739,Z7834,Z3739,Z3739⟩⟩,⟨⟨Z783,(R (R Z5642 u63 63) u127 127),Z783,Z783⟩,⟨Z1865,(R Z6639 u44 44),Z1865,Z1865⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),(R Z7217 u28 28),(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4745 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R (R Z5862 u63 63) u127 127),Z1115,Z1115⟩,⟨Z2071,(R Z6821 u68 68),Z2071,Z2071⟩,⟨(R u126 Z3209 126),(R Z7523 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4950 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u77 Z1490 77),(R Z6132 u28 28),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6906 u24 24),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3569,(R (R Z7723 u24 24) u44 44),Z3569,Z3569⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1751,Z6448,Z1751,Z1751⟩,⟨Z2657,(R Z7114 u44 44),Z2657,Z2657⟩,Z3806⟩,⟨⟨(R u1 Z823 1),(R (R Z5697 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6713 u68 68),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2950 121),(R Z7250 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4797 u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R Z5972 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2145,(R (R Z6842 u28 28) u68 68),Z2145,Z2145⟩,⟨Z3353,(R Z7581 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5041 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1606,Z6178,Z1606,Z1606⟩,⟨Z2503,Z6979,Z2503,Z2503⟩,⟨Z3620,(R Z7751 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u77 Z687 77),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u77 Z687 77),(R u77 Z687 77)⟩,⟨Z1791,(R Z6506 u24 24),Z1791,Z1791⟩,⟨(R u20 Z2681 20),(R Z7148 u44 44),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3863⟩,⟨⟨(R u20 Z879 20),(R (R Z5746 u63 63) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1957,(R (R Z6737 u24 24) u68 68),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7283 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4849 u76 76) u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z6015 u44 44) u68 68),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2295,(R Z6864 u68 68),Z2295,Z2295⟩,⟨Z3424,Z7609,Z3424,Z3424⟩⟩,⟨⟨Z461,(R (R Z5267 u63 63) u127 127),Z461,Z461⟩,⟨Z1651,Z6226,Z1651,Z1651⟩,⟨Z2584,(R Z7043 u28 28),Z2584,Z2584⟩,⟨Z3677,Z7780,Z3677,Z3677⟩⟩,⟨⟨(R u71 Z739 71),Z5564,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1831,(R (R Z6554 u28 28) u44 44),Z1831,Z1831⟩,⟨(R u126 Z2815 126),Z7170,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u20 Z973 20),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1984 7),(R Z6757 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7427,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R (R Z4554 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1082,Z1082⟩,⟨Z2030,(R Z6804 u68 68),Z2030,Z2030⟩,⟨(R u126 Z3197 126),(R Z7490 u24 24),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1391 91),Z6104,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2426 u63 63),Z6889,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3509,(R (R Z7695 u24 24) u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1713,Z6400,Z1713,Z1713⟩,⟨Z2640,Z7090,Z2640,Z2640⟩,Z3756⟩,⟨⟨Z798,(R (R Z5652 u63 63) u127 127),Z798,Z798⟩,⟨(R Z1870 u68 68),Z6664,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u57 Z2938 57),Z7224,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4768 u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1121,(R Z5911 u24 24),Z1121,Z1121⟩,⟨(R Z2079 u120 120),(R Z6827 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3306 126),(R Z7528 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4978 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1536 126),Z6142,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2486,Z6912,Z2486,Z2486⟩,⟨Z3594,(R Z7730 u24 24),Z3594,Z3594⟩⟩,⟨⟨(R (R Z673 u13 13) u30 30),(R (R Z5382 u90 90) u107 107),(R (R Z673 u13 13) u30 30),(R (R Z673 u13 13) u30 30)⟩,⟨(R Z1760 u106 106),Z6460,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,(R (R Z7124 u24 24) u44 44),Z2661,Z2661⟩,Z3829⟩,⟨⟨(R u65 Z843 65),(R Z5710 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R (R Z6720 u24 24) u68 68),Z1925,Z1925⟩,⟨(R u121 Z2954 121),Z7258,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4818 u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5986 u24 24) u68 68),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z6846 u28 28) u68 68),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3373,(R Z7586 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5056 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1633,(R Z6190 u24 24),Z1633,Z1633⟩,⟨(R u57 Z2509 57),(R (R Z6988 u24 24) u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R Z7757 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z692,(R Z5522 u106 106),Z692,Z692⟩,⟨Z1814,(R Z6514 u24 24),Z1814,Z1814⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7154 u44 44),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3873⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5754 u106 106) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1965,(R Z6741 u68 68),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7400 u24 24),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4861 u76 76) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z1368 91),(R Z6022 u68 68),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2332,(R Z6869 u68 68),Z2332,Z2332⟩,⟨Z3430,Z7625,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z5283 u107 107),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1656,Z6304,Z1656,Z1656⟩,⟨Z2596,(R Z7049 u44 44),Z2596,Z2596⟩,⟨Z3696,Z7801,Z3696,Z3696⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R Z5586 u63 63) u127 127),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R Z1843 u44 44),(R Z6568 u28 28),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2826 56),Z7194,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z3998 u76 76)⟩,⟨⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R Z5794 u107 107),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u7 Z1992 7),(R Z6762 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3114,(R (R Z7440 u24 24) u44 44),Z3114,Z3114⟩,(R (R (R Z4586 u63 63) u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4734 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5843 u117 117),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u56 Z2047 56),(R Z6811 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3201 126),Z7500,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4930,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6114,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2449 u107 107),Z6893,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3524,(R Z7705 u24 24),Z3524,Z3524⟩⟩,⟨⟨(R u77 Z629 77),(R (R Z5359 u90 90) u117 117),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1726,(R Z6409 u28 28),Z1726,Z1726⟩,⟨Z2646,(R Z7096 u24 24),Z2646,Z2646⟩,Z3775⟩,⟨⟨(R Z805 u76 76),(R Z5665 u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1893,Z6680,Z1893,Z1893⟩,⟨(R u57 Z2942 57),(R (R Z7238 u24 24) u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4777 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1126,(R Z5958 u68 68),Z1126,Z1126⟩,⟨Z2083,(R (R Z6834 u24 24) u68 68),Z2083,Z2083⟩,⟨Z3321,(R Z7548 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z364 71),(R Z4992 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,(R Z6154 u44 44),Z1553,Z1553⟩,⟨Z2491,Z6946,Z2491,Z2491⟩,⟨Z3610,(R Z7742 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u77 Z679 77),(R (R Z5393 u90 90) u117 117),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R Z1764 u106 106),Z6484,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,(R Z7132 u28 28),Z2665,Z2665⟩,Z3833⟩,⟨⟨(R u65 Z851 65),(R Z5719 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6725 u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R Z7268 u44 44),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4832 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5992 u28 28) u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u44 44),(R (R Z6852 u44 44) u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3382,(R Z7591 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5201 u90 90),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1640,Z6200,Z1640,Z1640⟩,⟨(R u121 Z2542 121),(R Z6994 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R (R Z7763 u28 28) u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),Z5540,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1818,(R Z6524 u24 24),Z1818,Z1818⟩,⟨Z2706,(R Z7159 u44 44),Z2706,Z2706⟩,Z3877⟩,⟨⟨(R Z915 u90 90),(R Z5761 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1971,(R Z6745 u68 68),Z1971,Z1971⟩,⟨(R u57 Z3032 57),(R Z7407 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨Z269,(R (R (R (R Z4867 u63 63) u76 76) u106 106) u127 127),Z269,Z269⟩,⟨(R u91 Z1373 91),Z6030,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2342,(R Z6875 u68 68),Z2342,Z2342⟩,⟨Z3454,(R (R Z7639 u24 24) u44 44),Z3454,Z3454⟩⟩,⟨⟨Z500,Z5301,Z500,Z500⟩,⟨(R u1 Z1666 1),Z6316,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,Z7069,Z2605,Z2605⟩,⟨Z3712,(R Z7813 u44 44),Z3712,Z3712⟩⟩,⟨⟨Z758,Z5606,Z758,Z758⟩,⟨Z1847,Z6592,Z1847,Z1847⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z7199,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z1023,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R (R Z6783 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3118,(R Z7448 u28 28),Z3118,Z3118⟩,(R Z4598 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4739 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z5853 u117 117),Z1108,Z1108⟩,⟨Z2058,(R Z6816 u68 68),Z2058,Z2058⟩,⟨(R u126 Z3205 126),(R Z7515 u24 24),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4940 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u77 Z1476 77),(R Z6127 u24 24),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6897 u44 44),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3563,(R Z7710 u24 24),Z3563,Z3563⟩⟩,⟨⟨(R u77 Z644 77),(R Z5365 u90 90),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1735,Z6416,Z1735,Z1735⟩,⟨Z2651,(R Z7103 u44 44),Z2651,Z2651⟩,Z3782⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5671 u63 63) u106 106) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1902,(R Z6700 u44 44),Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R (R Z7244 u24 24) u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4787 u76 76) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R Z5962 u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),(R (R Z6838 u24 24) u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3335,Z7559,Z3335,Z3335⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z5011 u63 63) u127 127),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1580 91),Z6164,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2498,Z6964,Z2498,Z2498⟩,⟨Z3616,(R Z7746 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u77 Z683 77),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1779,(R (R Z6496 u24 24) u28 28),Z1779,Z1779⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7143,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3859⟩,⟨⟨Z859,(R (R Z5737 u63 63) u127 127),Z859,Z859⟩,⟨Z1952,(R Z6731 u68 68),Z1952,Z1952⟩,⟨(R u121 Z2962 121),Z7275,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4838 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6004 u68 68),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6858 u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3388,(R Z7595 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z453,Z5233,Z453,Z453⟩,⟨Z1644,Z6212,Z1644,Z1644⟩,⟨Z2560,Z7017,Z2560,Z2560⟩,⟨Z3663,(R Z7768 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z723 7),(R Z5549 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1824,(R Z6538 u28 28),Z1824,Z1824⟩,⟨(R (R Z2718 u84 84) u120 120),Z7165,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u20 Z921 20),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1975,(R Z6750 u68 68),Z1975,Z1975⟩,⟨Z3071,Z7416,Z3071,Z3071⟩,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R (R (R Z4882 u63 63) u76 76) u127 127),Z288,Z288⟩,⟨(R u91 Z1377 91),(R Z6058 u24 24),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u126 Z2388 126),(R (R Z6879 u44 44) u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,(R Z7650 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z5312 u63 63) u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1694 65),Z6340,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z7075,Z2611,Z2611⟩,⟨Z3722,(R Z7823 u44 44),Z3722,Z3722⟩⟩,⟨⟨Z777,(R (R Z5631 u63 63) u127 127),Z777,Z777⟩,⟨Z1855,Z6624,Z1855,Z1855⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7207,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨Z1044,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2013 71),(R (R Z6789 u44 44) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3123,Z7466,Z3123,Z3123⟩,(R (R Z4646 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28186 ok28186)
