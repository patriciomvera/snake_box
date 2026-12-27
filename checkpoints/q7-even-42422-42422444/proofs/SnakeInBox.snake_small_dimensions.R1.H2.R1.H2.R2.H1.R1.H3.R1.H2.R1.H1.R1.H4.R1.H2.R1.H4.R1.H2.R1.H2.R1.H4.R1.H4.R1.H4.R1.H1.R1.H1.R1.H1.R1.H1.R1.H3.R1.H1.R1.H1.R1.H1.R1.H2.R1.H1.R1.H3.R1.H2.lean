import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s23962 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 7114276904) (lf 155659) (lf 155659)) (node (lf 7449600047) (lf 1130507970141470742) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026697) (lf 101166881767472) (lf 136903762026697) (lf 136903762026697)) (lf 3522871)) (node (node (lf 1433739) (lf 125356808634426) (lf 1433739) (lf 1433739)) (node (lf 105015911276699) (lf 1130514569895690302) (lf 105015911276699) (lf 105015911276699)) (lf 15504007363) (lf 3359083)) (node (node (lf 837756402512576650) (lf 900819986804178998) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377182403) (lf 8191120057635816423436) (lf 125908377182403) (lf 125908377182403)) (lf 1941733) (lf 102263910252602)) (node (node (lf 125355869642884) (lf 8412724213885960978504) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 7969876227838769135638) (lf 6375989319) (lf 6375989319)) (lf 136905708437688) (lf 85769021243420))) (node (node (node (lf 873787397950750852) (lf 11543461932) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11215908654132681310224) (lf 1130525562596212762) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321755) (lf 1071965575314260038) (lf 6510321755) (lf 6510321755)) (lf 3211591)) (node (node (lf 1204243) (lf 125357748158536) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 134705073422430) (lf 35738356244535) (lf 35738356244535)) (lf 1892455) (lf 3424633)) (node (node (lf 1302559) (lf 8486511180285328752694) (lf 1302559) (lf 1302559)) (node (lf 127007083520195) (lf 891789699013197836) (lf 127007083520195) (lf 127007083520195)) (lf 958563) (lf 954848888546983964)) (node (node (lf 57727649128485) (lf 1117009263874359380) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107619411) (lf 101166075904032) (lf 6107619411) (lf 6107619411)) (lf 7986733119) (lf 12214255656))) (node (node (node (lf 13422952580) (lf 954857686116761644) (lf 13422952580) (lf 13422952580)) (node (lf 11437512784544503578662) (lf 138004682096672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338139) (lf 972888577166475338) (lf 6510338139) (lf 6510338139)) (lf 3490133)) (node (node (lf 116558232961156) (lf 16643981398) (lf 116558232961156) (lf 116558232961156)) (node (lf 864796144299262110) (lf 7969660049559096819724) (lf 864796144299262110) (lf 864796144299262110)) (lf 1108016365720846502) (lf 3408255)) (node (node (lf 14966841503) (lf 1008908577555562554) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 7969732111551181389844) (lf 13490512069) (lf 13490512069)) (lf 2056403) (lf 125354795368476)) (node (node (lf 1417261) (lf 136347495776346) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 101166076264484) (lf 52232775721031) (lf 52232775721031)) (lf 3227927) (lf 1008906378532012072))) (node (node (node (lf 95118293082253) (lf 102266795671606) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653868811560468630) (lf 1130514568553513002) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332287299617) (lf 3440993)) (node (node (lf 5972959253) (lf 7379535399074901999670) (lf 5972959253) (lf 5972959253)) (node (lf 13356277955) (lf 738667307118886924) (lf 13356277955) (lf 13356277955)) (lf 13282196222757367775272) (lf 13422362635)) (node (node (lf 12013838499) (lf 1008911876090445888) (lf 12013838499) (lf 12013838499)) (node (lf 6241738765) (lf 81370840432660) (lf 6241738765) (lf 6241738765)) (lf 8121147447) (lf 7822320292945868685340)) (node (node (lf 6936768500368374268044) (lf 1130507969470382092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510288983) (lf 101166210678822) (lf 6510288983) (lf 6510288983)) (lf 3309863) (lf 109956934729768)))) (node (node (node (node (lf 548883) (lf 1117015860944044072) (lf 548883) (lf 548883)) (node (lf 16040468655) (lf 1130522263792844822) (lf 16040468655) (lf 16040468655)) (node (lf 136354006204616) (lf 909831590682116158) (lf 136354006204616) (lf 136354006204616)) (lf 3473723)) (node (node (lf 1695919) (lf 116561118134336) (lf 1695919) (lf 1695919)) (node (lf 9224227824150620029082) (lf 138001460822078) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 57731139018789) (lf 3244399)) (node (node (lf 15944730714125) (lf 900819988146356278) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 855785093665898508) (lf 125908377182341) (lf 125908377182341)) (lf 7449960551) (lf 105558888153099)) (node (node (lf 88859811120685952419553286) (lf 1026937269984608340) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972619) (lf 8191264178321450680342) (lf 14966972619) (lf 14966972619)) (lf 893021) (lf 1008892085552283676))) (node (node (node (lf 1613957) (lf 11543593004) (lf 1613957) (lf 1613957)) (node (lf 11879686289) (lf 137999715434528) (lf 11879686289) (lf 11879686289)) (node (lf 6510321749) (lf 118759604551760) (lf 6510321749) (lf 6510321749)) (lf 3342663)) (node (node (lf 10403111059) (lf 14227783764) (lf 10403111059) (lf 10403111059)) (node (lf 4228341815) (lf 5682263784414951669772) (lf 4228341815) (lf 4228341815)) (lf 56631493189671) (lf 3539321)) (node (node (lf 6375612447) (lf 7822284280641524072506) (lf 6375612447) (lf 6375612447)) (node (lf 126457260597442) (lf 909804097522712588) (lf 126457260597442) (lf 126457260597442)) (lf 811091) (lf 1035913683047612444)) (node (node (lf 58827831877675) (lf 7114276950) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726248130400632900) (lf 107764488110112) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 210014640521278) (lf 14227767336))) (node (node (node (lf 13422952580) (lf 1008900880974168108) (lf 13422952580) (lf 13422952580)) (node (lf 105015777091735) (lf 1130514568150859812) (lf 105015777091735) (lf 105015777091735)) (lf 6376087639) (lf 3424599)) (node (node (lf 3691241495) (lf 868442) (lf 3691241495) (lf 3691241495)) (node (lf 35738356162593) (lf 6124994649384040972300) (lf 35738356162593) (lf 35738356162593)) (lf 9076870067985174806694) (lf 3539327)) (node (node (lf 6509830173) (lf 9150593969139103825978) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 101165002522644) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 7379517370382741323804)) (node (node (lf 26941055082509) (lf 1117018059967381604) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 8191264186018032074788) (lf 52232641372183) (lf 52232641372183)) (lf 3490073) (lf 900822184887795752))) (node (node (node (lf 774698310208405636) (lf 12214517814) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16644513974) (lf 1130534359763107882) (lf 16644513974) (lf 16644513974)) (lf 123709958095064) (lf 3375461)) (node (node (lf 1269787) (lf 8264979114614571089974) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 972854491231813644) (lf 13624729795) (lf 13624729795)) (lf 58830516477995) (lf 15033524320)) (node (node (lf 15235080355) (lf 8486511185782886891584) (lf 15235080355) (lf 15235080355)) (node (lf 6241787917) (lf 972859988789952534) (lf 6241787917) (lf 6241787917)) (lf 7986798679) (lf 8412616103305648078876)) (node (node (lf 8707709974640019669132) (lf 1130534357749841932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332425) (lf 8781650069469870669862) (lf 53332287332425) (lf 53332287332425)) (lf 3424553) (lf 1035937872303685672)))) (node (node (node (node (lf 1335429) (lf 1117019159478976552) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 1130493676758532122) (lf 12819226791) (lf 12819226791)) (node (lf 52232909905995) (lf 104465953521726) (lf 52232909905995) (lf 52232909905995)) (lf 3350935)) (node (node (lf 3288473613) (lf 125357211287616) (lf 3288473613) (lf 3288473613)) (node (lf 12953559227) (lf 1130525565549002822) (lf 12953559227) (lf 12953559227)) (lf 107598678076773038304034852) (lf 3482023)) (node (node (lf 121506572230805) (lf 8412670160794827784246) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 972878683977744396) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131407076245678) (lf 125351037190155)) (node (node (lf 100067236438178) (lf 1008922871206723668) (lf 100067236438178) (lf 100067236438178)) (node (lf 16040845519) (lf 738675003700281370) (lf 16040845519) (lf 16040845519)) (lf 2056381) (lf 11543085096))) (node (node (node (lf 11074183301) (lf 8412535047308448284716) (lf 11074183301) (lf 11074183301)) (node (lf 3959873587) (lf 138001997414432) (lf 3959873587) (lf 3959873587)) (node (lf 6241820701) (lf 118759604682840) (lf 6241820701) (lf 6241820701)) (lf 3178833)) (node (node (lf 14161240211) (lf 126458065109076) (lf 14161240211) (lf 14161240211)) (node (lf 106115691405487) (lf 6272559594774731063308) (lf 106115691405487) (lf 106115691405487)) (lf 108203214782563847118798886) (lf 3391869)) (node (node (lf 4228112407) (lf 8486367067296275890234) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 7969669061156398088212) (lf 44535120453701) (lf 44535120453701)) (lf 2056437) (lf 100066027552796)) (node (node (lf 90068884532267569981440010) (lf 1117015860944044118) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307530389) (lf 12348882976) (lf 119311307530389) (lf 119311307530389)) (lf 3547567) (lf 15301640232))) (node (node (node (lf 614411) (lf 8412724198492798189612) (lf 614411) (lf 614411)) (node (lf 100617327796375) (lf 1130507971215212582) (lf 100617327796375) (lf 100617327796375)) (lf 15034212510) (lf 3440987)) (node (node (lf 100066162565266) (lf 15033253984) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691389105) (lf 6051225687487578062860) (lf 106115691389105) (lf 106115691389105)) (lf 66527500755017) (lf 102258474024967)) (node (node (lf 1335331) (lf 8412616123096857378880) (lf 1335331) (lf 1335331)) (node (lf 13826089098) (lf 7453367392674450538516) (lf 13826089098) (lf 13826089098)) (lf 958549) (lf 837755298638151708)) (node (node (lf 97318390292645) (lf 1103463281961631756) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215052822) (lf 828759099599880230) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277083) (lf 1035930175722176552))) (node (node (node (lf 647199) (lf 12214681654) (lf 647199) (lf 647199)) (node (lf 34638576115755) (lf 16845832272) (lf 34638576115755) (lf 34638576115755)) (lf 15101296856) (lf 3506533)) (node (node (lf 85232590957989897410068490) (lf 9150422830154240180278) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 828753600296828940) (lf 15235375299) (lf 15235375299)) (lf 13355938164155175485482) (lf 868363)) (node (node (lf 1351717) (lf 1116998268758081600) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 7231871356900223533078) (lf 1695823) (lf 1695823)) (lf 16712130743) (lf 8265096193911231774748)) (node (node (lf 3288719399) (lf 1130496974890811412) (lf 3288719399) (lf 3288719399)) (node (lf 5973385289) (lf 855777393057972266) (lf 5973385289) (lf 5973385289)) (lf 3457325) (lf 1035944469373550632)))) (node (node (node (node (lf 1597579) (lf 105564659515436) (lf 1597579) (lf 1597579)) (node (lf 35737416605737) (lf 1130507970409906202) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765570287955625000986) (lf 999906881764573252) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3506497)) (node (node (lf 5436219409) (lf 116561655005256) (lf 5436219409) (lf 5436219409)) (node (lf 12953559197) (lf 1130525565817438282) (lf 12953559197) (lf 12953559197)) (lf 1099008066820260004) (lf 3506547)) (node (node (lf 990895282651873428) (lf 100061598629942) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98530627489893313900199942) (lf 7453367388276404027404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15973843120) (lf 10469310492)) (node (node (lf 1035927981531652258) (lf 8486511196778003169364) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12396644407632502259728) (lf 7453250302382673575962) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1941725) (lf 1008900880973791272))) (node (node (node (lf 319495) (lf 900814489246040108) (lf 319495) (lf 319495)) (node (lf 12550824099) (lf 122053643190304) (lf 12550824099) (lf 12550824099)) (node (lf 14832803997) (lf 7969885260326791331908) (lf 14832803997) (lf 14832803997)) (lf 3375445)) (node (node (lf 117108525670547) (lf 15033172054) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911309471) (lf 7231790286609372577804) (lf 105015911309471) (lf 105015911309471)) (lf 135805726941383) (lf 3506557)) (node (node (lf 12819095707) (lf 102260621885498) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 738671705165398036) (lf 48933703852101) (lf 48933703852101)) (lf 2023651) (lf 116558702215196)) (node (node (lf 783720904639398026) (lf 136347495776342) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406036) (lf 828755800930730020) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244303) (lf 837769590141796392))) (node (node (node (lf 1663115) (lf 1026915280154820652) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925158) (lf 1130525563401519142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3211615)) (node (node (lf 100066162565266) (lf 136354743648356) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115490054320) (lf 7453178237092054122508) (lf 106115490054320) (lf 106115490054320)) (lf 66527500738601) (lf 1008900880973791243)) (node (node (lf 3422871587) (lf 9150539929242110165056) (lf 3422871587) (lf 3422871587)) (node (lf 5436432397) (lf 7969885233938512265236) (lf 5436432397) (lf 5436432397)) (lf 2023543) (lf 8265006121918684200988)) (node (node (lf 95119232770189) (lf 137998104789004) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 909828290939273254) (lf 66526426882133) (lf 66526426882133)) (lf 3162407) (lf 1008911876090232872))) (node (node (node (lf 1302673) (lf 116560715481146) (lf 1302673) (lf 1302673)) (node (lf 1414164371814629402) (lf 16443179112) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 7181492323) (lf 3424615)) (node (node (lf 102815008776339) (lf 8265006136212335362102) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042054213) (lf 7010528436916257636364) (lf 55531042054213) (lf 55531042054213)) (lf 7315742765) (lf 837769595577647158)) (node (node (lf 94569074278532) (lf 1008916274136924232) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 101165136740374) (lf 7449747535) (lf 7449747535)) (lf 1693419988264583272) (lf 85767947468828)) (node (node (lf 4228243499) (lf 137998642249748) (lf 4228243499) (lf 4228243499)) (node (lf 8120967257) (lf 855785096081817648) (lf 8120967257) (lf 8120967257)) (lf 3309873) (lf 125351037157416))))) (node (node (node (node (node (lf 286731) (lf 136347495645224) (lf 286731) (lf 286731)) (node (lf 11879702699) (lf 1130512368188047382) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930377) (lf 891809490222497840) (lf 136904298930377) (lf 136904298930377)) (lf 3359035)) (node (node (lf 1695883) (lf 12483117114) (lf 1695883) (lf 1695883)) (node (lf 105015911211163) (lf 138001460625470) (lf 105015911211163) (lf 105015911211163)) (lf 15504007331) (lf 3391851)) (node (node (lf 1286173) (lf 900819987072614454) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 8781415867995595816972) (lf 125908377215173) (lf 125908377215173)) (lf 1941677) (lf 1008908577555300359)) (node (node (lf 56628540153895) (lf 9150593976835685220424) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 7969885235038023893014) (lf 7449731143) (lf 7449731143)) (lf 1121531563521802424) (lf 1116978477548650524))) (node (node (node (lf 1155205) (lf 123156845821996) (lf 1155205) (lf 1155205)) (node (lf 11879702701) (lf 134700510019610) (lf 11879702701) (lf 11879702701)) (node (lf 6241869909) (lf 111063023091786) (lf 6241869909) (lf 6241869909)) (lf 3227975)) (node (node (lf 1812127763) (lf 126457259802696) (lf 1812127763) (lf 1812127763)) (node (lf 4362592315) (lf 138003608305758) (lf 4362592315) (lf 4362592315)) (lf 61029942616135) (lf 3449251)) (node (node (lf 2214846491) (lf 1026920777712959542) (lf 2214846491) (lf 2214846491)) (node (lf 127007486189767) (lf 909804095912099852) (lf 127007486189767) (lf 127007486189767)) (lf 958547) (lf 85767678656540)) (node (node (lf 1333122667058085924) (lf 123151745499222) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 14295916739) (lf 101166210138144) (lf 14295916739) (lf 14295916739)) (lf 7449862207) (lf 12482723880))) (node (node (node (lf 13422952580) (lf 94564040491052) (lf 13422952580) (lf 13422952580)) (node (lf 11437512784544503578646) (lf 1130496975964553252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338135) (lf 118754235842640) (lf 6510338135) (lf 6510338135)) (lf 3539285)) (node (node (lf 116558702747780) (lf 15033172058) (lf 116558702747780) (lf 116558702747780)) (node (lf 864796144030826654) (lf 8191020978444014092300) (lf 864796144030826654) (lf 864796144030826654)) (lf 1071983720075411622) (lf 3441023)) (node (node (lf 999903581552459926) (lf 1026922976333479994) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564270279) (lf 828753600833699860) (lf 14564270279) (lf 14564270279)) (lf 2056371) (lf 126454307012636)) (node (node (lf 26941055131685) (lf 8486529217773582450784) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 999900283352629284) (lf 52232775720983) (lf 52232775720983)) (lf 3277079) (lf 1026920777309929512))) (node (node (node (lf 95118293049477) (lf 105565330604086) (lf 95118293049477) (lf 95118293049477)) (node (lf 136902151184567) (lf 138000118448170) (lf 136902151184567) (lf 136902151184567)) (lf 12986944728738600517712) (lf 3490145)) (node (node (lf 1261056276323024916) (lf 7822257256844736544822) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 13624713411) (lf 765688905285763084) (lf 13624713411) (lf 13624713411)) (lf 59930564976683) (lf 14227767307)) (node (node (lf 15235063971) (lf 1026926274868363328) (lf 15235063971) (lf 15235063971)) (node (lf 7315480589) (lf 972858890352525332) (lf 7315480589) (lf 7315480589)) (lf 974951) (lf 900805693153017884)) (node (node (lf 8707709976289488486564) (lf 137998105182220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882121) (lf 1071957877524906022) (lf 66526426882121) (lf 66526426882121)) (lf 3326247) (lf 109957203165224)))) (node (node (node (node (lf 548899) (lf 1035953265466703912) (lf 548899) (lf 548899)) (node (lf 11745452199) (lf 1130525562327777302) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007624) (lf 104465953325118) (lf 136354476007624) (lf 136354476007624)) (lf 3244351)) (node (node (lf 927837191354318986) (lf 12885606464) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9224227824150619963546) (lf 1130514570298343492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 107598678076773038304280644) (lf 3285391)) (node (node (lf 18143888187405) (lf 9150485880549023481910) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276696404162) (lf 882806691430170636) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 13503516619794991923246) (lf 116554004594699)) (node (node (lf 88859811120685952352403462) (lf 1035944469373567060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 8191327228716233981974) (lf 16040714443) (lf 16040714443)) (lf 208914994790492) (lf 9150593952646429409308))) (node (node (node (lf 10000375941) (lf 136350985551916) (lf 10000375941) (lf 10000375941)) (node (lf 12953460881) (lf 138000118136864) (lf 12953460881) (lf 12953460881)) (node (lf 794717) (lf 122058139484240) (lf 794717) (lf 794717)) (lf 3342667)) (node (node (lf 12013723795) (lf 14227816532) (lf 12013723795) (lf 12013723795)) (node (lf 4228341807) (lf 666609712812425228) (lf 4228341807) (lf 4228341807)) (lf 61029808136231) (lf 3187075)) (node (node (lf 2080595991) (lf 864793389076840506) (lf 2080595991) (lf 2080595991)) (node (lf 126457663258823) (lf 8781559983183671934988) (lf 126457663258823) (lf 126457663258823)) (lf 811059) (lf 85769020833820)) (node (node (lf 58827831894059) (lf 136347495645270) (lf 58827831894059) (lf 58827831894059)) (node (lf 102762974726248130400632852) (lf 12348686368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3318163) (lf 704552))) (node (node (node (lf 106507) (lf 1026915279752085548) (lf 106507) (lf 106507)) (node (lf 135802505339063) (lf 137999715794980) (lf 135802505339063) (lf 135802505339063)) (lf 105784551419033653416149022) (lf 3490135)) (node (node (lf 5838921751) (lf 16643981402) (lf 5838921751) (lf 5838921751)) (node (lf 175926223028272) (lf 6272568601973985820684) (lf 175926223028272) (lf 175926223028272)) (lf 66527500755045) (lf 102263909990407)) (node (node (lf 53330676293661) (lf 8486529196882861523002) (lf 53330676293661) (lf 53330676293661)) (node (lf 7181393995) (lf 972878684514615316) (lf 7181393995) (lf 7181393995)) (lf 9224480056518695862450) (lf 7822239228152575868956)) (node (node (lf 11068532859376786292772) (lf 137999045009434) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 65426780905495) (lf 909817291662245924) (lf 65426780905495) (lf 65426780905495)) (lf 3522841) (lf 102260353220648))) (node (node (node (lf 774704907278172292) (lf 12214550582) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 136352328261814) (lf 138001461477438) (lf 136352328261814) (lf 136352328261814)) (lf 123709958095064) (lf 3391845)) (node (node (lf 50031738724379) (lf 8412553067204515938358) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 828752500785184780) (lf 14161600707) (lf 14161600707)) (lf 13355938164705535475786) (lf 15301640203)) (node (node (lf 12013887651) (lf 9150593972437638709312) (lf 12013887651) (lf 12013887651)) (node (lf 12249124504285802479684) (lf 828752501456273430) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 7986798647) (lf 9150485866255372320796)) (node (node (lf 8707709976289488437388) (lf 1130488178797658132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769429) (lf 828759099868315690) (lf 66526963769429) (lf 66526963769429)) (lf 3195179) (lf 116554004594728)))) (node (node (node (node (lf 1597573) (lf 136347495776296) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 1130494776270176282) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 909834889216999492) (lf 52232909840411) (lf 52232909840411)) (lf 3375425)) (node (node (lf 5435957261) (lf 126456722931776) (lf 5435957261) (lf 5435957261)) (node (lf 12685107373) (lf 1130534361642156102) (lf 12685107373) (lf 12685107373)) (lf 125909316706469) (lf 3359091)) (node (node (lf 121506572230797) (lf 8486457137089800208438) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276696404100) (lf 999900281742016524) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040960177) (lf 7114276875)) (node (node (lf 126455515504802) (lf 116555346821204) (lf 126455515504802) (lf 126455515504802)) (node (lf 1071978770998051014) (lf 101165404782618) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2007277) (lf 819749693805658152))) (node (node (node (lf 13221666949) (lf 837764094731173932) (lf 13221666949) (lf 13221666949)) (node (lf 12550856883) (lf 138002265882656) (lf 12550856883) (lf 12550856883)) (node (lf 761885) (lf 122058139566174) (lf 761885) (lf 761885)) (lf 3244369)) (node (node (lf 7748434236364146507923) (lf 14227947604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691405471) (lf 6493920523659648335884) (lf 106115691405471) (lf 106115691405471)) (lf 131407143526599) (lf 3416479)) (node (node (lf 6375596055) (lf 9150449853951027707962) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 6051225691885624573972) (lf 57729259987013) (lf 57729259987013)) (lf 2007267) (lf 102265050841116)) (node (node (lf 102816082665643) (lf 1035953265466703958) (lf 102816082665643) (lf 102816082665643)) (node (lf 117112149942421) (lf 999910174259494944) (lf 117112149942421) (lf 117112149942421)) (lf 3383707) (lf 15435874344))) (node (node (node (lf 1155211) (lf 8486511174787770613804) (lf 1155211) (lf 1155211)) (node (lf 105015642742935) (lf 1130512369261789222) (lf 105015642742935) (lf 105015642742935)) (lf 123160269275294) (lf 3473755)) (node (node (lf 10604437650) (lf 136354475212896) (lf 10604437650) (lf 10604437650)) (node (lf 106115557171377) (lf 6272586616372495335436) (lf 106115557171377) (lf 106115557171377)) (lf 66527500754985) (lf 123151745089547)) (node (node (lf 2617548835) (lf 9150485886046581620800) (lf 2617548835) (lf 2617548835)) (node (lf 13624688778) (lf 882786896194338836) (lf 13624688778) (lf 13624688778)) (lf 2040053) (lf 837755299711893532)) (node (node (lf 97318390292621) (lf 1130484879725854732) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 855785095410728998) (lf 1777753) (lf 1777753)) (lf 3293467) (lf 102261695397928))) (node (node (node (lf 647215) (lf 136351656640566) (lf 647215) (lf 647215)) (node (lf 34638576050203) (lf 134704671424600) (lf 34638576050203) (lf 34638576050203)) (lf 1859683) (lf 3539301)) (node (node (lf 87421711769747) (lf 7379562420672666271798) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 7453232280287582666764) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 1138794)) (node (node (lf 55528357437477) (lf 954873077937373256) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465227) (lf 747680006884605974) (lf 5436465227) (lf 5436465227)) (lf 16577781943) (lf 8412670146501176623132)) (node (node (lf 4228259887) (lf 134702523645972) (lf 4228259887) (lf 4228259887)) (node (lf 8120901717) (lf 8781505956480817807402) (lf 8120901717) (lf 8120901717)) (lf 3522861) (lf 116555346772008)))) (node (node (node (node (lf 1335443) (lf 109962706092076) (lf 1335443) (lf 1335443)) (node (lf 91880723694654925561987088) (lf 1130512368456482842) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12765570287955624935450) (lf 107764488405060) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3522881)) (node (node (lf 1187981) (lf 13422477384) (lf 1187981) (lf 1187981)) (node (lf 12684992669) (lf 138002266128458) (lf 12684992669) (lf 12684992669)) (lf 1099004218327990436) (lf 3252619)) (node (node (lf 990895282651873420) (lf 1026920777310191670) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217785703672605851654) (lf 7453376395475658784780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1949872) (lf 819740897712603164)) (node (node (lf 26940786663461) (lf 9150593983432754987092) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 882806692369694746) (lf 1728595) (lf 1728595)) (lf 1941693) (lf 1026915279751708712))) (node (node (node (lf 581639) (lf 900814490588217388) (lf 581639) (lf 581639)) (node (lf 12550824083) (lf 138003608223776) (lf 12550824083) (lf 12550824083)) (node (lf 123160135106716) (lf 972886378143219782) (lf 123160135106716) (lf 123160135106716)) (lf 3391829)) (node (node (lf 117108525670533) (lf 15301640278) (lf 117108525670533) (lf 117108525670533)) (node (lf 7084410014100092207262) (lf 7305577262904345001996) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 135805726941351) (lf 3539325)) (node (node (lf 14966579355) (lf 1008908577555529786) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 101165002129428) (lf 57729796874309) (lf 57729796874309)) (lf 2023635) (lf 10469687324)) (node (node (lf 837765199746654346) (lf 1026943867054456922) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 9002984002601856041108) (lf 828759099465662500) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260687) (lf 864791188308672552))) (node (node (node (lf 1155085) (lf 9150611975841031946284) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 1130507971483648042) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332690051105) (lf 3318163)) (node (node (lf 2214780949) (lf 15435907174) (lf 2214780949) (lf 2214780949)) (node (lf 1597507) (lf 7969687071156861091852) (lf 1597507) (lf 1597507)) (lf 57731139051561) (lf 12214255627)) (node (node (lf 6644097059) (lf 1008911876090413120) (lf 6644097059) (lf 6644097059)) (node (lf 6241738821) (lf 891794097059708948) (lf 6241738821) (lf 6241738821)) (lf 991351) (lf 8412580074508629049372)) (node (node (lf 130303739125901) (lf 1130494775330652172) (lf 130303739125901) (lf 130303739125901)) (node (lf 5973401685) (lf 101166210482214) (lf 5973401685) (lf 5973401685)) (lf 3211559) (lf 1026926274868150312))) (node (node (node (lf 1433745) (lf 12482953274) (lf 1433745) (lf 1433745)) (node (lf 1414164371814563866) (lf 16845832296) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15504023779) (lf 3457383)) (node (node (lf 711654513434574986) (lf 8412580088802280210486) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6778691653) (lf 7305676342096147333132) (lf 6778691653) (lf 6778691653)) (lf 893029) (lf 100064886997046)) (node (node (lf 125355869642914) (lf 1026930672914841672) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 972878684648833046) (lf 5302214727) (lf 5302214727)) (lf 1693419988264583256) (lf 1008892084881113116)) (node (node (lf 7449468971) (lf 1130488178931875862) (lf 7449468971) (lf 7449468971)) (node (lf 8120901705) (lf 891813893100847152) (lf 8120901705) (lf 8120901705)) (lf 3326257) (lf 126450683002920))))) (node (node (node (node (node (lf 548875) (lf 1026943867054456872) (lf 548875) (lf 548875)) (node (lf 11879702695) (lf 1130514567211335702) (lf 11879702695) (lf 11879702695)) (node (lf 123159866671304) (lf 882809992917844030) (lf 123159866671304) (lf 123159866671304)) (lf 3391803)) (node (node (lf 1433759) (lf 136351925076026) (lf 1433759) (lf 1433759)) (node (lf 102816351084699) (lf 1130522266477199422) (lf 102816351084699) (lf 102816351084699)) (lf 1876069) (lf 3441003)) (node (node (lf 18143888236565) (lf 8265042165009354391606) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 828759097855049740) (lf 117111478853765) (lf 117111478853765)) (lf 15906676909) (lf 1026922976333217799)) (node (node (lf 88858040197222780681601030) (lf 8486529204579442917448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 891795196571336726) (lf 7449862223) (lf 7449862223)) (lf 136905573990584) (lf 8412724189696705167388))) (node (node (node (lf 1220741) (lf 125355869110316) (lf 1220741) (lf 1220741)) (node (lf 12953460911) (lf 137999044902938) (lf 12953460911) (lf 12953460911)) (node (lf 761947) (lf 972888582535184458) (lf 761947) (lf 761947)) (lf 3260743)) (node (node (lf 10134659219) (lf 13422641224) (lf 10134659219) (lf 10134659219)) (node (lf 4362592311) (lf 1130534363252768862) (lf 4362592311) (lf 4362592311)) (lf 61029942616103) (lf 3473785)) (node (node (lf 2214846487) (lf 1035927976967716918) (lf 2214846487) (lf 2214846487)) (node (lf 113263121064130) (lf 7969903243938975268876) (lf 113263121064130) (lf 113263121064130)) (lf 974947) (lf 1008892084880736284)) (node (node (lf 1333122667527872548) (lf 125351037190230) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 14295916691) (lf 101166881308704) (lf 14295916691) (lf 14295916691)) (lf 210014640652382) (lf 12885426216))) (node (node (node (lf 1638532) (lf 1026915279752052780) (lf 1638532) (lf 1638532)) (node (lf 101717107957927) (lf 1130507971080994852) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690001951) (lf 1071978764487688286) (lf 53332690001951) (lf 53332690001951)) (lf 3359063)) (node (node (lf 1237015) (lf 15301640282) (lf 1237015) (lf 1237015)) (node (lf 860289795624386718) (lf 666609717644263436) (lf 860289795624386718) (lf 860289795624386718)) (lf 1108012517094375590) (lf 3473791)) (node (node (lf 4362346527) (lf 102261695660090) (lf 4362346527) (lf 4362346527)) (node (lf 14564270277) (lf 882806691967041556) (lf 14564270277) (lf 14564270277)) (lf 1859795) (lf 10469851164)) (node (node (lf 26941055131661) (lf 1035951066711900256) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 101166076461092) (lf 48934106488855) (lf 48934106488855)) (lf 3326231) (lf 1035927976698888232))) (node (node (node (lf 6346382602072256233604) (lf 109963377180726) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12886417590) (lf 1130525563669954602) (lf 12886417590) (lf 12886417590)) (lf 12986944728738600517664) (lf 3514795)) (node (node (lf 153937533648916) (lf 837769592020877366) (lf 153937533648916) (lf 153937533648916)) (node (lf 14161584323) (lf 101164465258508) (lf 14161584323) (lf 14161584323)) (lf 61030076801099) (lf 704523)) (node (node (lf 11476983971) (lf 105560230543424) (lf 11476983971) (lf 11476983971)) (node (lf 7315529797) (lf 828747003898052630) (lf 7315529797) (lf 7315529797)) (lf 974935) (lf 900805693421453340)) (node (node (lf 8707655931444491223180) (lf 999876090942701580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973401673) (lf 8191246172719034187814) (lf 5973401673) (lf 5973401673)) (lf 3375401) (lf 1008916274136809512)))) (node (node (node (node (lf 1138821) (lf 125351439925288) (lf 1138821) (lf 1138821)) (node (lf 12819226795) (lf 134700241584150) (lf 12819226795) (lf 12819226795)) (node (lf 52233044189259) (lf 972881985465417790) (lf 52233044189259) (lf 52233044189259)) (lf 3277119)) (node (node (lf 1187857) (lf 12885639232) (lf 1187857) (lf 1187857)) (node (lf 9224218816401005428890) (lf 1130514570432561222) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 107598678076773038304280612) (lf 3309935)) (node (node (lf 10478164982626875817996) (lf 954863182332723254) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 954873085387358340) (lf 909828289194442764) (lf 954873085387358340) (lf 954873085387358340)) (lf 16040911055) (lf 123151745466379)) (node (node (lf 127005875298467) (lf 116555346788436) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972615) (lf 972859989864153110) (lf 14966972615) (lf 14966972615)) (lf 2056429) (lf 8486529180390187106332))) (node (node (node (lf 11074117765) (lf 7379517379178834346028) (lf 11074117765) (lf 11074117765)) (node (lf 864788446912544912) (lf 16845832224) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321693) (lf 12348883024) (lf 6510321693) (lf 6510321693)) (lf 3457357)) (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (node (lf 96111964126363120197550110) (lf 6051198665889813790732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 65427854647335) (lf 3219847)) (node (node (lf 4228112411) (lf 8265006138411358617658) (lf 4228112411) (lf 4228112411)) (node (lf 126457663250626) (lf 972854492306014220) (lf 126457663250626) (lf 126457663250626)) (lf 13651122103079349665842) (lf 1116978477548240924)) (node (node (lf 90067113590792198824411146) (lf 1026943867054456918) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726248130400518164) (lf 118759604551712) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3449251) (lf 737320))) (node (node (node (lf 221195) (lf 1035922479141044268) (lf 221195) (lf 221195)) (node (lf 101717107859607) (lf 1130525563267301412) (lf 101717107859607) (lf 101717107859607)) (lf 15034212558) (lf 3359067)) (node (node (lf 84023517546408279781031942) (lf 125359358771296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028256) (lf 7453160222693544607756) (lf 175926223028256) (lf 175926223028256)) (lf 57731273498697) (lf 10469212171)) (node (node (lf 4362346513) (lf 900825484362317888) (lf 4362346513) (lf 4362346513)) (node (lf 58829979607107) (lf 101165002719252) (lf 58829979607107) (lf 58829979607107)) (lf 991349) (lf 8264961085922410414108)) (node (node (lf 11068532859376786292748) (lf 138003608412254) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 103367511432038939215151174) (lf 972867686445547556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195163) (lf 102260621656104))) (node (node (node (lf 385035) (lf 123157516910646) (lf 385035) (lf 385035)) (node (lf 16644571321) (lf 134703329247300) (lf 16644571321) (lf 16644571321)) (lf 15101313244) (lf 3424613)) (node (node (lf 85231410240267290920763402) (lf 8486340043499488362550) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 7453223273088327909388) (lf 15235342531) (lf 15235342531)) (lf 13355938164705535475754) (lf 15435874315)) (node (node (lf 15235113123) (lf 8486529200181396406336) (lf 15235113123) (lf 15235113123)) (node (lf 12249124504285399777292) (lf 738672809240461334) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 7986667575) (lf 954848888681562140)) (node (node (lf 1433647) (lf 137998641659924) (lf 1433647) (lf 1433647)) (node (lf 6510288981) (lf 999900283755282474) (lf 6510288981) (lf 6510288981)) (lf 3326251) (lf 1008922871206674472)))) (node (node (node (node (lf 1204363) (lf 100067101294636) (lf 1204363) (lf 1204363)) (node (lf 16040583343) (lf 1130496975293464602) (lf 16040583343) (lf 16040583343)) (node (lf 50033349713947) (lf 107764488208452) (lf 50033349713947) (lf 50033349713947)) (lf 3408193)) (node (node (lf 3288604689) (lf 12885770304) (lf 3288604689) (lf 3288604689)) (node (lf 12685107357) (lf 138002265931850) (lf 12685107357) (lf 12685107357)) (lf 130307497435301) (lf 3391859)) (node (node (lf 846763051944411276) (lf 954863183674900534) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 101164465848332) (lf 1630279) (lf 1630279)) (lf 1949932) (lf 123152416636939)) (node (node (lf 126456052375714) (lf 1117009263874228308) (lf 126456052375714) (lf 126456052375714)) (node (lf 53331750412361) (lf 972862187813208090) (lf 53331750412361) (lf 53331750412361)) (lf 2007261) (lf 837764092583575592))) (node (node (node (lf 13221798021) (lf 8412553061706957799468) (lf 13221798021) (lf 13221798021)) (node (lf 12282388643) (lf 7852392480) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 1071978769453793374) (lf 15101305045) (lf 15101305045)) (lf 3293521)) (node (node (lf 1220629) (lf 136353669906516) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 828743704692031500) (lf 106115691372703) (lf 106115691372703)) (lf 131407143526567) (lf 3441021)) (node (node (lf 6375858207) (lf 900822187169611834) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 828747003763834900) (lf 48933703852103) (lf 48933703852103)) (lf 2007219) (lf 105563585773596)) (node (node (lf 102815948431523) (lf 125351439925334) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510599237829) (lf 999917870841004064) (lf 121510599237829) (lf 121510599237829)) (lf 3162383) (lf 868392))) (node (node (node (lf 1269899) (lf 1008900881645305900) (lf 1269899) (lf 1269899)) (node (lf 135801968320663) (lf 1130514568285077542) (lf 135801968320663) (lf 135801968320663)) (lf 123160269275294) (lf 3490139)) (node (node (lf 12215050386) (lf 126459138850916) (lf 12215050386) (lf 12215050386)) (node (lf 106115624304824) (lf 828747003226963980) (lf 106115624304824) (lf 106115624304824)) (lf 57731273269289) (lf 11543085067)) (node (node (lf 2885984291) (lf 954868679890862144) (lf 2885984291) (lf 2885984291)) (node (lf 113263322349706) (lf 882786897804951572) (lf 113263322349706) (lf 113263322349706)) (lf 2007269) (lf 7379562406379015110684)) (node (node (lf 130304007577771) (lf 1130485979237498892) (lf 130304007577771) (lf 130304007577771)) (node (lf 53332287348821) (lf 882806693175001126) (lf 53332287348821) (lf 53332287348821)) (lf 3375389) (lf 900825483422728232))) (node (node (node (lf 81605370723245044590002182) (lf 105565599039546) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 32439015923739) (lf 138003206307928) (lf 32439015923739) (lf 32439015923739)) (lf 6913040483) (lf 3359079)) (node (node (lf 102815008792731) (lf 7822284278442500816950) (lf 102815008792731) (lf 102815008792731)) (node (lf 5704851525) (lf 8191102043237306908684) (lf 5704851525) (lf 5704851525)) (lf 7315742821) (lf 16643981323)) (node (node (lf 125905692565667) (lf 8412670170690432434248) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 7969741119849947774998) (lf 5436465223) (lf 5436465223)) (lf 2039929) (lf 954848890023739420)) (node (node (lf 7449485359) (lf 138001058529300) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769417) (lf 891806191687614506) (lf 66526963769417) (lf 66526963769417)) (lf 3178801) (lf 6040502312)))) (node (node (node (node (lf 1597587) (lf 116559775957036) (lf 1597587) (lf 1597587)) (node (lf 11215841098488869093392) (lf 1130514567479771162) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12765561280206010400794) (lf 999907981276201030) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3547567)) (node (node (lf 11879456909) (lf 13422510152) (lf 11879456909) (lf 11879456909)) (node (lf 864795044787617948) (lf 1130534361910591562) (lf 864795044787617948) (lf 864795044787617948)) (lf 9003074083391570215076) (lf 3375481)) (node (node (lf 8117414155484147122316) (lf 1116992771199778870) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768226848774) (lf 7969885229540465754124) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1933488) (lf 864776894657396764)) (node (node (lf 57727112241189) (lf 8486529211176512684116) (lf 57727112241189) (lf 57727112241189)) (node (lf 5839167571) (lf 101165405175834) (lf 5839167571) (lf 5839167571)) (lf 1810621) (lf 1035922479140667432))) (node (node (node (lf 13490069637) (lf 954857685043019820) (lf 13490069637) (lf 13490069637)) (node (lf 1499191) (lf 16442523680) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 999907975907491910) (lf 1826911) (lf 1826911)) (lf 3424597)) (node (node (lf 85771907383428) (lf 15435874390) (lf 85771907383428) (lf 85771907383428)) (node (lf 864796144299327662) (lf 7453151215494289850380) (lf 864796144299327662) (lf 864796144299327662)) (lf 131407143297191) (lf 3359103)) (node (node (lf 12819095703) (lf 1026922976333447226) (lf 12819095703) (lf 12819095703)) (node (lf 57730333810761) (lf 972858889278324756) (lf 57730333810761) (lf 57730333810761)) (lf 2023603) (lf 10469720092)) (node (node (lf 837764100167843978) (lf 123152416637018) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9003002017000365523092) (lf 792723701350400036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455) (lf 900819985864507432))) (node (node (node (lf 3020136461) (lf 1035922479409578028) (lf 3020136461) (lf 3020136461)) (node (lf 9076626847213796245654) (lf 1130511270018580522) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690018337) (lf 3375457)) (node (node (lf 5972877333) (lf 136354877866086) (lf 5972877333) (lf 5972877333)) (node (lf 4765294659) (lf 8191048000041778364428) (lf 4765294659) (lf 4765294659)) (lf 66527500509225) (lf 12482723851)) (node (node (lf 11208532131) (lf 1026926274868330560) (lf 11208532131) (lf 11208532131)) (node (lf 7315480645) (lf 909808493958610964) (lf 7315480645) (lf 7315480645)) (lf 8121147495) (lf 8486367050803601473564)) (node (node (lf 103915728511141) (lf 1130496974353940492) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287348809) (lf 972878685722574886) (lf 53332287348809) (lf 53332287348809)) (lf 3227943) (lf 1035933474257109032))) (node (node (node (lf 1695889) (lf 12482986042) (lf 1695889) (lf 1695889)) (node (lf 105016045559979) (lf 1130511271360757822) (lf 105016045559979) (lf 105016045559979)) (lf 15369789635) (lf 3228009)) (node (node (lf 837756402579759242) (lf 8486367065097252634678) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 117111478853827) (lf 7453250294686092181516) (lf 117111478853827) (lf 117111478853827)) (lf 7315693613) (lf 100064887128118)) (node (node (lf 1026915284114751620) (lf 109958277021768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 999900282413105174) (lf 6375989323) (lf 6375989323)) (lf 1693419988130267224) (lf 1008892084881145884)) (node (node (lf 4228243495) (lf 1130496975025029142) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493385) (lf 101166881570864) (lf 123709622493385) (lf 123709622493385)) (lf 3359031) (lf 136347495612456))))) (node (node (node (node (node (lf 286739) (lf 1035951066443415592) (lf 286739) (lf 286739)) (node (lf 12819243183) (lf 137998776270870) (lf 12819243183) (lf 12819243183)) (node (lf 136354476007636) (lf 891817192172601406) (lf 136354476007636) (lf 136354476007636)) (lf 3440955)) (node (node (lf 1695903) (lf 109964048269376) (lf 1695903) (lf 1695903)) (node (lf 9224227824150620029098) (lf 1130525565012131902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 59930430971973) (lf 3457387)) (node (node (lf 18143888236557) (lf 8412616117599299239990) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571875973) (lf 7453277316283856453644) (lf 125907571875973) (lf 125907571875973)) (lf 1957999) (lf 102263910383674)) (node (node (lf 88859811084653856798556166) (lf 1008922871206690900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 7969903249436533407766) (lf 13893198023) (lf 13893198023)) (lf 2056379) (lf 8486511165991677591580))) (node (node (node (lf 1351813) (lf 126455380754476) (lf 1351813) (lf 1351813)) (node (lf 12953460909) (lf 1130534358689366042) (lf 12953460909) (lf 12953460909)) (node (lf 6241869853) (lf 999910180299456586) (lf 6241869853) (lf 6241869853)) (lf 3293511)) (node (node (lf 10403094675) (lf 136352864600136) (lf 10403094675) (lf 10403094675)) (node (lf 4362592287) (lf 5534689831825006821388) (lf 4362592287) (lf 4362592287)) (lf 57731273252903) (lf 3506553)) (node (node (lf 4228128799) (lf 7379562422871689527354) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177416278210) (lf 8191264172823892541452) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 974931) (lf 1026906483658653724)) (node (node (lf 1400875) (lf 126450683035734) (lf 1400875) (lf 1400875)) (node (lf 116562394103954) (lf 104465953177632) (lf 116562394103954) (lf 116562394103954)) (lf 210014640652350) (lf 13422362664))) (node (node (node (lf 1638544) (lf 94565114232876) (lf 1638544) (lf 1638544)) (node (lf 105015777091751) (lf 1130512369127571492) (lf 105015777091751) (lf 105015777091751)) (lf 6510338079) (lf 3408215)) (node (node (lf 3691175955) (lf 15435874394) (lf 3691175955) (lf 3691175955)) (node (lf 1581121) (lf 8781316788803793485836) (lf 1581121) (lf 1581121)) (lf 1108016365720617126) (lf 3506559)) (node (node (lf 4362346525) (lf 8412724206189379584058) (lf 4362346525) (lf 4362346525)) (node (lf 118760746303684) (lf 891813891221798932) (lf 118760746303684) (lf 118760746303684)) (lf 1859763) (lf 136349911810076)) (node (node (lf 24741897609229) (lf 1035953265735155812) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470535) (lf 882795693897973796) (lf 52232641470535) (lf 52232641470535)) (lf 3424537) (lf 864793387331960872))) (node (node (node (lf 702640716170477700) (lf 116560447045686) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 136352328261814) (lf 138000118644778) (lf 136352328261814) (lf 136352328261814)) (lf 12986944727638820388896) (lf 3539297)) (node (node (lf 153937533730838) (lf 837769592289312822) (lf 153937533730838) (lf 153937533730838)) (node (lf 15235326147) (lf 909804095509102604) (lf 15235326147) (lf 15235326147)) (lf 61030076604459) (lf 737291)) (node (node (lf 12013854883) (lf 1116998268757950528) (lf 12013854883) (lf 12013854883)) (node (lf 5436383245) (lf 101165136347158) (lf 5436383245) (lf 5436383245)) (lf 974903) (lf 8265042150715703230492)) (node (node (lf 8707709976289488486540) (lf 1130525561656688652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8120901719) (lf 999890383721447462) (lf 8120901719) (lf 8120901719)) (lf 3408169) (lf 1026930672914726952)))) (node (node (node (node (lf 1204357) (lf 126450951569448) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 137999044313114) (lf 16040452267) (lf 16040452267)) (node (lf 51133398212635) (lf 999903583229689918) (lf 51133398212635) (lf 51133398212635)) (lf 3309887)) (node (node (lf 2214731789) (lf 123158187999296) (lf 2214731789) (lf 2214731789)) (node (lf 9224227823600260169882) (lf 138001997496390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 107598678076771388835266596) (lf 3342703)) (node (node (lf 10478164982626875768844) (lf 8265096208204882935862) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1026930679425286276) (lf 101164465651724) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040911023) (lf 123151745499147)) (node (node (lf 127005875364007) (lf 1117009263874195540) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714439) (lf 8781623039076013375510) (lf 16040714439) (lf 16040714439)) (lf 2056413) (lf 9150620974244193681436))) (node (node (node (lf 13221601413) (lf 7822239236948668891180) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 138001460477984) (lf 1466419) (lf 1466419)) (node (lf 761941) (lf 999917876880851032) (lf 761941) (lf 761941)) (lf 3490125)) (node (node (lf 12013756563) (lf 125358553464916) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405495) (lf 6124985642184786214924) (lf 106115691405495) (lf 106115691405495)) (lf 108203214782563847118798918) (lf 3375485)) (node (node (lf 6375596059) (lf 8412580091001303466042) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 8781650055176219508748) (lf 1646665) (lf 1646665)) (lf 2023669) (lf 94568469331996)) (node (node (lf 90068884532267570048622602) (lf 1035951066443415638) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307530437) (lf 122058139484192) (lf 119311307530437) (lf 119311307530437)) (lf 3514795) (lf 15033172008))) (node (node (node (lf 352267) (lf 94565114265644) (lf 352267) (lf 352267)) (node (lf 105015642841255) (lf 1130496976098770982) (lf 105015642841255) (lf 105015642841255)) (lf 123160269275294) (lf 3391835)) (node (node (lf 100615985488019) (lf 126458870415456) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926222913568) (lf 7969669056758351577100) (lf 175926222913568) (lf 175926222913568)) (lf 57731273498665) (lf 327691)) (node (node (lf 6510092321) (lf 8265042170506912530496) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 7305793440084505690132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 958565) (lf 7379535384781250838556)) (node (node (lf 11068532859376786243596) (lf 666609718516678668) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 103367511432038939215151126) (lf 999889284209819684) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244315) (lf 1026922976333217832))) (node (node (node (lf 647179) (lf 125356540198966) (lf 647179) (lf 647179)) (node (lf 1531963) (lf 16443179088) (lf 1531963) (lf 1531963)) (lf 15101313240) (lf 3457381)) (node (node (lf 85232590831888008332066826) (lf 837769593363054646) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 738667311682322444) (lf 14161633475) (lf 14161633475)) (lf 13355929156955920744490) (lf 868359)) (node (node (lf 8338730055520019054755) (lf 1026926275271098432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124504285802430476) (lf 828753600967917590) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 16712130791) (lf 954848888949997596)) (node (node (lf 3288719403) (lf 1103472078591655956) (lf 3288719403) (lf 3288719403)) (node (lf 66526426865737) (lf 101166479114282) (lf 66526426865737) (lf 66526426865737)) (lf 3391789) (lf 1026937269984591912)))) (node (node (node (node (lf 1335435) (lf 102266124582956) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 138001058578458) (lf 1450033) (lf 1450033)) (node (lf 12765570287955625001034) (lf 972885284000301124) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3440961)) (node (node (lf 5436088337) (lf 136352327729216) (lf 5436088337) (lf 5436088337)) (node (lf 12953559213) (lf 999910175803162698) (lf 12953559213) (lf 12953559213)) (lf 1099008066820260036) (lf 3424627)) (node (node (lf 990878240020267148) (lf 9150539923744552026166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 7453340366678639755276) (lf 56630687899719) (lf 56630687899719)) (lf 15973843120) (lf 125351439925259)) (node (node (lf 126456052433063) (lf 8412724220483030745172) (lf 126456052433063) (lf 126456052433063)) (node (lf 6510223433) (lf 828753601236353050) (lf 6510223433) (lf 6510223433)) (lf 2007229) (lf 94563771711528))) (node (node (node (lf 188423) (lf 864785692495446060) (lf 188423) (lf 188423)) (node (lf 12282388627) (lf 16844980256) (lf 12282388627) (lf 12282388627)) (node (lf 15101304989) (lf 130854232637544) (lf 15101304989) (lf 15101304989)) (lf 3342673)) (node (node (lf 5704491029) (lf 737366) (lf 5704491029) (lf 5704491029)) (node (lf 105015911309487) (lf 7010429357724455305228) (lf 105015911309487) (lf 105015911309487)) (lf 127008828350631) (lf 3473789)) (node (node (lf 10671579287) (lf 9150539925943575281722) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874311) (lf 7969687075554907602964) (lf 57729796874311) (lf 57729796874311)) (lf 2056439) (lf 109961632350236)) (node (node (lf 6862972516324592599178) (lf 1117019159478976598) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9003002018649834406084) (lf 828753601907441700) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211535) (lf 16643981352))) (node (node (node (lf 1400971) (lf 8486529189186280128556) (lf 1400971) (lf 1400971)) (node (lf 7010591510958326464662) (lf 137999850012710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14966964382) (lf 3539291)) (node (node (lf 12215107735) (lf 15301689444) (lf 12215107735) (lf 12215107735)) (node (lf 106115624304816) (lf 7010456379322219577356) (lf 106115624304816) (lf 106115624304816)) (lf 66527500738633) (lf 837764092583575559)) (node (node (lf 2886000675) (lf 8265096213702441074752) (lf 2886000675) (lf 2886000675)) (node (lf 5436432453) (lf 891794095449096212) (lf 5436432453) (lf 5436432453)) (lf 2007253) (lf 864776896133988380)) (node (node (lf 103915460059301) (lf 1130488178260787212) (lf 103915460059301) (lf 103915460059301)) (node (lf 48934106603593) (lf 891813892429758502) (lf 48934106603593) (lf 48934106603593)) (lf 3522845) (lf 105558888153128))) (node (node (node (lf 1187979) (lf 109963645616186) (lf 1187979) (lf 1187979)) (node (lf 1414164371814629418) (lf 138003608961118) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 7181475939) (lf 3408231)) (node (node (lf 102814874558611) (lf 864791190053584950) (lf 102814874558611) (lf 102814874558611)) (node (lf 6778593349) (lf 828755799320117260) (lf 6778593349) (lf 6778593349)) (lf 893035) (lf 16644137080)) (node (node (lf 125905692565637) (lf 9150539933640156676168) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 882806692101259286) (lf 6376005711) (lf 6376005711)) (lf 13872496543863466164312) (lf 9150539909450900865052)) (node (node (lf 3154468903) (lf 134700107366420) (lf 3154468903) (lf 3154468903)) (node (lf 6510288969) (lf 909820590197129258) (lf 6510288969) (lf 6510288969)) (lf 3244337) (lf 123151745466408)))) (node (node (node (node (lf 1597603) (lf 11543429164) (lf 1597603) (lf 1597603)) (node (lf 11215908654132681342992) (lf 137999044706330) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1810525) (lf 108864000032838) (lf 1810525) (lf 1810525)) (lf 3162439)) (node (node (lf 1450129) (lf 123158724870216) (lf 1450129) (lf 1450129)) (node (lf 1564735) (lf 138003608223824) (lf 1564735) (lf 1564735)) (lf 1099008066820014244) (lf 3408249)) (node (node (lf 990895282651824268) (lf 8412724203990356328502) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 98531217821735768159698950) (lf 8191246158425383026700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974965) (lf 900805692213231644)) (node (node (lf 57727649128487) (lf 1026937270387376212) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107603027) (lf 999900282681540634) (lf 6107603027) (lf 6107603027)) (lf 1126034063100707004) (lf 94565113888808))) (node (node (node (lf 1179780) (lf 8412670155297269645356) (lf 1179780) (lf 1179780)) (node (lf 34638307581975) (lf 16845176864) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 8781650087062056714310) (lf 53332690034775) (lf 53332690034775)) (lf 3473749)) (node (node (lf 116558702747794) (lf 868438) (lf 116558702747794) (lf 116558702747794)) (node (lf 864796144299327646) (lf 666609716033650700) (lf 864796144299327646) (lf 864796144299327646)) (lf 1108016365720846534) (lf 3383707)) (node (node (lf 14966579351) (lf 1116994970223034426) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125765) (lf 7231862348601457147924) (lf 119310502125765) (lf 119310502125765)) (lf 2056419) (lf 123155772080156)) (node (node (lf 837765199679471754) (lf 1117015860944044122) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9003002018649834291348) (lf 882806693040783396) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326223) (lf 954863182198259752))) (node (node (node (lf 86321394720901) (lf 1116987273641803820) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651826838) (lf 1130512369530224682) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332689952801) (lf 3408225)) (node (node (lf 5972959255) (lf 16643981418) (lf 5972959255) (lf 5972959255)) (node (lf 5033746499) (lf 8781343810401557757964) (lf 5033746499) (lf 5033746499)) (lf 13282128667113555558440) (lf 12885426187)) (node (node (lf 11476967587) (lf 1116998268757917760) (lf 11476967587) (lf 11476967587)) (node (lf 5033730061) (lf 8191264177221939052564) (lf 5033730061) (lf 5033730061)) (lf 8121147479) (lf 864776897476165660)) (node (node (lf 97318390243469) (lf 134702523580428) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 999900283486847014) (lf 66526963769431) (lf 66526963769431)) (lf 3260711) (lf 954873077803057192))) (node (node (node (lf 1302667) (lf 123157785346106) (lf 1302667) (lf 1302667)) (node (lf 105015911276715) (lf 1130512370872401982) (lf 105015911276715) (lf 105015911276715)) (lf 15369789603) (lf 3309929)) (node (node (lf 837755303000948874) (lf 9150449851752004452406) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125907571876035) (lf 765688907835981836) (lf 125907571876035) (lf 125907571876035)) (lf 892973) (lf 102260353220619)) (node (node (lf 125355399856260) (lf 1117002666804428872) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 101165136936982) (lf 7449731147) (lf 7449731147)) (lf 136905708437720) (lf 1035913683048022044)) (node (node (lf 7449468967) (lf 138001058545686) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 999900284157935664) (lf 136904298930389) (lf 136904298930389)) (lf 3424567) (lf 123151745499176))))))
set_option maxRecDepth 524288 in
private def p23962 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e03c807f00cd35fe0fc8a2a869b117c228400983f209cc004800b01e20d340d84d7d8792342a6bdc5b500e935e66848a1502ae33aa687cd0f15312516273894499d733ac0c346958d661a542964d778b0e1ee615187b89adf01d42da86ab089a18c422c839892570a946b748f78b0e23dc154892a9aeb089c16b4d3984e60ab2694c08500fe161c0a881571a711c362c7804f00a228ac69483c908da298c22f870c9ae712f42884d71859208822fcc45f073106262fc81889adf161c15188e69adb1a2c3064cff80ae33fa6b5c2090a21356e0af8d5a9ad304fc0694d6782be079a314c6110c513596029858703a606ea6b1c15f02f135862db807488a301d41cc84510b69357e104851493d7015c4f54d5d9a3a0b3a6adc58700ae07440de4d0582ba34126acc57504d1355e13981ac9aab10841d0843f0831354e10382c09a8315346a045e984320b3a2d6c5ad0bd134f615182ca9a6716442c6858703d607a410181be93d7161c6aa46058d66181208ecd2b023a27ac670c0251921285e170832493db02740ef822c823b285c5088ce1016a161c08e802719ee00fc4f6807b00f21d7c3a982c10546286268ec6a10c2d04762c8858f023a347467b4a1799c234cc3da85871106225450b82a31432091c509819d1449338669987b5142e098c46f8ce11a7a2892670ca17016a33846a94d5582ca082c0df4d538b22354c64882d69aa702d42c8858f0a62150401a802d077a04744598d51816e1d126a7c205032135362bc8d438b161a7c35986b09a6734cc6a182a910e1352e0078023023e03fa6a4c0791a19351e05280d48af715341cf83f3084615ea2d7c5af0c8135161028cda993b32742324d339a66350e2c388829a6734cc4384d418ab615e269fc6c10c9f1acc3274d339a7e330c69986c09a7f232422488be9a671acc3028d329a7b14c429f858d09b2126446b4ce193d6283c06d89fb004e338269dc5070a2d1a8635186a08b7b16f403a464b8c961994363463b8d6618ea69cc1bf14b534de2b284430b5134d609c82c499cb04dc6724d3384620aa413c46bd8d7e1af42b44d31942a139c50e4d2f81360192696c0a719e927b64f68d2d13a604144eb4d2d8216041c4f549ed93da283c08489d89a57163428e4ced827a33b2670c24919c200fa694ca61191e297a693c69b0bb9349612480d69a1700dc03a8d0b0199180e35f860286a301641a8406980a601a254eca9d043931a6296858b18d21a4a691c5b30b5134862a685b30ad1347e35685ea8bf317e42ee4d1580723452032c0530046019268ec5910b1e346e0118025023934662dc80749a2f1a6c3114a53807200ec5294d1582ae061a689c2df07920c7a688c01b037d339602a8ce49a1f323c5484d0d804a00fa2e0c69b0b81342e2e085f98d3616e22d5c5ab0bf13426026804f1429341e19084be9a0b084412381908ba31a2c2e84d0380a6019a680c6ad0b9933fe0af81be99fb0e2422b4cfb8b0e03f602a80fc99f301e41164cf7813600fa67ac139199d170e2e1868b0bbd060602b818098fb016463e4cf38b561782678c023007d33be36086838d661a0a676c24901a133ae2f080750b5616f2672c58719c9060610681ba82f705ec008818099d30d140224ce780aa33920c2c15703093396054810099c7086c54ec0750bea1aac2da4a939526323c54e4ce18b0e337e03c807b058933761088cdb82ba064266cc58d0a29335e170832899ab004c669c01f02f133462d385b38d7a16cc357c6af0b15333e2c38c5d80aa0402300c38d08ad0afe2ad8c5c857b0afc04282bc8b6316c4300416782ce05a42a5457f8aa610042bf457b875619042bd85af8b5e1a9a666c42d029211922b4c55b0b510f362b483170799332e0448454999315c42a982630b05331e65e8464998b058c0104cc38ace16a2660c14f059917f635f85fc997f118c65ec63b0d66197a2d6c5ad0c2d32ee2a6857a9973032c12146978d2e14b231ec6a30c79193632686bf0ba917262d785c8996f0b4428d4cb58c7232ce35f864c9963154c2bf4caf8b5a17fc1214cad883214b432886a30d2d32ae1e686390c8b1afc3224ca9845608940454ca78ada0f84652c0cb079d328e14c859e994308340db4c9f841606e264ec6a10d46198264dc555092e16641db4c998aa20f5c1ce83a8992f003c00e830c992b05840af8c8c99270a24646805702be08340dc41d782be075c0db4c91813e00fa647c059070e0ba41aa45d9843a176435585f4851b161c149828c991b161c1464c8b80f201f42274c89852e167a312c625190f1a2c2e14c8581060082641c54f092232062c5866d0d461ad20b1c16102c6152a63fc387064931f61c4835498f715fc2b7832c98f3145428e820918ef0e440454041868a01022c2c4030b0931d62a9858498e7027c0214c718c3e11463558630889b1144043844c98df162c16586b10d661852636c56107f215ea635c425069613dc20b858b0c9a31a635f86ae98cf083c0dd4c658a9a15e42468c638d3e19ae359866a98c3162c2f886910d6d317e212834b083931762bc8c5b8b4e316634e8c578d7e1af262ac54d0abe0f9c2bd4c53816203ea628c5450a76131425f82130321313e2a685610af531361d183a50041312e11882a104ed31260b2820b0331311e210843f0742105a2bbc54d0aed) (q (ReplayFast.packedGroup 6 0x262f0809f1afe27ac68485310a7e16342c380750b6e1ab42f582270932002454f8a631496104c139815512861f340b981ac801314fc298858d093201d42dd868b0c1a16e434d86230b6e1ab42f585cd0b6a1aac318858f08da27ac2c387010012104c38387cd1b4e1ffa004c20513d6299455182730012360425084bd15220cdc18d47078b0e104c383827302aa06b40b989428e0f28ac533845f0bf2136c4dd47018b0e290c5268a2904e6104c38046fb80ae319a37cc20f0a2110560138042881f10542078c688147028c69546018b7601d2068c02319ed028e06880a3143228743008a5d1aca275c1ac8a1e8c03284c0fe8039143a01440908087010a01fc2c38511144a287c25083730df2356c6b281bf1422275c0a8819d0c011be650e8a1f06e6021404385110942289450981210df2024c2e989d68df307f401c8d79033a17845084601812633aa051ccd901462a045418601034e0d646cd460181462a04541837301a20214043851109422a245288d290072013409089f11afa33ac0ce8a450bc3009c64845d380463242051c0a319b103b62c380ed04e6174c4a285a30ea227a452045d38b0e104c5498a3b13ce139c083875281db360c53440a38df201340688121010e021403f85430a6e1444250860114aa2a6c01c81fd0df6098450280a3047e1c1c1398157031617842ee865b0d3628cc2e9860b01da051c69c47078b0e298452481bb033a089c6bb87ba8df72a5418a8121010e04fc5198db91532343c03a85b50d5618c42fc832f0676285c545460181a2021403c807f0b0e23bc2a185370e0e098406888e70df609cc30089a7047e276c52b49a7940e0d644ea470781a2021403c807f0b0e1c1c477c271037d1c1e068870711cf008c472c079007d1c1e09f858f08da1bec1398dab13ce0d6454f470188be2502300c5870c011bf61398daa8df7298c1ac89dc8df303440438d9c8c0323bc1a588e681a3034466c45a1874231aa206c09f04e1034606885a1071e10322d0c2031b41103606880570406161c0df8d8d00fa09c6008803e81a3034466c840d143209c46d4440d9afe09c63008dae81a333642a1853701a2098410486f91432287450a8a1f013e09c41c78dac84e3284c4fd823f023a13a427189cb0b0e36bc50d8a210792239448c85a104e2103237cc0d10df61bf41c786010412150c29b8261013e022c02986f915022a0c1ac89e08df3161c13986f90e021c1c6c3834b047e295237ec5430a6e09844f88d091b1a36bc37e8a8114a229fc5438a010792104c48c87f5030614344d346fd9b5e3634139837114a6163c2368a0b1b0e1bf40518a55151a2a646dc8d109417161c473893914b208fc50546fd86e2161c2098d8714b228ec55280a3047e025c47480750b6e1ab42e6814901d91bee10485430a6e098452d8a61149e27f404f823f1a620e3c04586fd06961bea698c9fd1b5e297c53283c9082624624f4c10713d12976698811c81a3336410489f114ba287c507809f012e03446d6cdad011529761048a5d1b67027c045800d007d297652e89f1072203446be8db91b6628ec04b8aa49b732a5404b8a329b6709cc2c7846d1b57104c49c4d7d9506025c5174cf199e22772024c029009129765318a6106ae0d6452e89dd005233da4f8c9f103f207dc52849f19b56296a068c38f14a60e441b88d0900ea16d42dc85bb0d561a6c34586310bba18344f880d11afa08f46d9811d143228741a588f69b670dc41c78a5300ea16dc35685eb0b9a16d43558631072201f4104822d038236cc1398a83145e2a1c53f8a891b6f0cdc2fc4d7d86e20e3c52980750b721a6c2ee8db71426286c0ab8d7d031536de1b8838f14a601d42dc869b0bba16dc35685eb0b9a0e3c529839100fa082411681c11b6609cc5288a7f1512055c253818a9b6706b4003815701e229542098a5881a301f46d9823d01a236d6007803e9b670b1c1c78a5307220dc403e8db51a72284c50f8a211b66286a6dac38f14a60e441b8807d14a22a0c5438a7f1b67055c0c584a7147e17e46d8c32f008d27c62db86ad0b9a296c5308a1514ca104c4f84daf87223632208c37106f635cc53f440d882210346344dad80aa014c02c89d706b228726d5c1fd149d35f62538a249a2308fc6be410180aa34440804da9826204d45058ce5144129265308d5b149124ae680862091ef24ac47b4aa587222a7a4a2c587152229945528c8f04e6251454c4da784e6117c51549398b0e250422189389347163c2368a2b13fa117c1e489a29aff04b40978a868357163c22f846d03550aae6bf8a2e8357161c4a089bd03560aac52d42bf8a9a0afa0c4c18900e936962198c689b47015c101808a9a1f0ddc1b98d0e9b43161c02b81bb1b3f08a40454d9d9b1a33626cdc9e11aca296a4edc35913b527c6069812d0112020c02685870036028405281bf01e203bc13989f09b33094c162435580b20d52638cc710731365e102808a9b1b14fc29b8d8c9ae7084c6b94d8d841236326cac373151d364e1c884569acb080c6b24d918b0e363e02b820f037e007c1c583549b1b13142884d8b9ae62a3a6c4ca0314be29fc051827301e116fe2df80749b0f282c2098a0495272a942098a929b0b35cc5488377151d360e2d18a6493e328ac08289f09b03065c116823d058e0ab2698cd31144d) (ReplayFast.packedGroup 6 0x367a50cc2930b3d279e21189e6942334741664a0f87b227ea505c6370bb9281e6a18576940b089c28c4a0382be06e2500c051009e27a24fdcd43197527c63508cba93d311dc27749e7873e10724f1c20d050634d24f0c0390c4e345c6798d190006061a4edc05106fe18724ecc00f02f1275e170833f064927560178d02939700dc1e4837d0c4a03324d3c1f305920ab20c2c1f3059216f40c282ac934710dc08f49458946142a49dc02f00d1144e289859e927304f406944b9896612e42a548f78b361452477c4390b3d239e068811485d70bb4175854a90870b9c18647cd81821d4e21c811a8ea304f4045470d803602f2169c2d30b3d1c1e01580688e0b04f410382d104920aea380c2c105860a543804703841208b2380c23319191b5e14d850303d10ace159808a8d7f050435f46d1830e002c18d46cb871a0cb235fc21518ed1a6e163869a8d77007c18746b98aa6167a35bc59b0a391ad60f884a50bb317640c346b387920332358cc9502f11ab6250832c8d5700b468146a3804e00fa34dc23d04c91a66253869785ba0c6a0f2c0231a0507860f2859b03c11a4e640848e8d2304f406b468f8b16186c16642e785ce0b942a5468d825e1872345c5ed0cb6118a343c0a51a92034a12fc0a501a5095e12b853d04bd1a0601c8cea831300e40c445f986ee17e233fc43d0e1919f60f98d7086fb0df4689467b8aa631ea33cc587192519d601881788b0b154c2c2448f8a9e123a077c04d01dd03c602680f0863700ec18d431980760c6218fc03b063d0c7601d831c831700e40c541878072061a066c03701990eb62a883ac875715441d541b1809e06c21a7c051069d15e62a685788afb15342be43a98aa20ea2248c54f0921122e2a7848a891b153c246466f8d461a5a336c6a30cf1192635186488bff1a8c2ff45c78d46171a332c6a30cd917ae35985ea8bdf1acc2f746638d3619f230ec6ab1af5186e30e861a8be718742f945d78c3a175a2e5c61d0b95196e33286628cab199432a46418cca1902317c6650c5d18de34886868c5b1a4433d462b8d2218b2311c6910cdd16ee35f85ba8c3f1afc34046118d7e19d2307c6110d1d183630886368c17196c34645f18cb619fa2c5c6bb0b1517b635c858a8bd71ac42c545dd8d6e162a2e6c6b50b1514b634c852c8b771a4c29645b98ade15fa2dbc057193d16d602b8ca083af015c0eb406b80a601aa24cc55509310d4e02c8352837f015c0df41b780ae06da0dcc057037106ee02b81ba837b015c0de42898b0e0a221dcc5570771125e2aa8496893f155424f449b8aaa126a24ec55509390efe2ab83be8777155c1dd43b78aae0eda1dec557077916062a985808b07154c2c1428f8b0e0a3a145c58705150a1e2c382868b23015462940fb80aa03ea07fc05501fd14c62b78cb088230ba463f42ab804e31ca08bc6910be1045608b859d0229086e0f980950592086a0d7c19b043906ae2e0860a830b196c307417d83fa00e40968d39030a177434d860a8147110c42140758c2218aa004c00902fa028c2c8858f007e33dc03c807482fb029c6a48cce8147009402a85910b1e161c6a54075823e33ea004c009143a028c4f58a5d035a286c16f837b0426286450a81f91a12287c5128337141e00ec093809700ea16d42dc86ab0d3618c4311831b094214441c885f9144105560ae817e811f05740be404180f201f422b40099a56336400480a3040a0e440d685110942023c5408a2f08222a0c6be8a7f1512027c01d82df066e0c6c30f86ab0c620e642308357150a010453e408f814600240d689eb1a1204b40478a61152a36e45468a9b03f200ec1ba83371add023e051820500120e4428884a1035a27ac684809f0d160aac11681c1035607e41398531035e023c51b8a31147e024c16f833713b20c6c4f6862114521ab40aa85eb1aad023e0fc81c1035a1a2c04f82050a22128404b808f0da2362c2dd802305be05540218d57065e17b4314831a835f09cc0fc81c10d1604b403a85b70d5a17342f581ae8b77292c0ef89e28a6306b41c88587006e00ec3658a03027e365a020c02900810aae05181ad0d1627ac68485310a7e163416382270bc2126415582730c1a16ec2e986d1146e024c4ec46d1812e023c4f1468b86f63652306c58700761b4438286d702e6291a2ddc1f9013e04b403a85bb0d16183469c823d0dfb09c46a742ab813e06ae4f58a6306b233c2004c0091502027c541835714fa03b6014803e8013028c4f5800914c209cc54c8a330b1e161c2368a9508be2504224893a8013028c004809f040a27ac2c8858f0a7e14dc2e9811b01da0c5425f8271032500266bf80a3040a27ac684809f035a1c0438181ab001208b40e082ab14e21bf404b8a2c8dfb01d42db86ad0bd617342da86ab0c6229dc20987071456297c6db8a668557081404f822d038227ac0d587010b1e11b46bf86fd00ea16dc35685cd0bd60aac54f8a6308261c1e1398d57000e03c2155cd7f13d60aac5328273035f355c0d78007069603c2155cd7f13d6104c47b824d1b1224e413989a2801327ac0d58703035a1c0437e8008835707e41558a6514c6104c0d54703840a0dc41bd8d848dfb163c23689eb0e062a7c37e8a628e0727ac04b8a2b0dfa28ea380c58f08da161c01d8a5f15222a3c518827308be1c0a0d6c38f1ae5))) (q (ReplayFast.packedGroup 6 0x389671281be9c9304dc05480fa9c8f11ec5ffc56f097d2e965fe8ba508be2ffa722c39f1af538ae71583d71171390e1cf8e4313cd1d6e3ad84d90e39390e65a83a89c8332cc32e457b816e15ea71fc01302fd14be297859e9c7b0e2c28c46bd8d7a32ea71dc317095d13c623c850909e10be617c8c989c7318dc36285a6942328446274e378d42350271ac54d0aa222d2719c5eb0d3e3502718c69f0af938be2ad8c649c5b110c45f4e2b87d20f5444d4e2982ca082c0df4dbf89ea11dc51b4d998ab627ea6c8cd430af934c646c84f511bd2ba61ef89fa86df10cc1b74a5f8ace297a110c0990441272e09989ca928b0e0c4a246b5833e1ad2551c4f515d103c609780f0945b108451645f9812e17e233ec0950cf90df601d837c94af10d46984a2b827603ea513c4f51545287609e8d98943702a46df4a15854a330a509c42914ad27ae2118a2a899301340288a1d191e286c0278a1513d6284c6c88a270a7e14dc26440fd8b0e03fc00e80fd010e0d5409c800898db15346364e05827638120ebc20d03ad389e294841c9c4b007c1aa44c9895613243764e23871a275a2d7c5af18a938861fe84689c3f08cc12c4e1d87fe14c270dc3fd08e1386629d8cb09c2f133c0b984fd14b1385610281968347133c0b984fd034629642f3c66b0bcd384e00d800f02fd38462b9825d1c1f151c2624e0d8a9209726d0c14108a52e560ab8da095d30bec5514adb95b62ba45ca4e0b886a0ee2704c57308f612fa703cc8d03a219e2702c0b118b9079604d81e49c07152c1738e01890600822dbc1650b6d37fe38c872f02e61d026fec50304590c4e21b83129bf708140c941f383e60264228499b87b60f841f3899a9bf3011c022807d1bef004c192448b89f6122a6ddc4ab1b7537d6211839f075137be211839f1bdd2a462d28c591975056e0a9815a84fb2a4423341d784fa075a6f9c179093937c616882c29bdf18ec1d44adb8216041456d4c35859e119c30cc65b0c312fb661a8c2709ce2fb26f6cc5d022937ae2a283bc9bd314046bf4c4b8352312a6f3c29501f537962af8cba9a2b055c34045bb83ee34520adc19b1b9105660ad81590b75378e23b84f50919131e23d84988987131c29c84c29bc304945534ddf8aaa29226eec55b0b49376e15185689bb3140424b4d6f89fa35ba622c297044e0b6261fc4211a4530f62b882630b012fa61ce83a897cf0a7c13040cd8316170c0664be5987a2f9c5f284a317d130f66228c3d094a30fa622c4a7095631126ebca5b0cb937561658dd38c361b226e8c59f08720c326e7c47b09893736322865c9b9700fc0088190934f049c4d34dc983e21a026e3c5450a9205ba6e2c1bf0372370e1198dc185260a226dfc13701a536f60a98dbb83fe061a6dcc439076d367e0118d9e99d300a46744db7871e0c9a6ccc2111b3136be03e807b0a2136b617183549b57059c0c840f1882603c26d4c037026616f26d3c2f10a9536860fb818a9b3f026c0214d299a52142a6ceca110af9185e31e86169b370e2c17883549b2b18dc3294d8d81a60982531c29114c5362e3a080b7115d1936326810c9b13161c148859e9b0313ec6c04d87804a01126c2c4770915360e21b846c9b030bdc26b848a8e0f166c2cc811b0e0e04626bfc47b092d35f6317867086df13fc02e85dd0c560dba6bdc4210882105a6bcc2ff060e00826bbc4fd02e608640e74d73854a0b326b8c02f00d52bde21880b719e107260e48af69adf05cc2484d65816a0eaa3a9c05300aa1d4a6adc56f0b01355e54884648a5b14b46a5c641075134e621789fa9a6b0d2c6234b3596762cd40838ab49a630ff41db4d0f8532014c02a8d0e9a53182c2de4d139672041c5564d1188ee1232687c437023534261a5841699f70e7c1d54cf7801a01dc01f4cb98ada32e2678c39d07b60eaa675c42b0b9932be1a584ee8f9b014c00a800d00aa1f3408a4ca18bba188c2454c9f801a005c0bf4a0b941613b2121c561048516c665786c28487090c65d85b10d51326e2208418992b19bc3614c9394860ea2574c10915d131fe1058165032531ee1028c7298ef1fbc17b87de82d705ac0b6854a98e705740c94c698ac6169a633c38f065506de10181d102be06da35ec6bd0d39314e23b8c64954b318c2bc4aa388ee123a54fc35906ae2ae254dcd43189d2a6669f8418952b00c40604a93840e08b2548c65b0bd92a3e02b820d01152a361088190951702bc62e4a89806a0082543c481150b15cc2a54a838706128c18d4a81811201f40c98011008529fe09b80a901b10aee09c8283041a0aea53ec2830b6929de2768a71853e069c1434a698a4a1692533c09d00d1298e1578233050d297e1548c4f18b216a252ec2070589296e62b85a494b311d42464a57873a0f541d54a55888634dc2328a538cb61b1a528c4350b3d030e2b88580817f030c00780be949f08341614a4d8cca1a12525c5010a392926280859e948f154c189c29b0a06167a185c30b00260c4a522ccb10a721262521c6410bd929062208a3f88421192500c4f5140128ee31d866b091614a41d4427b854609ea51bc5dd0c6e13ba172c5450932125c01a82e5061928ce14f82889463197c2314a2f8606326a516c441083528ae026805113ce0e7c328863d075528a62ad8cba944b08341604a2188fe11f40104a1f8446) (q (ReplayFast.packedGroup 6 0x1ac63248c468cf3036c232436b8d62234435888c906d6292477782950a0222cc37988bf0cf203a45188a048d631ac446186b11e06292431588ab0aa2140445b8b5f8bd628163608ea48d631ac4524862b06d60a544568551073e3c52358cf1d1afa113478c8e91052a161c5028eff0d62044453f834b17662d7c06d8b889be7053c743858a9afb110414a84f71d960d2c6be844d152d32fe1c4835086d70dac78e43e9829e355a1b5ca49052a0dac44f88ad11860bd471588d106963cfc721436b9e6e18ac65f8f4106d622cc1a58f071be50dae1f4836a9e833cdc4528441069633bc78388a2997f18ac455889d05ea0e5c1f488b71e3232fc64c4f3f81d21ac2798c6510c7a37d2752c56508863a92783c5010ade37a478384c69e270e8421f8ca69e0f00d41728f0702f1334e01a8cd30619293e6468a4f05113a2e008801b1e251ac679885011d16126401a86b09e7b0bd464c4f1d949218ac71a8f371e3a232c52488ab141e22da78eca491e7a22d44698e35073e237c78e8c6a9e7b292471a8f3d1e6e18ac14a8ecb11660fac6cc4f3d949218ac4568f37141e22e278ac6e91e6e17b432a8f1501d219e628086791d1608e411d8d789463193c64d4a0f8abe283a4c8c501098d18ae217899086d70e7c17a839706d637d41a5863b1c5a28c21b5c2f5072e0ea41b5862b0c7d3cee280849e9e730bcc6f4484189fe13dc4204f3789ee13fc4144991885610944c84def9bde3c0a79ac527192519e6798867909312a162aa847b15093c0e27b8f0299370e7c64d485589ee13fc42a4f338ac215744894f318a8e11fc76a4f1381823c4a797c21905953cb61ce8c929e5701547884e438846390a794cf0b050d3c9e06982569e4b0f7c44d4f2391960f7c45b4f21917e21c471683a1194d3c7e78b88d307c2230278ec43f11813c6e1fb83e111353c662218441116d3c5e1fc83e711713c564618c5f11a13c4e14a81189b2315346c84f1185120a2c02b8f0a9e1f015402b828a9e1b032c5c3497987ce0fec4bc4f0b847208ec0104f09887e31aa765c34b1d953c1e2aa8587047211fc2a54e27887e389c6234a7788f2142453b8c689e0b13dc27f885e949310e414a85550b0e2922781c4ff109d3c061a58cee9dff140435c4efd81d20a2277dc53b075e32c26eacdd50b4d3a2e24b8e8b093d3be62248ddc9def13142608ef5871e0c92779c523054a3752765c4210d5e32cc2ee8637088228b46bd80e90a52149c2778d23034e3b2a0b1c16302f1395e1d08e569b1b15c411982951b193bc62f58615059d3636144828701ea03dc2db8d8c9ddf10a421089929c07161c01082391c0533362218ccc9ddb05246ab46498c921942775c50314313ba61ff84689c9f11047274ee7840a145a772c425085626fa76bc5671dad3b8e2b984830a953b86224844113613b7e215842511853b7626c87b29db7140c24b4ed9919e10844634ed7854a348a76acc8d051208340dc4ed3918a10844664ed18a9a27ea767c43508d92586215842512c11f5626b87d4940f15345034ecd81d23b2e14f828a9d93318c2bb4ec78a9a3662762c1730f5d1e2e219842b0f153b062158ec08eb310ac21987589d8710cc3924ec188661e1275fc42b08661cfa75ec4330e8128ce2b480e914653aee28085149d73154c2c382330ae2152a6f9c8ab103a22b445884f91d6d2816280835106a60e2c5028df29d6f11046774eb58a062812759c4f719dd3ac628a8dfd0a352a9627a8aa51b0939ee1d0898e99df39ec6778e9c9d5f13f42f54d4b9b0a352c3384d7d8a0235f2756c5030a293aae1e98c929d530d4c1a880131d4f01f401f4ea59cde1692751c4fb1d430bec6494e9f89f217b274ec5090ac6169274dc39f192528ee17d8a3a9d3311244d64e9782e631923ffc4d90ffd1bf604f86fc9d2b069c4f44e938be2189a736ce6d0ce13a461198a63055e15c413185b704b1353e0088d4e9d1f110c2d24e8d82e61ed271dc4790a1238ea73cc1730f51265e73c82ce931326244cb4d5f9abe14726b5cd6b0a393a2e2a386789d1315cc12e4e878c3617a2742c5711c7b10146584c938aa2324a071c0cb0c86172c0714d7d9be638f21b6c36d1afa123a741c403196136fe28382170a3518be17d84f70aa217b42e68dbf0c5e19941b681c71545369e1778da69d03177431b8e7a9cff131c261851b1c12351271ece3d06a939f61ec83eb135937ce00f80131be538f6044807d1c7939ee23c850909d539e610b851c9cef0a4411982af0511216627d84ff10b138f61168e3c9be70bc41718df28ee310bc219842b0ee139d62838519842e1462739c14b0d1d39c628488929cdf141c28a4e6d8c820eb2735ca3b1c6132161718c8506a939a6113851c9ccf290c1d64e6585f62fa2731c44309f6355a730c4431aad397e01483469cbb11dc27a8e5b9902123272cc4dd09a2202a50cc5871431395e22484169cab15942248d2294a7294c2314e5394a63332728c0870585393e22189a493e3156c4f84e4d8a9a153c46c4a1185422842574c55f15d1392e00d801d037e02241aa4e25810a021c71246198c320b3a713c64f1461357600e8013018128de6ae8cba93130f7c4c449e989ea27a2291c567054a169a290c6410ce105b60b685210a4613bc6ca841c82db1abc51b8cb31c4d057e0b6815f0931) (ReplayFast.packedGroup 6 0x229c73b82f701d2232c21284490f6e05cc677464986d6103c1ff88df118221cc465856d07420d2c21284490832192420b4915923226a4207836b07fa216448a4a699cbe00fa48aca6912292a6623b8d80922b156c2a78a99122a232254cc55b0aee1a7c335854f08ee27ec2128d5694d3135c4e0c4d90f4d26a648c89c104660a54207836b07fe217c2a78a6913512a5e2b189b694d3230446584491182168446549c1881e0dac1ff8897118221cc4658449074234fa4dcc26d04ad26d603d8079058526a64e089a9137124661b58695886e11c2275c47709d514b62b28a968833112420c440f8a5a26d4119840f11921a54459452d923226d4119822f081e11dc2a7842f05f629a44108815073e15842964a698c5e2a6a513c0cb16f526d64da88b3085e216474388c8936b0a5448c89b51c8620824dac919052a390c207855b17cd246620788ab09ea153c2128d98922b10944fd4695884620a42a784fd14d119462b984c089db0a94165441987423292207c40f083235ec4da88b489d309942c0441986d614f414a84370b0e1ae474184f3046608ec117854f18b603a46a58419085e13a41cf8d8308ee10f47a08cac89d322fc43888c908922462207c85909da0a542078d7b0d2a13a47218bfe881f153c14a898f1af6103c4ca44ed90b20dac21b84ed1d223594074863d1a961064211839f05f637d431c8cb31531106648a88a9089210941d08d8d083219443328a271cf220726c6c2f71131352e45588c9116e0bec1ce842f1a96227426d87ac8c7b100c23844ed90b2153c14a84ed0c7a36342118e5c9b1b26344d4c425081d18f64d4899305f618f248ac425122918f62178f2c89db0a5442c84ed0c7a390c454463d9aca03a42a782951cf618f2417c5711d0518f64178d8d053e109431e482f88920e842a78889084a106432a86c7142a3a7c41744ed90b222ac21784ec9acb0dac14a84371d15192e2b2864b0b492466211839d0ada032c48c83cf01d2191c08c863b1ac939ee211840e9cdb3c740e74e659ba6169a700c56f1d0524564c6891508920e8448c4d7b884a10bc4ca4d11884a10bc4554c4785ee136c6b74bff9d42268254cc419108b10f46c146959dde26aa276cf07115513a61cf8e7a89cb10e41dc440f88922a621b5c40f06d623341b5840f11ae0dac42284f7045e2ffc20783f90a9a231445d855b1c9e32ec1d0869f0d3a193c341869518ae311c27484e509d921162158bff081e0dac14a8d7b09f2211442580a30ab60f7c6884d7b97fe1534207836b052a2ba476589a495d315345744bff86d6103c5ff4be792de1eb2240c4811c012a661d085ed1caa195414f8efd08312a5e3228c57074211241e785a9018a2f9a519c4491465103e2078f17152d103e20788d1152e103c41188b90abe2a6254bc40f152d34fe2b280cb142a192e32583ce9a230e8465d8a338d3e1a743278c57146610624b7c4f502e625ba653c47709ea329a502c63b1409103e688840f1e3d344669f8d110a9e399441484fd1af51af62ad86bc9ccb34fc68884f50a9e35ee2108d989aaf360444e49f19a6e27c43614d3f9a22153c20788211e4610ac27e8d989a233444207854f11be3a944604d11881e232a677ca27069619a4659841a994f136474b4c638bde1852551c2fb1cda2a8a42fc4fd09ea217a613c4290882326c69f8cc297ff103c46c4a9b89fa153c54d886a8f7f13643df4bcf899613644034a9989ea1ebc762896f89b225ba54bc40f11a529a654d8870936b20ac465862f11bd25be2bb8c631a2124662b6891892c70d2c613491981962462492c521154524667848418881f2464207836b1199246620788d1081e230c45c854f07421124635463d8aca0e842248a990b51103e2078e9106d618f47278963118918f62a7840f1d22154c1b58295089a3c6431e84391b1213cc21585eb0c8e25bc2a7842b0bd61b044da8e9d124a231a31ec54f1d220a5421588590bd61734323863d12323c844dac54f1d9525be79088c892c722ec46b886f0742329c323864f069635ea492c8210b7222740bd87ad02e6136c5e74919916e22ac1ea8e6489db29a4276440f86d6103c2158859052a113448c88c51c9e249446b834b1d522a5a492c2950bd63b2c36089b5142a3d0c69b491992de258c1a58e4f1d962a5c6778351191e0d4c1c582f117fe25b2207c36b123210842a78859052a3b5c2208ecb0bd61b0450a88bf0842153c3578cb30bd61b0422082950aca34dc7668c471aaa169414f85b7081e03a42838d8d08e611d414489250a7a1302207c4210d5e32cc2f586c10aca34dc6aa8d57081d3b5e2a782951d9622526abc29f01d208bc144491986d62234215854f10b217ac30a8f451dae24646c6829f198118be1a5862e9233355c48c4f458886028c6f987f49d9b35547668d369e870a7c6c689229baf375c2324d57829e0f846ab40a38882028a7a0c5650ace21a271cce391e7f11dc2764f1d8be619ca0d1c18303453c560c184b09d173a2c76a4f098c920f3a74acd9509d5390e1a582fb1bea390c31f80e90c6e3a546464f07918a22dc777c2fb1e593a961d08f089d0f235c72ec2fb1d35216627b88589c570bac1964dab8a9e39726bec55119022a8a62dc119023600ac0604bb3842636aa5c4c497149300d40bc4a3198b632ea379c0ad01a9)))) (q (q (ReplayFast.packedGroup 6 0x2f14600819b17c12ede5db81a1033a2f425dbcbbb033e2eda6e9c2f7091535ce6e98d729f5f0ffc6584b3d8026010a59bcac1166e041c59e4ad595ca041456a4b9382122e4a7d6c17311b13eae43781731029058e013816299df10946774fa9886a11c2187c30f003a02f27d1c00f1f4509e611882789f4f04fc06b4fa580ba1e72569c04f009a2b4a7d1c01d061d3e8606d8ab49f3f009c0bf8edb02f13e763c3814f0eb91d363a6872503061e1a7cdc165041606427ccccdb004e3e5e03d803e9f2b065c04280d69f2700940604f9181ae035403c800f00853e3e1c382e906593e364f0831b1f17001400586809f13110c0a781490ead3e1e27c850a947f084c0cb443f887e28fa710c18d02f127c61ef89f0992b10d47104997992a16a232cc6430c36265a225c44b01de340432c4f85989a0eda362c62d0d893dbe23b86230c6e3dbc2464d75852e35d27c1c5031b113db61ec8f6d1451330e78880a90041307e25584a5183d16c62b385b119853e060d9836a9eff0dec16f8318945702a451546b382661aca7bec5650b6234da7bdcdd31d493de621585ea9eef0a541444f75846209027b9c43919453dc61818dd89edf3cfc0b881a703c53db634f863b17d13dae2828deb9bd612727b4c5011ecf0c0c6bf4dc5841e05ac6e24f65897a39c2110c1f5044113ae27a84ea9e7f13d479f4d8589ea36120bac50502e933d62c38cf4830b049c0c24f639d0e0daa757c54f1d5d3d862a88e669ebf10942e64f3d885e3cf27aec14b085a11926b5cd6b0a293cae02a805302351c0629d853d0165020614a805500ae01fc04087011e553d6e04d80689eb311f418084969eaf0a8c6914f5588463a6a7a9c2a310ed2a5e2ad8a969ea312ec2a54f4f8532268a6f7c69f1bde21027a6c14105813d2e2b984c49e6310ac5744eef874a31720bac47f02ea1262588ce2916221302612c15f037d2c4628781be91e3309458883591851089611288f10a023bbc14d8ee583d608a40234e45846e3172696c47f1711147e01080f71e210c367988e44844b0c341e98d2d044a11c41b589790a3d390e1a587ac928306a40e5430d844a3b946f485010aaa23c46968941061a23dc2868e42861b3a1c18682b29dcb089428085150e061472743c587052a0aca721c5010a3a33e422b846c93f710bc40e4941844a0dac4a0851f9e0a225c4658ee5110a234c1518e430882185430985eb18ae147c2d4494186d61534514855b0d52186c7a58e8712820a8c7978f370f5e1eb421089fa9283153427f89fb085610944a04e8794521a7462b881705463a1c2b44f4b94521a7c2a6896110323d2627f85ea97d7015402b8c8c97730a8c79741c997d607245dc4f479b5e146a7a2c14105113d0e15182789e5b009c0224f27840606ea54ac08915293b362a68ecc99a714046f48cd3098d3c8e01480449a5b34b45254f219bea0ea41ce88b69aaf08640d24cf9810a33e2696cf2113b210e4696822511e23c8c03c8d569e4710e44ec822d010a355a549cd6515253c861128501098e3c7e75d87039b5e1c0a696c43706d52e262808498952b01f4116422591e214042aa8299044a10dc159811b023e2a546968d74844b0a644788501044a2e247848eef82ee01125c4c50108722a562aa82990b3e14fc6c4830d093a0a6408d811f19ea19d20b0c54702c22e22112c225053223c42808f1f152a089c0ba8eef03cd2a5611289d9152a08944ec8f1f11e2045462e80790829276600d89d89e3f0a641b58227188a0b5c15782689bdb00d424b430d8236047c02a8cf5014e34b4019800905c60082112c8f11e3e3aec28084c70932127c28e847d192e08941868511010e00cc6f64f1f8a0223c414c836b1e13089c0f54f0784d2311277ec2d114953bbe16b8ed7841a06fa766cf371b3133d600f801b18ba33d40438ea186aa002249cc25d127209624dfc5410b3d26ae77089ab088626fa54bc565152d390e1518ea094cf08440c948f191e2299c2808e43005a05e423f84969d9708542884ea585460b32750c82b1e5e1eda478ca670a0223c424f4e4394ce3cea478c1df0a3923862b98e7b0a951f1e4788e428f770a8c47047b98f8e1ee43dd497987f225e274fc25d1d2f02b42a54d6580f601e41604a67805e35945338a4a9d17028c52f4e7b846a39ea743c0a3104539ee11b80209acb35940ef8a4a9cf3144428d47c7854a0aa43e34e718426064a518c55b1461397678c889e9523156c5484e4392660aa447f4467872e119a6b2c02f1ac9374609e82c09b1b39c444a4d65853614042aa84990a7e11f46e849a9996231d42b8826492b326a44ac4d5798ba2a5408a4d4b874211241e64d398872313401080b9077132b626887a6994b152412c48e387d6238a494c929055223d2478c2a5054623c260ec4370d712ffe18b8c1c97cf09b47934a9b8a9a0f6469c495f854a309a159c4370b3d0ac615882b292b3257c4ac49a987e60f9c4aa46498c920fc41ed897e92bf0f6c4af4977914a0f8c45f491587ce0fec41c4649931e0f944bb440f922a103c1b58649052a26a415782d712320ff4115804693530dac48c83fd0ab632ec34f869d0cd619144d4847710e22a6c46449a98ab6355c4d48d8110c926a66c089a89537106445f49a98832226a324c36b081e245448c83fd07fe192446f882b1182) (q (ReplayFast.packedGroup 6 0x2abc01c812100f23a4c55b81391552013474b8c711a32345c6d8831c98e33a5c55f8aab1d262adc0a08ac308be0dd404b8247155e07c45598ef1065e31c418e4e97848e126c5574e93957e2aac1ba8097048e2abc0fe849b000d372e06f8aaa89bf01e402342718b321472123ce9704e22b1c7498079158a091c55d84a309bd091e6e58271154e00dc6908ab3156a2b1c0fa8aab012a3a4c0908247156e19f42fa89db059116d62da8ab684e33a4c03c808504e2064c7b284a11576137e562803f008e009c014832f15723f7416e8abf06ea137a138c07904e13e1e0438079068637de6fb80429b9701e40428dca9d2f01e4042803f002209340c84e9380f22b146908ab303421a8c5564e2987920c726a7c00515620c7c2508c7e82cb08f40c8401782ca2ac400f801703f62b1c6a786bf15860f2455d84bd136d353e0f7809f156534961c48ac29a43027c01f801300522ae41a98a6e8263084c5638089010a168c066c4571585001e0988037047e000468c8d0b1a4e001c0c540018002000c0664d15824a049c5538253156d198e02784bd157600ec562808d00fa01e403d807712522afc5558ab306ea07bc0e181a10cc62a72682c1c30439036612980d9166b02ac74b4ad593462a9c6928ab4869b0ddc1a64a8986f22afa541c2831c5128ae55a8d051559268e5558343128b037c560492f8a3a24b62cc84709253027c04548fd9456268c14a8ce68d6b013c0fc8d188d130b9c5444663824a048c5538a1b1551189e1988ab900520cbc022460f8636126e2538ac482d305a40b28ab102e201f404f8ab303c2070c3078341158a126c7ee81a10f35183e00f83248c170c9403e804289bf137c18d45fb81320e620d7c1c3035d09361268ab489bf3a4c26f45f19a9e010a2dac247156915a60278d148a17067c56244e1812a04a40dd444786ea2afa222c09515550a9e1538ab10b76178c307850b05b7139c164cc8f15790a9e0a08283155604946738aa6844304a455541d782462aaa0ddc4a5033e075c027804d00062ac455486b5050608340e081ba83af07c401c868102b62a740a88157155a070455881d714fa16d413f8ed4843f104455e41f3958a023e1ba803b066e17ec0478221033e068455a8aaf155a34145558ab7024e087c54182db000a0b7c0f98abd08be23f210fc5fb011e08840d08aad156a2aac0cf8aaf1a0a2adc093809903ea087c0e083750076345c68c804f1251023e047819f03422ad45578aad1a0a2aac1648ab6811f17ec251833703ea02641ba803b139e0874047831b0c4e345c2f8860b0c66137c27089451f0e0e642158eaf0d5e1b0430f8a011a320a9c2238568811f07d404c85fb043a128c19b837500760014047831d0c4e345c2f8860b0c6634642708f8707320a9c223842b1a41023e00281f5013217ec10e84a3066e0dd401d89cf011e18cc3448d1907323e1c21584450aca0a9c691408f85ba2ae400581f5013217ec10e81c109460cdc6938663030e137c55784850052023c55681c3125316dc55845fb89460cdc04c83750bee17ec68b860d15060c741cc82db05be110c55e88fd98fa2b0a47dc12101ad23e6562819d0bc22ab2476cad5166923ae47588fb055224ba475c2a5054623aa471c8fd054a0a8c47647d991f20a8c3ec82a511c523e649483eb11f20aa449648e9852623a25aec72f016e2072539ca9f16a529be5378b5d06be2afa537c36714db0d5c55e49df844e277c2ca855304da29cc2388fc893bf3fac0688ce914da277c1b38a6e9fd7154c1364fe986ea118419a83989fcb004c1934fcd8022340a536c55304da29b24e0c9c111413f267e685530aae3f241ea83df11693f262a98fe51f9126de1c7832c8ff726dc26c87fa9fcf0f644bd4fe587b2234a61ac42d186923a61468139050d05860b0817a8fb30a8c15288e88e3b1f640a781490e391f663ec81470e491eee15287ba8c3310ac44f4465829e18642324fe38a3a3bc604f8046818300cc05280c0966f15346374a9b8abe2a6a1d5c39d07b20eaa56dcadb166d3a562a68ef08daf014c02b86d69ce70ff47054d739ae62852689c34b09ee3a5420b4bf383522fca5c8c53d0a8e12fa59cc42d1ce52cce6898b3295c32b845c8810916713f86216814b1de13f7e1198bea80ab015c02a82330519383e29e8e0e9fbb2ab42448ab897e714245f94fdb9bfa14527ecc2a91a453f5e68b831a9257020c03f845486fb0df449580f08d73140c35c4fd589ee10cc2f549bd885610944de409d813a340a732c2a31cca3a927e9c42d0bd53f462cc85149e3b0bec6c2448f89fa073c78e848e9f9f0bec45a4fcd8aae22a41f688b89f971ebc466817310453f262ab88ac9f8f03ac44e4fc588ea32827e1c5071bb93f0628785169e2b15cc130456b8ad63c527dfc06103d53ef62ab829b11dd3eee0b98de29d3f155c35dc25904ba04f474f80d280d7004435d402b8056008405c806a9f7305c46324fb78a0a1262735c2f5085e13ec26b8e6a9e8b04ec7a24f7583063dd27dac5990b36046a7c2c01f002e004414a8f289eb711046ee4d0988723e12011c0231eb50b8e75082e3001132ae01983b6994b2fa41ce8caa84ef0aa4118827697270e846844ad5994a2e4c56a4fb388720ef2652c10b15a924c629d8ca491fb24c415488fc9f63083c0df4bb7976e) (ReplayFast.packedGroup 6 0x2aec054812d01e22abc03a8aa7040e2adc11f825502b104b612a81ed157604b4054c0a9156504b603a8aa701e22abc0ac8ab5047e2adc09684de82b307b455d838300ea2a9c0958073009a00dc2df86290b7a33cc0788aaf09560624005c18b0a16002c0a98ab306362ab419782aa825b07b455d838301e22abc255807501d22a9c095804d006e01cc05089cf047a08dc059839b04aa16f42df8d0b031233cc31483cb0a16062c005815302b20c6c2f28abf066e0692078c01b025a03c42228dfb156503c609681ff003607e41058211040a2ac455b8ab301e206120fcc12d03f107fe0f684471575061603a8aa7009a00dc1398185155504b60f68abb088e01d40f680e903fe084c12a8aa70256013455d803700e602840038601190e04b43598d93158507fe3808b91097e151405941ed83da01d44d18aa683db0074007860a83af170c5ca412d80360592078c23d032901d603a80cd801e3e5a054c1f3157d01d60548abd00ea02ae00e83548153075c55d80ab158e0dfc0ff8015000e01d4045808d025a2adc0f68aaf01522aa403980a1003a0cb425080f10199075e0558ac703da2abc25581d6815701d40968ab7015a02ac00e89d313a23b2c25084b9157618840ebc1ff002a001c03a808b011a04b455b81ed155e02a4554807306f6075c0268189047a1a42078c039009a04bc0c48601047a1744162826f01e107fe00a807503da2abc077c2c9158901d60968ab703da2abc05480ab00fa09540ff80750a162acc55a870505a20a34116407584aa07fc55880a9155201d455d838d070e0e3c5618abd158e104c273880080eb2afc0f68aaf04aa07fc558815706e200e40548aa9009a01cc05089cf04922b1c1c8838b15862af409784130c4e0b7c3008d190b7e1a042e88d1700ea12a425680f101de3dfc1a78275078e138c6d2424982ae0dc40548aa900e6003c6dd84ab0bc615a4314812f049a2b0c16f8389157907fe0968ab703fe2ad412488fa83ff3aa40ff424d86e201f412641ff81522aa4026807306e207b455780390c0217440ff8ac71a32345c03e80a1001e006c55e81bf04de03c4561838d157612ac16f824d86360cbc02141ff8142006c1c8838b158607fc55e412d81522aa405580a100360a7c12683730ba204b41c8838b06fa2b0a096c24d04aa02a4554829f03da2abc05680ab002a006c4e989d10b6a128425c8abb158a0b24129812d00e600742b4862586f618861aa8abc8593001c0cf82c88b6b1444126437d957a03c4139825286e7093412a80a9155204b40f68aaf0072013405680ab00e6274c4e88601157e0dd41b98abb157a12e47c7424d849a095604b8abe84a70804558424d958e02a4554812d053e07b45578039015601cc00e801b04022ac40ab8273049a06c42738abd18fa168c561424d809a01cc68f8a891ac108060df8dc1037107b612681ec83ff03c413781be83f3006c0c941ed80360642039c1ff03da006c0c881ff00e62b1c10085b480e707fc0f680a100360df41c7839107162afc55d8ac3157a01cc0cc823d0c4e07e455383c90d6618947bf41f9803607fc0f680730332274c4e880a9015a09541298ab71b8a388a039c37d071e2aec1c58abd05be0e445618abf03fe01cc050801d001e00544e989d109422b1419b831b0c4234040fc826f1e1603c430780b1155107e61be84a107162af41c88ac3071e2aec0ff81ed0142006c00381bf156207e455b82c5143a08f44e58aa686fb07fc0f680150036001c045837d037e2ac40fc8ab70326198c515437d802a07b40ff801d001e006c4e989d11e160df474bc1930c1f12d47a8437d803a09bc0ff81ed0142001c05680b1154e0d545548abd0a22128425e8abb06fa03322e7cdc10b6e0a3a0ffc1ed002a006c0038aaf03e207dc5598ab103fe287c0dc41ff955e07dc55881ed003606fc0ff8ac707162af41c78abb05be0e445618abf03ee2ac40fe8ab700e602841378283155203c42e78d170c4e183a749c1251555388e0fc8ab09bef001c0694dcb9576372c2518ac49b972aec16e8375065e17e618d8d170c6617e202ccab915760b741ba803b00b20cbc04b80070712372c5638aab013e24a46cb8da3040e2abc5588ab70956049c7eb86b49b970e240038db1841224a26d4c38f000e08246d9421f83e202540a9818719e636c456183771b52014410f4db18822388c6384945842a137e0038df0869b001c0f681f5059324a455942479de22aca003c007065e137c55d808700f237da0adc3430821001e55f800709be2aec090c3730591001e6d88aab069a2adc09e8aa7000e2afc04b84df1576091c557812100f2037c5608343082a3bc4556815b15650d3655f80971b62001c5558247155e00e409081fd128a2a9c09f834d1585251626f8abb1f0e2512003cabf012e137c55d8247155e021c028804d00da2af455482e9026e04e409d8aa7156e2b0c00383c3064a0d0c5604097812e2aaa6d8c4a109be2aec6d883411572137c55d8f8f14dd36c626f8abb010e0caa638ca9f1579137e26f8abf18e22a9c09b8aa9009a04841238aaf00722aac04b813d156e07f409f8ac3065e0d32638cabf06ea091c55780390242372c5608aab012e31c41e48ac3028204ec55b8aa903fa013468c8d1709be1a661978345158a1a6455c4c71957e2aac04b8375048e))) (q (q (ReplayFast.packedGroup 6 0x1640058ac7157e00dc4db4059958a002c5638da915662afc67b8001094212f455781f1033e01bc2fb8d27030e05440a98aad004e0162037c0711562002c5638da915662b1425e8aaf033e07c42508abf088a2aac003867d0242087455b8aa703822b540478aad043e2b04230806e811f009c6b1407180162b1c6d48ab3158a12f4557819f03e2128422285bb1a4e17dc0d78121155a2a9c01389a30089010e69385f70cf9002e5628cf70002002c25284a3155e2aec55f8043155a009c0ae8059806e0082021cac50016128c55d84a5155e1284021807b02d2064a021cac5001612842518abb157e0de404b84a5155e31fc55881fb19ee2aac0038043065e0d041a18ab9158211841cc8a6f0c6a0e1c2d58d9715660684682404380862a047f2400b957e002c55d8ac5011e2acc77880711582002c55d8ac5011e2acc55583451572372c561805914d901c603886ed00162aec5628337012e0e0c01d8cf715563fa4319860d1a2e0c6c18e82df07820f1455e8ac3154e03341c4834d0b7d01c60058abb158a023c559809f066e025c1c1850719ee2aac00384c31b2e01c40918ab9068a2b047f486331a2e0c6c18e82df0782349455e412380162aec28384c300e22b1467b8007011e2acc04f8d971556372c561838914d901c6562808f048d002e005807d070e2afc55e80710a0e002c55f8dbf02462aac1c68ac308be0e1c0938e6f0a06140442989c3138a05cc23b8a6f091d048e555838d15862afc22f8123100e049e7e8846c82470e1c55e8abf00fa01c61918049153d002e5628cf70002002c0388ab3033e06845578aad004e057401082e105da3e7a038c00b19ee001c04f8d9711f22aba005ccf7000e002c5578dbf1566027c6cb400b99ee0d34555800b158604a40388ab702462acc222812d0cf9048e0058ac3155604a41c28cf7069a001c04f8da3156209542b44071870a2b1467b8aab000e138455982071251002e67b834d1556002c038812702462adc1538aa880172b1467b834d1556002c5598445025a19f455b8a89037504b601c8cf7000217dc2fa8d2713b6061c6de8abd02a22ab417480270041002e67b834d000e027c6d189291562081c55b812d047e002a096c5bb0bbe35b409685bb0bb6347c0ab82a305b606c2096c001000e05f41568aa904de3172090caab000219f455b8ced156903c60f88375066e129c2fd86331a2e349c368406f80de2aac0928ac5088a0cf409081f100721142037c1f1158a01440378003157a0ba41c380f115820cf42fd86331a4e1ab40c340f180a2056c55e40ef871636c2066caab000e04a40918ac315520e2447e845281532aac000845f1ad22b0a050c37506621a5a03acaab06ea0e44561862708be17ea039cabb155e07c404b837103e62b1c1c88ac30c4e088424d8f8c8017002c553403785c20ba4638400b9bee000600e81ed157600041b886248003095403a8aa71d2603c455781ed1576033455b8001040e083410a8ab315622b1c02781570956142c6e44001814203c45578001156a08f40668ab703da2aec003849b0016142c6f88ab2801703c455780a9155201d4553803700e6006c2b486811562054c1418a7d05762ab40db81c1058e338c559400183da2aec0788aaf0002002c56140cd83da2aec03a8aa701e22abc0008ac3047e002e066800b158e04b41c8849b00e603c4557801501de0622005c0f1155e07b455d8075154e00dc03984ab014234640c48d171a4e002a078c001158603c4044800708ad03c655f813101e22b1a098c0a9155202c4057801b13a6274474b40f183da2aec5628d21011e2aca050c001158600740288c7d1579000600d8001155e03c4108816500022abc0788075154e04cc0f68abb079202a4554807301420954685804f15062ac2078cab703da2aec0508075154e03c435985c50c5217040008aaf02660f2401b807304aa342c35a8d4e81e30004557823d003604c40c8400180ea2a9c000823f01e22ada000c1ed1576056456384ab00ea2a9c09983c900e6028412a80011a1503c60788ab303da2aec0ac8ac709560614003823d1be22ad20c2c1ed157601d455380a10406081c5588ab7047e075c3594159825a0564555412d803a01440968abc82b303c4559825500ea2a9c09981ed15760f2403980a11a163e8411e823f128a2ada078c075154e04cc0f68abb006e01cc0078445155603c456381590b7e037c3148ac10d3201120acc01b009e2ac40ac8fb081e3111403a8aa7026607b455d83c900e612ac28580f082b302a455481ed157601d455380a104de0a0c55b823f0d6606ac4d3412d87160d52078c9e11f160c7a054c1ed157601d4553803700e6013409580a9156604b422284a101e22b0c1e483810b7e18a4714831f065e0b747918ab881e300540548ab301e2001c22281590082022a054c0a9158e0054003820904aa24a40acc0a9158e01d4553812b009a07b455d803700e60dc41c583910b7e2af45618abf0c520612096c0a9158e01d4553812b009a07b455d803700e62acc22281590b7e18a4096838b07222af45618abf030b0b7c1e48627063104b600380a9158e2acc07880150259056655980f101522b1c00a800706e204b66d7808a81e311140548ac701e22abc03a8aa703da2aec00e8089042a083c55b8ab1047e18940c240a983da) (ReplayFast.packedGroup 6 0x89446b40eb85ba22941f8842f05ea15440a280eb112a01d42a98e870e8a051c05b83ad1cce18e432188bf1966175c08783631cae232203ac2dd114a13cc280850300ea235c46f82f7029a22cc21783f11ec2103c6a8414d85ba22941ff85311192236c21282c881d70a9c07588df0aa60a442c382dd114a294445988c905ea0fc46fa86390c8a22fc2b281a108323a4443841459106051444a80eb11be30f443882a9028a225407588df187a22fc43880cb046205342d84145828a0ab2164c54f099a11d427d8c811ba50ab616e88a5055a0f9445f42ad91b60b2446f82dd114a0ab446d856305ba22941758501117e0c5c17688b305ea10bc0a68ca485db0ffc7ac832918750bae16e88a511ae153c23a84fb1ba6188c2ee82e9884a2322164c2dd114a15d426883fb0afa03f434f82250cd6235c23a8d80828b0b7445281450e8a051c16488df05bf0fec07e42c985ba22942b78faf117e22cc79e86171d49051625082a305ba22940a288df0ade3ebc45f88b30aca3cf431c8c570b52053622488c8828b0a8c45286ef0de215d42ad83fb0d7a28c41128cbb070a235c35484d70c36367469e814d028a07d469440fd8e8a156c21982c501d6225407e88830e8a0b2445f40eb85ba2294075841f086a22cc46483ef05ea0e7c64981a11e6d03ae16e88a505be03ac26e87b485bf0b744bb40eb85be03ac3a280750a9a15f435084330b9a3cdc27d8c890aaa235a16fc2ab1b050b7615582df117e0ff445982dd11be360c3a28431016e16bc1d542df85ba0aac23488c9086e1d1421a88b311be156c2bd42dd8556100c23742bb87be22fa07ec5870a060a4c07e88b3023b155c52840fd8526140c2c3855b0a9a05a44ef859f056632ec20f87450d3e366446480fd0c76193c6fa8cfb020a0d744f340fd842e089c15d40eb8e8a161c07e811d110603ac46442c9828e315468e8ea485570a9c28a82ab11be10f428382c908e20b6e1e98a908593141c15588df086a22cc45f83d911be10f454842c59e6e3b4215dca3711290aae153843d117e0aac1ff84031166229415d85150a0e0b14164863905f2326479c88d68593159452d42c585560ffc21788b2857722fc15583ff11660e7420188a507a610f446d83cd0c8e18ec79e42ab8a620a9c15542ad89aa1ed2155c515072235aa153c5990a02140c46b8829117e01d446f863d114a11c41ff88b3085e0be431f8623188e1ed203ac8bf0a0620a428088d709e624b403a88a507fa22cc17d842f1ed901d61e988bf0aca0bdc746807484eb3f0c28d424d849a312414341cf80ba10cc63081ce84e713fc7e9425587f60f9c1f9897284a7096c12e821100090936108819884930ffc63a42478a9a353210fc2a31d8e28a435e86a908b6087a110c3f91451087e30d8ea4843b0164260420f87aa023a105c2a31a6d082621c811f022a0a54777420782f605fc2818d6683ff0d1418541c58a8e08dc11a8d791bb1016e02d81c5039107ee175832483f30bec44c41f798ee07dc17a87e683ef0bec63b41f38e8602dc458415f8a02057a0f7c35706ba1a2a0f6c6f91d960a1a0ebc2eb065106ee2208dd683630e2c6d6407580ea135c76441af8a061c1a0d5ce6d0919069617883528343140c734418985f6122a0c3c55f116d061650d85b71e2905f66f3828682d3140c28e4167803a004c05e4165816e1cfa0adc8ab016e1cf20acc99b02b20fcc1fc898682b3266c4d8899b07da263a0abc2331c89054e14c82d48263286c12d412d83ee15a2092c303077615146ec41238a0a1272090c3a1146503c6154823101960f9c12140ef835209da06cc4d90fed03361ec808e81530a7c51840a1923e13643e0409780d20452047c39d05f610bc1d4407589ae1242039c5e10a3901c614a85870aae23ba037c9ab0b4901662a3853904b1010e1a28d38806f0a6416b401782ba31ec0bd8a491bd1002e1ef83eb12a9001e7cd8d4503d100160b381928003001c67b800b158e0164000800515660824286808a800b2afc0008059094200dc55d800b158e2b1467b800706ea0cdc021821301160e2c03a8abd0c660b7c7eb400180b2002c5638ac519ee00044e989d100f6027c5598abf00de2abc25d800503422ab455a802719b6057412280210c1e1a241778c70800b01640058ac700de2abc25d84b5158a027c5598abf006e2aec19b83751556001c4e989d1000a2a9c05485fb0c6a16ac33e80d9156d00160378aaf158a027c5598abf006e2aec19b8375011a0164250803b1556000409280710bf618cc31a86311a2e16ac18d80a1063a19f400282df15722adc30e8abd0052005c6424071957e01f4555800708b2117c22a8ac280df00dc55d8ac5157e0cdc1ba809f1566023403e807b00b2128467b8aab059207c403880f080b300dc55d8ac519ee2aac02c8aaf094e01bc03d807d011a027c1648ab3157e03c40f88375066e01c60548de11f1901be01b8abb158a016455784a700162b1c67b8aab000e010c559820901de2afc0458abd06ea0cdc1c882df0bf22b0a021caaf006e2b1467b8007033e010c0458073157d010e562819f006e2aec253800b158e2aac107821515622adc02185ba80b3002c5638aab042628fc63f8e7118e634545588011155a00fc0278037157600ec562808d013e2acc55f81ef038606841ba8a9c806f)) (q (ReplayFast.packedGroup 6 0xe1407880c70c0a3d0c2e1844a8d1303c44bd4681929e27c44a6412d888230fa094c4411ae5025615482310ab612ec6278a110d3e1a743548a5f025218142fe861b070a09dc1208d3d012a04b233ec7bb11e61eec15489268ce7392413046678a9e3282331c4fd1be519662ab8f728ca30be41b5464d871a07ea324c7e508421f8a31fc89f15d2226a31ac4d3130918ce326841c8c5f241421089028c5313ec450462792160f9c480462587a61a5230fc6690c3e3cfa216c749085a2412311c1a913d11886219842b0ecd185e58a8c2d06ce306a1abc6170c420d641ab8b0a8c43304c1b38b0c8c2f2c3c611835f1829183617985ae8c17229c1f3889a8c033c9444f45fb94fe04622fcc313070517d60a382ce8be305c46d545e5880a14c22f1cc930a4e3b42290c3f30a41139e6f184e70ce5177e75585308bb7136426587e88a43043c718446783121484047438988ce0e222e8c18d0ca1171659a80d28b8713ec7af45c185320b6209acba11786117c5e040c9819204d4121437b8a120dea2dfc29b0a0a30722dec43508d116ee21a8e1a8b6b151c29e85430a9213145d98b908b6308c443645af88720efa2d5c5390a76100451743ab886202dc1d5457b88fe057424c44eb949a13aa285c50b166515a63be84490ef5147e2c985148a172b84085810515a1131e78c84c71185024e21a83a681230244587809916090246048809317f9139e2f983ac89c7070c57544e18096014456c415782ae05f462e4107975e2c4c0838b9e89bf0a4c1434399989a0ef2059c54501650556013803f00f631cc0aa815d073212d47cf439989be3e64013803f00f60e6463944df804e00fc03d8c7302aa057425b8f9e82ab055424a807287330574704817e86f30de41cc4155804e0552016c02d02fd0a3e2158ec282fb05f414744d1809a1a32263c449117112ee6278c590a4512b6256872d09961ca2256c4cf09b21e3a254cbbf033a2f5224ec433085e1d8224dcc37183e2f82248c49107b60fcc48e4491921a0f9c48b448f86fe0452233c97907c2260a230c04f00962bea22dc1471cc9105e282841702ea35e20d5c4fd043205cc0d5438992f225fc1fb89b0815704ec1c480ab199d114e29e85470981114642f885b09f227220eec59b1322077428e4445888a228c26e87b28543135c27d82a0859b0a8c166444788f215aa222c4d31959085610a82c0859b0b3468e8d40882f105c24b44198832136426e895088331f543ed4417944205dc24f440f8e8e02dc45a40b3816612021f6cb7f16d612245bb43cd82963a921e5cc5718d10f1e0a58e6484a723343a0814b112105ae136825281ff151c29e85430a9205ac58840af815e03fa1e2c2a91a6d043e27d810e8443053c11043c18aca3a3a1d6c4f912810e1e2128b928707121420741d78a66075a00cc09f0be1003600c800c86e3140c1b8438180962b4a1bfc13719cd0df614a851e86f713d471c4375884618ba1b9c4fb1af90db627d836c810310bc551400d801a02021b8c2971e11095612a864886cb108c64d4235846a3b8a1aec5011cfd0d3e26b8e5885230a44788434d8a9a232a1a4c03119890c7e09c8a8e863304ec053811101f50bae29d8e0c85d3140428683231cfd075e29c85470a7e075a16fc0bb0172120215dc211032d0a862a685cd140e19942928d8084e71fcc26c899e83df17b47aa865503de105a03ac07511a238b413942219d4a347411042738542237c03a88d1057622fc17482a111be09cc03a82df11a109ce139889500ea053c46842a186320a8445982eb063e235c17d8f5511910c7e03a88d1117e10ac18c8273112a292c10b844308c90bae03a88d104e62254175814f117e0a84459842b063213cc1b2834885d70a84459831f09e601d4468842b063209cc44a88bf029e0bac1a4c65917d10c7e15088b30aa201d4468842b063209cc44a814f04f90bae03a88d108560c641ae8e2711910a8645f8273112a01d446882a10e8a052c215831905d615fc452839708ce19743338c570c361ed461a85e9042e20a428185651a763a3a150c8bf06320a84452807511a210ac1398895029e119c333861b072e232471383490f6a0b342f4829f1052002417cc5031f790a86464831904e6225403a88d10afe22fc2b88f19074234fc438414585420512175c273112a01d4468857110e20ab622182a684e709cc438856705f2141c03a88d105d61d1445f82ad0886394c7474273834230f446f855b0a9a0be4283807511a20bac3a2882904e61b0474788be863b064c63d847f09310be617c8ebb11ad0c6e1158a4a85f30be418cc2ad117d0be62a782eb0e8a0ba403a88d10292398c45f42f188863f62175c07511a238b445f82ad05d60a7c17886bd11bd0bc60d087b500ea0dac441882905d60a7c17488d10aca34dc36086c31d5e17fc61e88d710e2292c7ba82d11ab6236a175c29900ea23446ba82d506d6220c175826310e20bb606582aa85d70ab46ba82e911be157c16242df993a379216ec503044e081c78442c98ade391c6e784c70426336a156c07507c22342155c2a904623df2153c14b1ae505360c6816e828b08c465c410f885e28ea07ec54d1c6503ae1f38a2680eb0aac07588b3086a01d477488de80eb051403a80eb116601c416e82df114903ae16e88a507e203ac46f8e6b01fa) (ReplayFast.packedGroup 6 0x286c05783f9018903ce2b98cf705fa0c1473d86b3031a17440b782610df6286c73b40cf992a0f4c01e81a110b23b7c76340b3807a15cc67b854501660ad406783230772166407940cf87a600f405982b50a8e151464a857319ee0c8c654851b0262141c2a380ae8167151c2a28c9501660eec1de83d30b32145428384b5015d02ce2a38545007a15cc67b830509020c8c0598411077209842cc80cf01e732a428e40b3860a15cc1918c9507a60ed401e8cf7090206840598a1b019e32a435b8119027902ce01e8cf70902151c2a281a11e2a02cc25c8ca901e604f2057ca2915221a7405783a7088203fa09ec55b10b21712057c5730c0214b405740ff8fee13644d640c59f96142c39284d90f0902be3ff89ba807b03fc057821d0a1e143428385570ae633dc062829f04a204f40c684b5049e00f412b8c4d0c92397a12bccf70972183c67c80d10bc234ca01ec55719ee0b0404585870a9600f4626413d84a233dc0578575043a143428780c5053e141c1368f4b1c22151409e875101a6029432483b9013e09c2128ccf70ae603fc0578575043a143428780c5053e141c1368321035a12cc1288d650ea209741758e7b0c92120a128c58704663a7a062ccf701fe02bc10e85bb018a06b40c6850704a2313418a8e5e84a315cc07f80af0aea087428685bb018a09b40d684b50a0e094412d854304ae0c561e984b685c733dc50f816884af155c67b83471cbe0bf447042518aae0944307858f05c61a1c1de40c58aea03fc057821d0ab6141c136857319ee096412b89311c3e383c0628315064239ec2dd848307a632ec234869d0c8a131c1e84483860a1642229c5bb0899102638e84d904a50876204821d0aea146c1368453031e12fc6d944538ae633dc26084530906097450d813d11ee146c6a98a1f1da908762ba826d043a063c28d84bf0c991ace2ab8c4d11c11a661828025077d193667b857504da08740c789290a35171675f8ed08b2300941dd421d8ae6087225fc0791fb512e6098851a896f131c54843238a1a0c8c25b81a5097d0e9e1d389a4896f14341918392874f13643fa42458c76083a06cc0d9048a13644c442458fd60f7c3f640d99cfa0f641f580d8815f03fc2b98575015e091428683230abe12fc2038410848b0e9c05780ff0aea33dc25b8159080e12e422a807914d209145d6825116f60c8473d80db004a2d2a25cc0af0aea0e9c6d085730d6512de1d380af0aea368422a813f137111a62e78a31054624f426c87ca882312dc25a8e5f1922146a1d3c0af0aea101c1368159056f131c6174143856e050a11bc8591d8d050e15c808a826334ac30780ad8b261472049c58f064212e40568092815f03fc2088507046e06b4057843d05b6397c020803e815f104411b850f0a1a33dc6c18131074e0944127846d0b321474057814312510e9e2088237096a15d413685070ae611b42c785950a960e9c326825a874f17140568079074e004c01f413199ee1044286850f1b0608dc25a818d0aea09b428385730b0e08cc0988469057216642ce8595011614742a582290b223b52234c29f0c9211a2098c233026108de2ba826d0822143c34c8233046e1bbc7a68257027e2f9a377c46f01fe1a641a18e0e8d3315d413684110a1e1434283857319ee096412e87510082193614f846f0c930f4c51845cf8fae13644ae44118a2a1664281851b082211b2299c7a509b22242208ca9519f2115a0fdcec109ae188207fc0ff0a0e07ec2a685331bba2a4436083fb0c5222842f584d90c91095620f86290d5d03fe0fd82550aae10642e7823308a62e441278245082203fc2268533181e2fb4151893509ba1f4a2e7c1fb04aa15cc2ba85cf0816155c2ba8cf704da25e43828a750d32193425f46998872151416f83b88b9f07ec299857504da102c4bc8c2e83f710642ba86ef07a609b40fd850714620a8c2e782330d31173e1e9850714620a8c14f857304b2096c50d85cf0d3107ee396851b0ae607ec0c78515008237f2396cecf04a91bbe7d482548d6709b412d813f08ad14ce72e84dd09ae393c40241318262173a016c1e3005a079a22cc6b30a66136422c45338fc20f643ef41fb8986114c260853f0a6607ec204c08900fa3ac212ac57504aa1024377472989ae1f3a382cbad08321c7426c84dd029e2602380c9df19f11bc67ea8f5f0edd09ce27b82728ddf0c2c2ba826d182e07dc26c84dd11411b4665583b88d6b0b2c10b892e8d67137426b83ef0fdd1ab61a483bc8d3321dc26b88808d2f16ec346c3f307ce22a22afc50d0646130a243c55f1da2121c7b6468b81720d22344ca1b04c11a0605c83988cfb2ce44a8462f814a2b6a313c2b50115180622183df1521170e219875484f310cc2128764818f031c432860b14521a7c30285c310ee0aa47e382788b871d3c078876288b33f9c4ba43c58a0e166428b42438b82054c52e81411b05031e06382430c0228a434e8c5708b20f1443b4459920e2414514869d18ae1a7c481862f1eb63abc2838eb510590f1644f83c51135112e27a8f6e8487090c43b80f111350e160d786588487031c48389090ab6090c14f86270191090e6ba882d194e1ef2064c8450d79031e33e8877018e1a04110889e818f219443b867d018e03c44a640c782061a243058459046215346278a5f0976090c34f86a10192))))) (q (q (q (ReplayFast.packedGroup 6 0x5ae2ad816b07be0b1211bc3bf14d105ae215842f0905058e22d8575007a0da4280849f06060f7c226816304da101c15b41638a02127c181831b080e02f66b58515071e29a202cc45b06d200f4280857504ba0c0c7b88f591e76151429f853908fe05ac05e83bb07a6064c0b1826d00b20a7c7378a3082c709741b4803d06063dc42a285010aea116c7ac8f3b0a7e14e40b580bd07760ef420f83d302c60d3c6ba8ecc82d733dc0e28555046e05aa12ec45b0aea101c12e81a108b60f7c3b88ecc84bb0f7c2ba825c8327064c7388ee6846f33dc0e2850105ba3bf411b43df896611a41ef848289670fac1ec89af09a61fda1e6ccbb0d52186c34f863b17d222e439d888b079a21ea256c3d11d8d120e4cc84d30fd911a64c584d30fd5058e62285010aaa125c79d85450a7e14e40b1445b807a0da4208c5011afe15cc2088990831f15cc287818f098110461a081551b9d002e005895b07b2255a1fcc85507d621021e8c4f700e90efe4db8514875f051c7ce43a7885610cc3c34399875e152a05ec0a5017a00c41914215827208521c2c6ab03cd0da601e82eb8a020c1216eccf705ba376401a8e7b05d6098216ec5010a8e0b721a7c29f05a234ec51842db8a8e0b6a191ccf7093e1264190c30914410c167968f23093d0bae280857b1ce23ad40bc42dd88fe09847388c7b0a2d0b6e29c823684bb09b405f8b4b175a07cc269871c846f097411b825a84af110c7ae42378af6299a101c4cb112507362c385f881e713dc1a58e8080cb13ec7bc403d807a095c16d825705ba134c01e82370ab6019409380f30f1a073414a8437046611b421e86bd15220a7c28382870a36145402082031bf903ce07984d305d6051c51b83f30b762672175c217043205a442b42dd807a019412b80f3046e073440582eb05ba3a1c279880d0a120b6c2ad8ed1152210bc21e8c950fdd0bae0938727028e0b6c219855b146e3b1c10b84f30a39095e01e825685bb147c05689df0e0509d62a685eb1d2a1b0410b827485b70f9c12841cd839a00f40328507046e03cc2ad82db05ba134c4b6894b0546116c51886250f190b762ad87cf0fb60a8c2d38a310d920f4c16042db899613643e887dd054628c41f985bb0fe10b0630d86b4839b00f403285150a3613cc2818f27042e153454982c105b6134c4b6894b138e073442b42db8f9e1f6c405880d0f360a8c5f942c18a9a132c26c87d10fba203c3ce81cd854634f463781a90c2a2fc42f78369039904f62a680b3027a0b042698c6f12d90b0663787da827b15d42a684cb09b22f3c2568fe10fb9049e4b684d30fb503fe007806880cb08dc01e80f30b7608dc01e80650a0e068407f8d830d2a10f416d40ff84ae1d0407f83f3133a134c3f740ff8866156c76884ff1049019611b81a119ee145428d822b024e019434a83d30e0e04ec654813d01fd019601e851b0a2a08ac27981a1017e019412b82511b162a6c000874100ba20fa11bc03d046e141c160413185ba09440988ec115d10b765e78f3102ad0b061608bcf0c02055a160c2510c0204c60988804851f095c46a84d30f61095e2658edc84a31fe426989b2849f3a644dd4237807a145427981af835e3b4c2158bce835f156c78b8ed082af15d426587fa8263134c4e140f3869e176c1a786350fcd02be41c897d0fc225bc4bd406b8e521f2201ec03d015e00f411b806b01e602fc34a83d31b0610f4098829f0d7904f667b807d18f23e4c05381ae8263338401b40f3846e10d401e81a1026201e415a84710b7611b41e9813b197e156c42c80f300120e12098c237027a0a7c2dd8fa907a60324098413d807a08dc0d0843500d604f414c80b9006e02ec1158f2700d2055c08d413d846e10d42dd813c846f01ac6a482371b0e01aa11bc44d007a15cc67b83231952146c35b8507007a0b5c14f8f171461053667b8ca91f82022a057c14d015d087675a85071462061614f8d74815f08cc1578e77030a298a035c06b007a02bc10e8695018a068442c823708b23b1a11bc03d015e0684035869701fd087603583d3015e00f40d080ff90b2034407f41fb8aea056411b40ff9e9e3b1c062c42f086610943b740af80d600f431581a110b215d403581591d8d01ae0358573007a02bc2ad8cf7034221640628435077a15141d180ff077e3bdc21e83d3031a16dc548839914c6141c0798e0511ee346a07fc03d034221642ad8d8301fe16f2062c06b10b202bc2ad80c50b5e25e407941b9852e0b720d6c3e30ff105361578d74818b02bc062406b80d600f40d080af089a10d4020893b1e9e04f62388131807a068442c855b01ff0f4c079406b81fe16f40578979007a068442c80af00d6107c76340ff815e0f4c1da806b807a06842ad885900d6360c079ced104f2033e26e84d70f6101ae7d1806b007a28a434e8c570342156c07985070a1e169c0dc80cf0532047c14f8119127601e40ab40cf90b2033a079c03d0342216447b851b045624ec08f80cf83f63b1a062c575081502be22980ae81673b0426c828e815f00f42b98cf7034205ec05980af055e0ad40628323030232a428e859907721a642a4814d1899031601e80af07a60ad414f857319ee0c8c654851b0a0e28c2057c0b3007a06840bd8c950ae6033c1918351001203cc1dd8347077e16bc2a4859901a2145428381ad04c2) (q (ReplayFast.packedGroup 6 0x3e404541c5812a140c6b5416b802e238c26987b8801737a4179816b042e002a0b5c16b0a1e146a0b5c503184a07740f3400b857a1dc42ba82670a9a05ac00587d918de2c241b18c0882d7156c51483cd0d4e1aa432d861b04ae13b4444414d99ee105c00e800f02ea140c14b82271d6a340c0f386f91f62053415880f90521055e29a85b4816701d4445887b103e312c43440a182ae094204ac049012a02cc05081318a0233dc092c4391ee20c0c162854504ba2882050c0b3012a140405081250a2a35ac1c88d82824b02840b540b381420a3a04ac0a1012a09d400b8a4b0a0214546b583910a0e15d4134870308de0f4c236859d01520b5204ac1c50142012404a83d3024a02ca093c203024d04967b88303024a11fc33a8f3a816721640984095816601240e283031e763dc423f80a10ab6087420f8094843b1404162817881670284059855b0129073e2848074838b07140e741fb92420fac48941cf8142156c3b880959d8e02bc26981cf012a13fc3cf41cf89ee1caa0e2c3df014301240e285bb1e2e073c1b58049038a3da442c8ec703f602842b08cbb0d3e181413b89bd03520c220fdc21d09b21e8a050c017085602820e2c1cf038a14040fd85150d2a0f4c1b442438a02155465141c5838a107c12183d308e207ea1b4c507108a2a42121c0170092073c0fd857504d2090c1df836f07060da41c28532877f03240e743ad885610bc48741fb8c5607160e781fb038a1a5219ec19f0759090e67b85c104861bf42af424382a6090c11582b083f707ec28085150a0e3b342a683f90d5e315c2ad84c70b490c2619e8e8b061108b611684d9073310bc2198772870b313c354861b097636fc276436f802e1ee426c88ea867b1e6426c885086131e5426c883485bb10ac3c441cf809209d47b48de913220bcc0b880c5039d0a7621784330e9508b6217822c839f073c40e8f6d103d073e2808f37039e1cec7b68738839f153428e8217039d09d613a829d09b23af214ec4330e3109d642c8ec704ea13641f388ba84eb0f9c3d54255802e1e8426c886e818f005c3df8910815f13fc27b885c8093012422240958a9a32ec7ea869e80d70e140f1404980d601240578557012a095406385870625031e00b8575044a031a12ac255015e025421c806b0aae3baa12ac0490aea005c0578095087201ac67b80c70a0a05d41628f591a720f4c30c88650ac20f44768409580d6025423d8f2d1f6d05f62ba8f06812b005c057804900d605f42ba8503018e0a4c2c3811d04aa18a404a42558ac2012403580170aea02bc06385570a9a3ad47c1850704aa35d462b829f0b4d05f62ba8503018e0a4c2c3811d0a9a241c4848749085a241427a86af18ae05f4479814b04ea1104481417d9d6a240c2838f5a80d7012403581ad0a0215d4112817d053a145428382790a9a1abc62b8523110d0a7600b886482fb15d40358225009202bc0d6899102e214042ab80170a9a0a7421a8d8902fa09e4357860300ea206c077887682fb15d4112854d02f90a762ba806b044a01240d686210c7d06b627f84f7107505f6484882d0e9213e40e782171495033e212889c812b153420c82a5012a13643f28b390e3d02563b4867d130101ae4e080498092140c18280af0092033c25081a109ae155c21a8eeb09ba0b740358419035a0252067c0cf0aea005c0be8267044a137438e840b12f22eb20efc1df0a3505f61cc8049815e033c2808991077e0fcc28a850f140614047ac80171bd2264428a850d0a0e0c24179857519ee089426e854d053a3c2c02483e3067a0dba024c9d914620a7c0be807900910a7615e829d1d4204721f9c3bf019e13741f9436f8f2e0dbc39143f3815e155c28084351b12005c3d087ab01e21e8a1dfc3bf07ea0f8c45c43bf819e156c2ba82251e6e1712180c57b02f108762158946815f02bc3d484dd113102be1f98301015e08746f482f30aea089428085550a2a141c1df84dd093a01d427b85e2877f005c2ad8cbb0d3a315c34f863b077e3bac20f8f2084af23d4487874b04ae24321dfc7b90b4d0c061cc821d99a602be22c80170ab602bc28183bf0862241c10e895119761aa430d830088630efc26e87b0877f136426b87df015e0efc00b84d709b21ef42ba80c70b0e140c2ad8cbb0d3a315c2188419097628542838e5d0626277c28b443189ae226c24e8486877f02bc1cccc45002e3562057c0af019e22821b4c91b1062244449184f9153502be00b857509ae136427d80c70706156c2a687df015e1c7c2188a0e860312ec283851909d90b7600b87c309ba241a169c55509260e6215ac47b1b9e0b8477b403d860200f212cc42b0b660f02116c4330e41024e2cc8496807b11ec18486b2802f00f42808369002e33dc20b800f0a3a0166114803e802f00f42808d5f0a3a005c04f822c802f00f4280805906d2145400b82dd0722024c23741c587a63b32049c3d308da107c76640178636140428a851d19ee07142aa8d7f0ae62644174814d05fe0ad475080171b9e3c5412c809305a50d3e21a8323872211b216ec5011ad50b16007830906463d642aa8cf7092e151429f85390d59097605c8fb282c7286c317405986d200f4280855519ee01640b1825d06063dc47ac85450a7e14e43458fb284bb116c12e83df056f15d4203826d089a0ada12ec1a108b6) (ReplayFast.packedGroup 6 0x16742cd8dea823b109439e410f88561dea078c13b19f9028605080f107ce21a2078c0f10d1a0282078c0a107f615d4305800701e2043c2b085790d3a315c64a843d1429043e05083e7111503c678b80a0816713dc07e40a180ea001c0ae80a1016603c4087857d0d52186c40a82190bea1cc2087c0070afa1a7c2a68fd50e3503c605980a1000e03c42aa85011ec6218c2be86a90c361e8440a8bb910c103c62be869f0cd61e847d58de310dd02ce05080b3000e15f434f854d1faa1cc2059c4f70aea0284059800704d6047414d87cd01e20eb46c840b38142001c059886f0afa1a7c08788668167001c2ba826b01420574281857d0d4e196c14d80b310da053c520886a82bb028443140eb9b3e361c08f40a1814203ac0a2c50100e503ae2ba80a1000e09ac075411d8aaa29ec18940f9817602e451040f1887208940168417060605d40bb868081d730c4066cce91e7502ce21a811d04aa33a453a40a18ac2001c2a685770d3e02cc12780b3014222bc00385610aee1a7432288bb073a032c1e7843d118a3c4c6c188cc814302cc06680070ac215dc354861b0d3a17f43d888bb040a028441282a51e5d02ce00380cd016603ac00384f5018a3642075c5610aee1a7c3358de30aae03ac21a80f11dd637fc0a2814701f1051640f896f0f5503e62b085770d4e172406580e681e315842bb869f0d3a17f42a68fd501f103ae2ba826b02a22ec2059c0cd000e15842bb869d0bfa1a7c05980f101d605741c1814482bb15dc352857504d60a6c2818a7b0626277c69d844a81d7158400385770d3e03c42ba840701d503c611688a881d715d413580eb14fe351c47340b3800e15842bb869f0cd6361417980cd0d3a17f430280f102ba0e0c0598145828a205c4b787a282bb10e414d850304a903c600380cd0ac215dc34f866b1bc61aa430d869d0bfa1814078838301663f2c0a2814f102e17a43d140f18ac215dc21c857504d60a6c0ae80f10d3a315c45c8f19142903c606589ff05f1033644880070ac215dc34f80cd111618ec078873507562222078c0070ac215dc34f866b04ae155c12e84351dd6222c078887484bb03343ac800709ea3642066c0070ac215dc34f866b019a095e4488de304a31e940b98818819b15841288891086e140c14d80070aee1a7c31d866b1b0a0bcc12a888b019a222212ac11d0a820ef452b8d8684a32244003856109ea2584123424f9faa1d02116c007021d025e06b8a7f1a8e01e404b4151828e0542102c145110102ce1c180b281f31cec39a81450e65005600a80f883e3161c328409981320de20eec04d09c107162a785cc837710840dd40438052010a0d7c2050639016e10b805a80a71094689402b80a600aa0c8cf0f198505f6217837282d73c3c794415d9a8e17ea0a8c14f0e7d05366298074827b140c08e4131800e18ac6c8403385ce00cc1884127886610943c040f588660b7206cc3fd0d29031e0d3828c812b10bc458404981aa351c1d28e0a801710cc2178774800f012400380c70262002c2ab8095002e15d40d0826701b203d415e836f14d60c4c0d740f58262155c2818e87035d031e0058095000e012467b80c7082e00b400785e101bb146c6d7803e818f02540d0800b000e140c06e8169042e031c28a834f1ad50376005809501b2001c2818587052604740d740c781b20dbc09e402d86063cea005c0950342001c28180491ece12842ab80170aea099c063829b087200b428780dd06de0af4535800a81bb001c04a850300e2031a005c513001502862ab85030b0e3a1c328400b9816140c0e086b717f20284005809917a605440f880f4818f005c04a81a1018e0af4003850300923d9c1b7857504ce114c64a84c7181d031e04a80c7045200fc00b8049012a0a4c0168587000e140c08e81a11ece003c06a8127004a15d400b826708122d9c59d80dd1759049e04a82930b0e001c2818507023a0c5207ac19f0bb1036627d84f7101a134c4e340599c9e093a003c007012a012400b857519ee0684133805901ea155420b8175001e00741a980d90112021c161837d00120c4c063812713da05ac6058c0906b22c22093c0170112021c1618f3b07be05ac1a28c0c81eb016414740d980b20712054c2a50f41016604a804919ee02a420b800f00b2031a054c00701520f4c34a80d8815302540168507034202a41b78a30806300c408a40a9812a06842ba80070a06031c4ef8e87002e00b42868cf7143e0d4407a850704ce02a414d85750516074c20388f0818f05a404a40a19f3606440ae81e2805b3ab404a400b9f6200b2003c095000e01e403e82e2800f012404a8cf7000e36d420b4007802e025428180490016001c0d0822d024e05341e981690a2a085c1c7834705e602847b680c704e60a9459b414d812a01240058017000e068409380950a06145428384bb04a9001e04485030a1a157c28d88f703223f34003400b812a140c0248cf702fa105c005823b02d235ac10e8990801702540be80170092053467b8417001e007415e8ea1038a340c1aa800b03ba377c20f8697095905f604a8503002e15d40be81690a2a085c283825112b23bcc2484251945228c434f869d18ae0944152825484a315343ad85cf1df23f544b2421d943e0744474420385821b220bec01702fa025207cc293003a003c7948f110366))) (q (ReplayFast.packedGroup 6 0xc2c5e343a786962f22032c54f00c90e666aa8e41087d0e260b9881a86fb284c65e83f48693324c294866686471eb40b988208637369c1a9430f952e16a2178c5450a921aea173c39d06c5095e119825685b706d47c242d180c60f9a097c085010e1442095c12b05ce2d92095c12b025e2df2160c2b706910afe29b852e856f007c71f40c58aea0adc11380c502990ade242817b00150abe27e8388853b110c3bc428994b20f2c33442379d6a05ea0a6c55b09f608b40b88007029908b611b80a51d7a08b412ec01707a203f2029c44900a5093e27a8074848f01746bb4237823a08b400b84fb01f908b600580a0838b15340e285251941061e1dc86d1061e0eda0aec5ab0afd056e2b282f082a7109c3194131858e0eba081c10302b5010e17e804280a70e84029412387a6183207ac9e31f6903667a28454818b09a42e0400b801603441b8400b818a002c07a815301b213f400b8d410d3e1534091813081b303d400580c5002e350434f866b02ba16ec06c87a682bb054c091c0170245054e00b8d410d42153427d815319d6208a0a9c0171a821a7c33585bb1036036654c8074818b002c07a80a5018a005c06c81239a821a7c3358fbb00e9031600b80c481eb002c052882509fe032421288c48193005c07e400b800e002c052854d01920fcc0ae40c9814a002c064855b024e029400580c909f6156c11688228193156c06484ff045a2332064c8510856216407e400b801602942ba8269019203d206ccd410d3e19ac06c87a91e3a01d206cc7ef085e0fda005c00b0aea036413480c98d2a054c1e980c881b303642ad80a5024e0ff206cc5750246036448a826902a6032614f80c88247029441284fb0245002e0528d410d3e19ac2ad800b030e08dc27d81731ade319429582fb0532350434e85fd0aea219c13482d5053e32e4454423789fe03f421788ae830f2094062c4fb13f603f2005c0c5104a13ec00540c59a821a7c0c380c51d5d061e1cc84ff01f905766a0869f02633de43d74127994e01d207ac3f31a821a7c07a879105821c62091c0fd08661cba07acebd01f902be21783ef05ea091a052c991015e04c4093829b014a0c0c3e68122814b03d42ba815901ea029415b4127826200b479d80f505e6001c315815d024d04c607a89790aea029413680f5000e0f62093c57d1bde04c2087c2330d120a2207ac0af086e140428a83231ad502be0038237005a02bc1e8829d01f902be05780070ab615dc352862d046e00b41e880fd083203d41d384331c76043a057c237015e0294003802d0aaa10d477583d101fa156c2bb86a50c5a10cc2ad812700ea1cec3a185091c760afc151874e824f09743af40af800e08dc016855b0aee1a7432286a50c5a02bc09380fc815f06b405784f709fe211c6a5884e824f061c09342478a9a17ac34f8f350aed08de00383d10017156c2a685790016091a0aec55b07f2091a07cc1ad048d02964c8837d005a0292060c54501f23eca052c1a1046e0a641be815d01820abc52582d10f9a140418d8f3b1a5a0b6c49d8d79014a123a060c23702ba15542808b8906363cec6968f630326151c29c893b04c2030424742379322093c1be850117120c6c23e8236849f0df4016824e86fb0df42ba822487cf10e405d811e86fb292c113837c87b3102c618437d800e0df2127ca4b044e3cec1798007049d0df679b855b023a091a16dc2db0931093e2ad857d0d3e18ec127429d88660fec1f3876283f70c1c17f837c824710e409180f91ed505760ae857503f600b411241fb81420684003899102ba028414c829d0c563cdc0fd429d8a021554159853f17110576050815d07b20dc20aec15d053a03144c88f33000e207427f824687b30c6c4ea8f3a853b0f64050829d07a60fbc2108864853b0f6403a84f702ba0a7476343d9800e02840ae80c507b215842bb869f0c761a9431680751322140479d851505e6141c5f488bd088e1eaa1ecc3d307de0f6444d84219322140418d80bc82bb00b477880a10aea09a47918d8702ba0b6220cc6211b2110263398dc0849f093c27f88411bea13dc42743fd8ab63af442c824687ef156c12383f389f60fca1fac3e119990fce27f879a87d732445db423787a608da1f1c5bb1b0d072e0e58c631e5d0f7e30f8de2879b25c41a58966877f252449b83d5127d0eb670a8036840b140c10241fb83f636421b6c34b06d907ee0fd8246841b140c03d8223041a01aa1d5c433084a1e0a1bcc3790eda0e843b7438982e60c221c2c6911ae90de61cf839d0ef100be08f802f02310dce2a78692849f153450385770017002c217869f0d42093a18ac475096107ee2ae856103f500be017831486df13ec2c543698a9e3f1218ccf450632293a1b1c42f1d450d3e14382c3050e04e4646431d98ce145218ac11f00d201e462e431181123942184c54f1cb50b9e0998b9e85c711344d58c2e85bb323c1a342c594de29cc5a842c188663aba13cc38912f209e2148c291094a129c610429197ae128c5f1428f89d6378a13cc3f707ca26c213ac17309cd09ce6e68f1284d730845f184a7186d061e13c8187084a10cc3bc8e3b0efd09762e184330eae38ec3ae411d886604720c3c425030d095e543848111c107162bc86a10389095623c85090ad5093e27b86f0845b10ac12342058dae287c7df808a82bb) (q (ReplayFast.packedGroup 6 0xc0c1798f6d073a177c4694161917201d423c850900ea014c461415f853e0812093cc6b00e903ce27b85ea813713dc657408180ea03cc4698127119e020443f816102be153c04d88cc82c31ebc41181a901e6234c2b7858109f2098c4478161119a26440b881ca82c3208c3d780f311a615bc2c08263111e0864242827509b6227c2dc81b082bf049c46787af01e6234c436815f115a16e445c809b113e23347e5817b09b6032c1fe8b6c82bf020443f85b110da01d409388cf104606a407988d311720e742b6809b119a11dc337860704ed020609388cf010223346f482f301e6234c280847b07661ba44c885870a620f4c2b7882300ea13e42a989d902c2335470182d3073618ac64988ac81030dac09388cf00ea208c39f805d090a03cc469853107a61ebc762817b02be227c2dc88ad02ca02020afc2f709b62bbc6b88bc6824f128403a88230f5e10fc44f84d5024e14041ef887f035211147ac841911720c5c5fa815f0379111603a8479104613e431588ad0aa2142450543df8a021ebc44f84d506d60f7a093c7af087e227c26a8075119a3f2c0938444887f1ebc03a843f119a3f2c09384cf088b36ac222887e887f03cc4698075104613e40ae862b115a15442f586c1098e3a721efc89f10461cfc02e84a11172075c18b8d2f1641049e41181a9090a1ebc7e584cf0a120f7a079c127119e153403a80f31185049628081250449049e21f87af104623342ad8126887f10fc6f4444586d63afa21fc8230aea10fc2228303044911161d28074887f208c03a84f908673afc07e42f19d7e17c411642238526088c17844318ae215fa216c40f029a362a203c8cb080e2302205c6b11e250dce23b837280430a6448c802088133a0c0918584880f0e1c03a43e38d220b5a158c2b1028602820fac8dd1c6a07d21dcc50904aa1b1429143b39bda12621d8c12f149611bc2f080cc874b13e407e439984661022097cebb0a02364c097807313210dde0d481ca83eb07d44654339886613fc2e6409984ce0262148c29109350cd67d587a0862737fc7e5814b0085026601d809911b901260248ace860302dc433426b9b3e018211ac075000e2a920fac0f300e907960c1803a83630f442b8825f105e1604658826307a606c40f288ad05ce22e20f2c62b03ca053c444888b1486083a0f2c62b03ca2224445820f0886331a0f2c2a30d1d06c645d88cd11220f2c0c941338ade13a204fc5071415026e2b78991046a32c428089911bd211ec183833f0602131204ccc1f04d502361418ed680470794189802280772e8c01d8b4301c22f746748bd517b60d9c0688af0807734340208bdb17be00ec22f8ba280772f7c19c8bd701362bc401d8bdb06b20d9c5ec81b117a900ee5f1803b013e2f4201dc04b00762f6c1bb8335011a07d404c86310c3a134409983988747076450143398672026c578433997b60d646478bd8866b2f6c03e832f07462f7419c833517aa285c5eb43a397b601f41d18be10676275c5ea43a397b62f5c19b8be087332e5c50d8b6e865727e44fb859e85e306cc0f341cb8546072a16fc3e1073106b60d68d4285a31cdc05b88988583110c52983c084f308f40658278856f0cbc1954279865e0cac7c88b8484bf153c1dc425b80221c3212bc7b71f5a20aa11bc40b1ee2101a0dac1b506d508d666a821388f615bc77b8cdb0112084c1928e4683273dec105410f8a020a4c0ba85710326043a102c23309bd00f62b985550b0e00f41198842838b001c71741c38a9e22820c6c2791ee20562098cf53110d048e132857104d902e628085151b360e2c6d68dd880c3047c08d80a71f25010e1288890805f3e74098814912d1007e00384210ae6007a010c43909ca16bc1d2802e803f008400f80430536155c189854105a239cc022404380860bcc76f84fb0389010e010829b0a06007c21c8557137e0ef2010c48510b2007c0108043084a0c8a021c1c502463642010c48502f6002c2ba826d1789007e2ba801f05360a64136848502f62f145d88251029e0f8c7e5401f8aea1214210801f07660084136855714f608d405d803f008a01dc0214021817202ec2ab81c30a1e1434030401f884210e42428575003e0edc2a0802100160be40bd402188720edc1d185410176155c13682f1031a3cac69c401f817202ec21085570762007c66c82350ea60b7c0108d071b0d070e11b800a803f155c21080bb01720ec40e184850aea143c2868061003d070e2c38fdf04ad007e136850d0a1e10e42ab84850582007c15b81bf085a01e46b2820504be096c2a1851317de2f146008c1104a2070c1518816885b02ec01f42c1876210e479580b90176155c16f8e7b004223840c68ea11ba23a22030c00b193e05ec16082b703723a84030862688430314050438987121e9a07ec00701f910666db851481e7109407943d587aa110c214839d0782192c36086c70c76196c33c8cf085030a0454543fd81aa035c00788e487f30f6c1f087ec839708640e543f78a060344772432b86560ca403e8b3c87e715c42c143ef9c0e354a178c53b05e10c86408881308f20c821f3c31700ba2c721eccc7f14ce0a1a14ec44105390c863fe880300a6204a181c3030c5500d62b98de913220ad401a8e2083af075c66b849681830c8406043cb829e2242104c2091f650ee62a888ae875f) (ReplayFast.packedGroup 6 0x12c004804f1606113408f40ab8222363c0898a2501561134004804d00962b7456f85a315ad044e712811182260444004804b009e32fc0b1816d16020024025804f15fe2b8c22f80ae82db0a0c08a41638012044c65f8c8f009604442c38553034a0d4c1a882ef07163ae408a816d050a0c6c2b786ed1892131c0b1416d8096013c581811f9602168c57c41138012012c088829b00a2047c573841f022611345934113809a0144025804f1646117c38781130e2904462c3800902da04440ee416d8b0e002414d83530222046c21c8d5c8223044452341678e120a8c37f40098012140c0268051009e3aa45cc81d30a39044e27b816c8013044c0044151886e0544004c009148d058e57a8b2f09562c7a055ce251c963172004c4c919ea161c055808d037e00240448350815713246728051009e27f4530867f015629920a8c10b02a210dc31e415182a21b7c37086d500960ec437585310dda11d426681ab0d9d05461e983ff0dc61b941ce83b106c61baa085c10b0dea008420183ff02a20a6421b826a82a31bd401083d302a21b3405b89eb0dcd054608586f500420ffc371410b815e1bd43738051187a1b9420586da81eb060c10240ed8ed6242c4a982a7130502f66208b2d06b2310a05dc971079a3aca04bc0af02a2052439a409385b60daa03bc475099e0aba033cd8b16ba05cc102404193e627d42cf40218a6200840238ef11e8d0086049807701a206e41b881a30082019c04b8cc907fa008418c8d0d05e202ec2cc859b017a133c08f81f2817b02ec2cd859901260c6466481a30082019c04b80d103720dc41fe8d0d05e2047c6c540bb863202f2049c501012501de0d18041012e33241fe807701962e32049ca4506321a8a03bc1b90346010404b80d1004233241b88fab1799019e298809300ce01dc6dc85af01760a643e68d09199207ac6e38041036a024c03380771b7216bc05d82990f9a342466481eb1b8e150432c818103aa076c07a82d680ef024c0338439053233246588efb0a7a14e42b782bf09ca1b440688f2301da338417e8077006e3ed40f58d3904c60a0c0b7409380ce10e414c80931c320edc24a82bf1961024e033817b196214dc17c40678126019c664816307761bcc08541639992351c033810b8082068c66480af098e0f845c580cb0e6205245da409787c202ba049c0ed0a620c62033c44d00831a54033843500820ec470c818680cf1a5466483fd0a6203440208f23017e010401081a31992011c022846f00f6004c0cb8c7d058a0c040f9818301962dc4564836716e50106700846f008203b401f80130d960d1a024c0cb05562202015c0bf01a20182010c067034600841f080af07ca16ec3d340218042068c664802b1a8e059c1a987a105023c32015c02b052e024c010809700ce024c0d18cc900920e1a015ccc90f4233240d1802100ce024c01581630093032c5988b690292042c0688049015d058e37980d502c635c41dd402b858e332463a81a300ce024c6a3802104b6059c015838703ee1e9c29881ca83ef16e43d98d470196096c2dc819516ea059c05a81f7094e12945c189b7171d00ae05a853102ba1e9c194802b04861e4c1f387c48487032c1698fa5159d024e010871880cf008410280bf0346332404987a10e32032c59880d500ce035a04bccc901aa0d040b1406782c6003c033409383460f6c3d4402183460084049869507f1024e0d1802107c202bc21c847080430a640108093087205741818242812700842988299034633243d087b30f52032c0f582b7196214e404b8b8d01262dd459884a7094a35745c18b8f071e19ea049cb8d016a034413b8093023d025e6648096856f1e9c17a82b7062e30e45c18c9701a907de5c68d4716c500861bb8cc9012e28241c281f705f202ec01041f79992025c1bb82dd03ee0c2c5c042dd9992025c298831901a203b45678b8106be0b745c343858a620c6401f409781aa0e1404b438799921e8204bc00f012d0dde66481a301961e820c0c1811e4e00da178c17b16622d04065833483471eac29882f1034606e60dc817a8347332406882f106e2068a178ccb10a720bc20d1c869034622f21a0c0d507c6003c04e430186021cc20f5c2bb075903d60f580f503c10c6603d807d045639e2181c58f01d5068e40f81a311750bc60a28b8885a7032c18b83e5056e2e0c6a38b5885930a5c35c41b981a2009c0dc42819c8601d213cc3b102b109de5ba8341094e2e0a13ac075000e378a131ccdf007d084e27c837681fb13d407e42058f5202dc38c41cb8f4a1ec43d98263099a0c5c13c87a0838b053c0c941bd82720a020d8c59d063106a600b8d40831337a44c882c905c2084a0b2c1d10a39058679683f6815f02040d0808f80ea023c44f816511a6001c27b8161015e22b20b0c07509ee059446986e902c22334092843282c30594469800700ea0584467801f05e10596447816500ea054445c88c3098e11341d08a3918d50596040850300ea230c0b288ad1f7a22e4263844d139a16820b2c07511863b7c27b8161119e14c41e9808f113e0bd474d408f80ea05844678165119a22e40c485310b720f4c45688c3098e0e1c65a808e83130584467807502ca233427a847711a6001c6a081c50d3e05c43358189045a007c456416589ee22e40b088cf0102140c7b388ad1bd2)))) (q (q (ReplayFast.packedGroup 6 0x10541148daf03be079a016c50502ca1262006c29302ea00340ca823307b1003628283b31db60a4c0ba800d151a3e6c143816b05c2055a006c50507663b6c0ba805500790026282800507663b6c24c82930b0e05d417f8009001a3c3c788816b082e3c2c0588c7f150a3e6a006ca6708223372004c009000a0ec47b880c68013001476d8009001a00a6174856f0a62275c262400d8a0a0a4c76d82ff076606840068f0b082e03dc64681b302ea07ec17483b1005201e415c82b104ce063411b82e28053068420882c28013001476d82ff0a0a0ecc24c82930342002400684171e1603dc0b28c8c8013001476d82ff1ee214141d9829302ea06841d88029005a0c444da832d13aa088c161807f1e1601b4004402d800a3dc40368055000a00a415c84170466141424c82930b0e06842aa802d0a9602c41f78a4a805b141400284991ee20ec40d080a504f210ec02a8233053e3b6c17983b31d520a4c2c381750aaa00b40288217043a027428980bb0726001c19f80bc80a33d1c035402d8496156404681d103b2146c283806f098e041a014cedb05fe14141d98499052605ac0e88a4a800b14142a3809909be059429c80990182161c2aa847b0a8a151c26f81b300520014028802d00da07d2014c54708f6026406081a10a7211f42c385550a8a137c0d9800500a200a408784e880a306841cc80a0805306840ba83b10a0a01440bb8029093d014646e83290526064413089ab04ce01445ff80ec8183151c04c8dc105262fac29c83b101ee105c0608e3d04490266149854717d606841d880990622051c0f8815d001e04820aec505192214720a3c1a101320c4403e85551dd6022423d85390a8e15142c38005028e09b46da8938828f14e41d88cb1028e3a141da8f3b02ee3a9a0a3c3b102ba10ea05dc8dd135602ec165861318ae0c3a04cc54708f614e42c385551c560262004c1ed17d601e415c82b1049a002204cc47b0526151c0f68beb0a7206842828517045206bc0a182b109d20262066c0cd11b903ce0798074819b158c0578747112e22140e783c680df18ac1bc83a90c72190462b86a7035201ba063c55508763baa052c0c7014a185402a83b1019a03dc090c4171d0a0892066c3b1115a222439c814b059e085c06640c79b860a7c05288890762031c45640cd8a0a1472063c6151981029614982330a0a03340078177014a23a414681e900c603ea052c0a508e6031a052c1a7019a05dc052800f0d0601542c381630ae2051c2df84171c7903360908055018e288429c847304661a0c0a380f7051a069c0b1850519620594066414780da268471a8fd50eed01b6149858700da1ae2090c14704660a4c09040c7828e08cc14980c7024306a434e8c570a9a04840b384f70241059e34185eb14ee0252090c98d1326109409040c7818e15c44d08e3509ee35ec2f540c7828e1a0c32782330aaa161c2a5839b116201d423c88ab18be026c07480c6828f193c11985870a0a2a140a388b505ca22a470088ab00ea34d445641639342026c4ca416185360582028c26700a1054e2a685cc828f11ec0a38f71014a15cc6f4815182aa0ad20a3c3b10c56097208fc2a910ed000e0018a9c8203040408f855b046a08b400f8110823f005c6a0869d18ae01d44518e9d1136112444e410182e2040434f81a8822707341b5405180a22372088c2f703f104361ff80208217249410740b987622312055cfaf0246092202dc1c900b6071c5dd4051923a07943fe404f876234c2026cd950135012e3a3805d105500264d58be511b9000e03a80090006001c0278a008013000c00482c70142012c02681a90d3e193c38b805107621c5451687128097000c003804b009f38dc342404b8006002416380a101561bb40268051009e012c0d484f70d3e13bc327852918be1c42025c00300120b1c0508573000e0144025804f0aaa11ec4c8818f0172161c119831b17ee0e8c59440b98006001c028804f19fe02e45fb40ab80a2013c27840098012000c0038d4080131b7c004869f0c9e1a0c055804d009e1c4438b8c5f0a52026a055c003015605c4080c66b04e902ae005800280db0ec421d400987621a7c057864f009a014451686e68007000c366800902160134028804b0dce1b7c05786e502960e840a940098006002437384270d99002637a804d00a2002421a83ff08d610f4036865708361b9a036c0030216013402585d701561b7a004c04d00a200242ea8cb300da1b9a004c0090006013402580ab8d9a051c086406d93ce10741d0870a80b3153c1b7400982161b7a001c6f502160544001836b0dbe000c026804f0dba09ec15186050c2a0b2c75280090432053c36c400999821b4a001c101001202ac0ee804b00a2013c57e811100062c5c6b2831e80070144055804b0012000c595844d0b462c9a001c00900960144055811103ba085458b810106fe2b342268b270382059c1e483c316362c944eb8b1900da000c02c85051afd01b61a18c668007012c028804f15fa000c03684a1097a2bcc594823f0912062c5768d27036e17dc583819f04362b9a080c111001202ac0ee80510096013c57e8089010e0402055c44d0222002405581130702012c027821515f2013c025838106fe2b2c5808c8f08c20f240b3411380120e04025804f13ba04442a98113057a06f42b8831a8227) (q (ReplayFast.packedGroup 6 0x1d446580810132023c039887f08560172047c09900ea232c0d4869d18ae005c00588c5111a0ec41668ddb011e117427b821e813301d446581a90d3e19ac00b800b0132223454c8f1d0442002445585bb011d026643e8081810201d446580050132162402e4099805608cc46581a90d3a315c34f868300d60a6c03a8a770a063a1c04c8ed901910266015806b0a063a1c4658099137610ac064409980ea232c035801f0c5603f2040c02b00ea232c0d4869d18ae1a7c341866b002e01ac0408833052a08cc7b184f30a0229dc4258f1d109a007c41e4081801620dc46581a90d3a315c6ed80a3119621241d880991095002e040809d08ea232c06280170ab6002c27d8fb8813b232c04080c5002e01ac463801f0a4222aa04cc1a90d3e19ac19182748103231446580071a821a7c0d0854d0762020442789bd1e9102060d088cb0762208476f83a480ff0bdc2dd800880d701ac05c807e80d70534040800900fe232c0358408811b00ac7754081811a232c1fd8081118a04741504081876201fe03f886b010202bc39e82ad116d01fe03f8571015e1cf404c80090afe22dc02d88aa813301fc046c73d005223141978d9f1e5a3bc40228d87008e003c03c80fb0a1605a4191408180d6223203fc06b111a02bc465807f069a01ac75f887d014201d40d4869f0bd63c0c27a8005118901fe39e88cb0296001c16640738762250a035c1a100d601cc46581a90d420d3439e8339104101ce61e806b80d6232c0a688c5069a21ac1d880af0342208439e83390d4231b2035c02107a601ac1ff873d10d622ac45b810315ee032c32185cb01c901ae03588b680e300a4462406b80420f4c057873d10d605241fa80cb0cc2171c073406182e6355a02ec0070165010617d8cee805b10346fd402b815a00ac016800714f100b6016802b0aa609a400b8a3d00ba034c0078c90805b155c01585530b2a165c2c98701008209a400b8a3d005a02fc195805d026e04fc5118aa1020a11b4035402d8aa609a400b8a3d0b2a165c2ab802d18b604dc02ec05d141900b63808555005901062ab85950aaa165c16a8139008200b462d402b8aa616542aa85970aae277c0bd82570ba600ac030840f13dd01762ca85970b26036c670832a808316542aa85970aa6155c2c980bf085a0102026c04d06c9016e05b837c8013016c44c800911360e741ed802906c6228202dc05b1146002470e80af00fe221c44d814f032621dc039805d00e21cdc03f8621015e002478d87a71136221c2a9844307ea119432e82170432315c40d83c1078a286203fc07f0101022627a83e881070d2c186407380e617940044081801201cc02e808103122282040c05d015e2194040889b05da21dc0388737113a09cc1fa4081810202bc44c800900420f4c44e8111061a0d2c03a40778aa2110403b4081801204cc039c8a300b70024014807500b613dc28480730ac6033c0e1818519a1016e03a80090052228402d87a7099e19dc040825510c9016e00480291142153c067805a8103158c03980cf001200a445081c308ea073c03a84f51416020466881a702bd02060988cd080ef0e7c4cb4073801200a406788a10f4e01dc40d406f8b1231a41448dd50d86066c336831480bb0024014807500ba228c28484790102221c281881b11421e9c1c4807700e60a3c1b081aa80bb0024298855300522284281808307a6044c0378081110e206c39b805900ba17cc6bb87a68107166c004858d0b321ae40408887103601d43d38083114205cc1098876810716642cd80090b1a3bfa040c07500fe16642c684f3001202041378029059222841c487a708ee206c432811f0ace03bc11886070c1219942ff8117091a0cf412040738b3616642c68009099e01ca040c00900420f4c2cc858d0aa600a416488a102f60e2443b81130102228400483ff06160b4405f8111167d020600485990b1a0b24279889b0012008403780090052070c01083d301021cdc0a48e6080ff30f400440739dfe2282037c009093a0ffc3104009914e00244508101084100261d88619114e00242a6806f035a06a2037c8a7000e21942b080f88013229c03788a10a9a00240d480f30d3d01be453842103521a7c242854d0c5218642f5406d9de22ef202dc24f0bd5014623a84cf08cd00d60e4805b09c62c12016ce13001500a60a2850100520bac0288020805301bc525802d0a0200a40d7857b006a35fc4c8830702f100a6037802d0a0201b401a8d7f08f600a2037c13300db292c0168f1e80d70a742b4403d804226a2016c02d0a0a0c12016c02d0a7232c4282803d00a30d1424f403d949608a40bb803e805b14140398498801b00140d083b1019a00242b989911bd210440a840098342001413380a1025e0ec415e87c71356303a002c3b1000a24ac004802d0a8e08ec20b800c805b0a4c0ba83b101b20e341c8835d07b100261d88293000a002401e85051ad6020c016403d9c1e130c1c880d8805b00141d88c8b0a0a35ac0438c7880130a4c1d88505071a115406c807f0a7a151c11d84171db60ad40eb4005852606841d88505000a126476d8009001a00b415a853d0ade15cc01e82e1064a3bd4044851b03a20d3a01ec267007602841498beb0986143410e803d0f6e067c5fe8bfb174a0cdc4c1403d935630ca016c009000a141424c8293005a) (ReplayFast.packedGroup 6 0x2c461140238046033401b805e80cf0294649405f8342008c06682050762362c045806702f6362c1858111178d00de05080fc80470a6405a8f4f1b06008c16c80371a1e01a402f86bf196d01a614c80b51e9e068421b81191b0601a403e80e4804710dc14c8119027606847a7822b004603fc667402380463d3a066c0e30199039609d845681c7141c08680e70762001c03a847700a7014c00540cd8b7604341d880070342146c10b817b022e02e4036c08b00d902ce5bc80db175502c66158413173902ae003808b0171028e02682c080ab028c02a80b10f65028e049808b0052235203fc10d015501661d8800700fe043a00bc005002e02f408280bb0762001c02c85f3048e02e200bc005017a02ec057814b07a23f4c30a801680130cc4004409f866e002204dc3950011024e26a80088117136c00440818676002203bc333001101c61f8800880d70c5c004404d87ba0022006c0290249001600280cf009a002c1e881a1001a393406c82a31caa039a026c4250015003600283b1001a38d41e881a1026100361d881a1015e033c07780d9024a02ec0a5800c802f17a405c400d8326039a002c075000a001c72684f508ee003408285dd0c6e005c0d3809b0015005e0d08e4d000e13d408285cd08ee036400b8293050e08bc11980cd0ace0a94337800b0526161c096839f015e04f4065400d8342036428180170526161c03580af001a032c005804d05160a1c074823312be0332026c0170016068406c82930b0e140c035800d0196024c0578075000a001c23b81a71f0201340668567054a01dc613822f01d20802026c01700160a4c2c3850300d6003406580af00ea001400384771b8603a40264063800e11d408b8edf0611015e014889080ab00a43d8404f85ee0022020c889103a007c3d440338696002a00bc017009e003200bc005015a068414985030066005c0f18217009e015a018c3970011005e01881bd002d00c60d0829f009e05c403a8005015a0154019828d0082018c0184055800e38d40be80548083001411c817e802f01d4002800708ee02b4027817100660a4c64680e90206005c0058103008203b202bce350c56022a02ac071115900ce002800700ea069c14f8033023a158c051403380aa140c02b82290066038c0a1403380aa074c141809f022a00142c38293023610e413f81a1053e013c0d38075000e3aa405980330016099c0d8810f010102ce0058559014615cc13381b10206258a051c37b0239027e00280ad009e03cc0d080051c9a015410b808b853e31bc06c407191122ce4059405580ea0014003847709ea39340d3804f00e203cc02a807480e301d4002800708ee13d472681a7009e028c3158055813e146a027c1690526002c2c3813d076206840278087057204e40a0826708de0d4402a81ff010101560878006809f08a4281829300e208340d082c300aa013c04540e38a1a1452027c503052601c408283b1000e161c09e8075009e11dc071810f0ccd038e1d880070a2a141c286811d099e044a006c075001a393400384f50146032607985ed0caa040c08f40a3814601d4006800709ea393409081f1025e032407180e5111610ac0ad412f825e039a098c13101cd04860068e4d00ea001c27a80a301ce0484098c0d9025f02bc06785650856110c7ab4121801a01d400384f508ee039c14d82330206005e0058075023e194c32a8565069618dc36385a914e213ba006c00d0536005a003c00711b10036003800c809f001c027404b800e012a08fc007080d047600388dc822f001c12b4113800e0c82087c0071f9d041e00383be820b001c1d54103800e26aa080c00708a103f6003840e81f3001c78240f7800e3b82079c0070f1503be00386f681db001c4c740e7800e2302072c0071265038e003896a81b3001c44b40cf800e2212066c00710e5032e00388b48193001c47f40c7800e2022062c007126d030600387fc817b001c41540bb800e1d1a05cc0070f6d02ce00387768163133400440ad800e34c200bc7cd0249001e00380168147028c17c40a585ea0022051c2271a5502862018020813b0f5c0044099816e2bdc1ed80e2811f0e7c21481ee810330646098413173500ae014830a804700ac0114033805600ca039c02b1ec501c60158e8680d700ac159401f8a9e198a00bcd410d42002c2a683d11ebd002e00f888d00d601c400b800b004201cc202886b015e22dc17681f110f901ce00b800b00d610dc14c802107fe09aa00bc017001601cc2018c7500e6002c2018021105e0992039c8c5001601c4039802107a6100445b80af098e22ac7a0886b01960e741e782450c8d01ce00f888c80e3007c4468c3d0015007e00f80710015007e00f800b00d621ac3d68073105e002426d808110fa023c0b08820811f01842d68bb8810300ac004806b039a0f9445b40738f5a01ac03a807310420c8c1b5821310f901ce039887d015e0194360820b116d01ce28180af00d607c445588b700bb2814107401f8f5a017400f807480bb231c005869b1ab5007e26783b8802f00a4005c00b11960284465806b03521a7c34e86a10d06315c03a805d09f201cc00b887d02a60a541198a771a22007c463401791960174039807503521a7c33580171b0a1a0c1d2835b0c4501ce03a805d119601ac1d288c5076218ac67b812480bb))) (q (q (ReplayFast.packedGroup 6 0x10bc1ce809d00cd000e119800280333bc46fc8c028013014c0148009002d00566c38b5a8023004404f800700a60284041804d07a60144034401180220192009c06b0099004611e8000801f027c000c04b0001001600280008013367c67480471b0e01e4104400180aa001c019800f11aa00cc0078001019a002a000c00f0062002400080d501ae021c03c86911f4e028c01983d3181e2ebc05a802f002a0e0a007c00101aa006c01980d7010a0664043801d065a14441484009800e000406a8e13001e00cc7ca869107d600fc019803d1821000e7bb800b01d20b7a000c0330002009464880dc8003000c0048031006e03446748001002200b401d8617095206741b38aea8023000c00480dd002206545db40018006002400980008013001c068802702f6178414d82068003001c018803701a233a4000800917520d9c572400180020d9c5a24009815e036c0a783ed011d000e00980310032025c0198df91b3e361c778804719d23cb4022800b012201ec03c807d001e00dc07d844f000e065c476812b015a00ec3a680090072026c5d2813503fa066c01081c1000500660038033002602fc00c8035167600bc05c84cf169900d600c81f3060202bc0c1803b0576065c0408ba7016201ca00cc0bf040a02cc59d4013806600c403180a500260c040f980a3003203d401d40199b3e31240aa8019006a07845ae40138062018c05280bf0146004a040c301054a020405b8082801330140048c06814b00c40518d9f19d2361c6c1811501e20d5a039c0730422303a002c0c10009008601080a480830084020402f804200ba060c021024502f601083ca8177008412840b98042094a05ac02111c502ce010871c8087008402140b180423e22002ce83000902b601089b48157001401084e8815300846c640a79c020012051c403000902866588004813f15c400240998ade001204bc4010009023e01087da81070084444408180421cd203fc021112501de01087a480d3008444840658042218a031c3ff0009017e417800480af0084002808b00ad0136010888a807f008405487a4806f2eac01b8c2901be03845bc8687169100de002805f009a100403180b3169200947c98d5d007e029c03e8c8b006e002a031c021009a03445d586871436045405a80af029e1cd2026c005009a100c02fcd87008a011c5a4800f00f2034c059405581860012026c00518520fcc0268b491a8e2de406f8baa809b03845d5403198ea0012014c00500a6015402f8ebf005200c43d588bd1176133c02c4031800a00a4057804d08863afc03a80310146118c284865f00ca235202fc07f00090156010800500a614c41ff8ebf015e025c1e8803107a628d413e4053800a10c4002840118ea012e010826480930a941018a148057112400540139e46011c0228b45169201f40098009064e2d1a011c5630aca22f2010c0050056008c05080af004200a461e805310de06841b580488043001403a84f70056008c05080af009618ac01083d30a9e015422181a11dda30f439c886706d60bb443c405580ea0014015802107a6008c05082fb073a13dc025862b192500ae0028023014202bc025802107a622a401488bb05f601d4041800a80470014025802b000a00840258055017e1014011805f16aa37e45a7809f16a5017e00280210096015405f8405004637e402f8b5b01022d5a02fc07700122d8202ac005009600842028299086e03aa029c005014202bc02588bb115e1d040a48099187a21ba027c08b1add00de1aa803680970014025802108023c8a025c005187a00842008d87008a011c7788df9002201ec03e804b077a314473c404b800a00842008ef104e100f602a80048067356c0024017807a0012006c5310009001e0148005800a00cc06c800b01f2001c0348cf7001a005c00383b101ee1134025804f13ca35c46f4404f800e0ec407b811d1e0201d2003c0ad00d2013c03185bb00be014c003854f025d018e034804f0b76001c2a780c8809f02ac002810100161094003804f0161016627d806280a70364019c00b034200cc1d8800700a6041403a8477022e0164025836c80a701a421a82990b7603aa019c1a10066045c0bd807502063aa422683a7001500ce019850100d206847b482251bd235c428a850d1b5a002c07b844d00a5018e0278368806706840194053809601d41a58b268067014c1d8811d001603e4019405380a6004c02280690342040403a811d000e39342dd8063023a133c06080c70a120962029c1a100ea05ec08b811d000e11d404784cf01821424029408f80ea002c1a9834b179501ce0428cca80d3023c315807300d206840624073811e1404057862b1c6a0f445af80e680d30364047806900e6038c00280bd1c6a0f4431585eb0c2a02e40674069815e18ac71a83d10176052c034408f811e032a05ccbb90171038e14a85871bbe017a066c449117903161e88007022e043c1b98074816b2c3c5ce8109169102c608b8c82814b010c7e58335062604a2019c075015e00cc75b408f800a02f41d8800700ea0dd4005407387a203640058437087238d405280b50b3201cc05882a310fe041c04740b5887238d4052859900e6002c0628889054602c620f8d230a4e049a052c437020501ce002807280d302bc07381591cc1017e002836b000e00143128382806f) (ReplayFast.packedGroup 4 0x24c00388bb00d6003c41282190031003e00480070a060c7400a81611b15002e0048001000e22bc00788ba800b00240008007115e0f6c45d40018012000404580130022001400e881d1162002c70b401d800a0004045801300220bec038801d104e11d424586710c82008200ec08b009e002e2f38060800b0024000808b0026001404a800911620bec03884fb06910016000808b00b2073c2b180110002022c00282a300dd0016004841f011a21e4211800a8003000400480050026004402f862b015e010400f8827103e003e0e783d4800b0014009800f0142008c1e98009002202bc0a7862b0a06002c22081bb1cea1192009c0090a9e003403a83d309ea004c053862b015e004478c83e880270024009807508ee00341e9808b003a2074233881e803b140c7f14013890a00440e0821902e605ec03680090022029c315801f015d004600480830026007400380690086004405380af009a042c03a401180ee0074008807e803b00740038068803b002403b80570026020c24280bb05f605ec1d74013800e0024034807500ee0074045808305f636143388641004a003403f80a900250096004808307a600866fa800a8027002403480770116020c17d8d850cd2184423b8563002612ba00ec069002e002404180a3015e0134281805c8037)) (q (ReplayFast.packedGroup 2 0x17c3d0802b0091001600480010f561ea41ea80ae8007002400880010f56029c006862b015e01d41e9844301110006004801100020014005800f000e22bc46a8099014e18ac05780ab117602f402d8a55038a1d0414f80031101003e0048001000e22bc45d83d10035002e00080110942002c05780170146) (ReplayFast.packedGroup 1 0x9000e000c00087a90f621eac04e82e68007001c004825f000200443d887ab00061ecc0e780050146))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23962 : (runProg 6 (evenMask 217) (s23962,get4 s23962 0) p23962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h63 h64 h68 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23962 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1149 7),Z6200,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2282,(R (R Z7695 u28 28) u116 116),Z2282,Z2282⟩,Z3579⟩,⟨⟨(R u71 Z325 71),(R (R Z5334 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1485,Z6580,Z1485,Z1485⟩,(R u121 Z2547 121),Z3801⟩,⟨⟨(R Z651 u109 109),(R Z5445 u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1746,Z6979,Z1746,Z1746⟩,(R u126 (R u120 Z2809 120) 126),(R Z4392 u109 109)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5687,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z7268,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5200 u26 26) u90 90) u109 109),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1207 u56 56),Z6284,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2351 62),(R Z7753 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3644⟩,⟨⟨Z387,(R (R Z5357 u26 26) u90 90),Z387,Z387⟩,⟨Z1554,(R Z6702 u116 116),Z1554,Z1554⟩,Z2613,Z3860⟩,⟨⟨Z705,Z5489,Z705,Z705⟩,⟨Z1794,(R Z7020 u116 116),Z1794,Z1794⟩,(R u57 Z2935 57),(R Z4911 u84 84)⟩,⟨⟨Z983,(R Z5784 u117 117),Z983,Z983⟩,⟨(R u57 Z2095 57),(R (R Z7401 u28 28) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 Z3230 63),(R (R (R Z5073 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R Z5273 u117 117),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R Z1363 u28 28),(R Z6348 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2404 63),(R Z7838 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3713⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5388 u26 26) u90 90) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1603 u127 127),Z6897,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2661 u116 116),Z3882⟩,⟨⟨(R u71 Z751 71),(R Z5559 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u68 Z1848 68),Z7091,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2959 121),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z1076,(R (R Z5833 u109 109) u117 117),Z1076,Z1076⟩,⟨Z2194,(R (R Z7526 u28 28) u104 104),Z2194,Z2194⟩,Z3425,(R Z5095 u84 84)⟩⟩,⟨⟨⟨Z287,(R (R Z5313 u26 26) u90 90),Z287,Z287⟩,⟨Z1393,Z6472,Z1393,Z1393⟩,Z2472,Z3760⟩,⟨⟨(R u12 Z559 12),Z5419,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1689 65),(R Z6932 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2691 u56 56),(R (R Z4267 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5625 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1933 38),(R (R Z7165 u104 104) u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R u57 Z3022 57),Z4992⟩,⟨⟨Z1123,Z6068,Z1123,Z1123⟩,⟨(R u12 Z2249 12),(R (R Z7595 u28 28) u116 116),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3505,(R (R Z5129 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5176 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1165 71),Z6220,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7735 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3594⟩,⟨⟨(R u71 Z332 71),(R (R Z5342 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1496,(R Z6596 u116 116),Z1496,Z1496⟩,Z2576,Z3821⟩,⟨⟨Z657,(R Z5450 u117 117),Z657,Z657⟩,⟨Z1758,(R Z6992 u28 28),Z1758,Z1758⟩,(R u63 Z2836 63),(R Z4435 u107 107)⟩,⟨⟨Z942,(R Z5755 u107 107),Z942,Z942⟩,⟨(R u71 Z2018 71),Z7280,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z3191 62),(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u120 Z1224 120),(R Z6296 u80 80),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2360 62),(R (R Z7759 u28 28) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3651⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1566 63),Z6885,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2629,Z3864⟩,⟨⟨(R u7 Z714 7),Z5511,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7025 u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z2945 57),(R Z4916 u84 84)⟩,⟨⟨Z1032,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1032,Z1032⟩,⟨Z2157,(R (R Z7445 u28 28) u80 80),Z2157,Z2157⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5078 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z5285 u109 109),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1373,Z6380,Z1373,Z1373⟩,(R u63 Z2413 63),Z3719⟩,⟨⟨(R u12 Z499 12),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1614,Z6904,Z1614,Z1614⟩,Z2665,Z3886⟩,⟨⟨(R u12 Z771 12),Z5570,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1871,(R (R Z7132 u28 28) u104 104),Z1871,Z1871⟩,(R u121 Z2963 121),Z4954⟩,⟨⟨Z1088,(R Z5858 u117 117),Z1088,Z1088⟩,⟨Z2207,Z7554,Z2207,Z2207⟩,Z3437,(R Z5103 u84 84)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6492,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R (R Z2501 u104 104) u128 128),Z3775⟩,⟨⟨Z599,Z5424,Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z6942 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2738,(R (R Z4288 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),Z5633,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1939 38),(R Z7198 u80 80),(R u38 Z1939 38),(R u38 Z1939 38)⟩,(R u57 Z3032 57),Z4996⟩,⟨⟨Z1127,Z6100,Z1127,Z1127⟩,⟨Z2253,Z7631,Z2253,Z2253⟩,Z3510,(R Z5133 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5185 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1172 71),Z6240,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2306,(R (R Z7739 u28 28) u116 116),Z2306,Z2306⟩,Z3613⟩,⟨⟨(R u7 Z337 7),(R (R Z5346 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1530 126),Z6644,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2586,Z3830⟩,⟨⟨Z685,Z5467,Z685,Z685⟩,⟨(R Z1763 u102 102),(R Z6997 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R Z2877 u117 117) u127 127),(R Z4627 u109 109)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5761 u109 109),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2023 71),(R Z7293 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3199 126),(R (R (R Z5057 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1248 57),(R Z6324 u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2367 62),(R (R Z7764 u28 28) u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3689⟩,⟨⟨(R u65 Z431 65),(R (R Z5377 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1581,Z6889,Z1581,Z1581⟩,Z2635,Z3874⟩,⟨⟨(R u7 Z722 7),Z5516,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,Z7049,Z1819,Z1819⟩,(R u121 Z2950 121),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z1049,(R Z5800 u107 107),Z1049,Z1049⟩,⟨Z2166,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2166,Z2166⟩,Z3339,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5292,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1381,Z6416,Z1381,Z1381⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),Z3737⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z5399 u26 26) u90 90) u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1637,Z6918,Z1637,Z1637⟩,Z2674,(R Z4133 u84 84)⟩,⟨⟨Z811,Z5592,Z811,Z811⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z7146,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4971 u109 109)⟩,⟨⟨Z1103,Z6030,Z1103,Z1103⟩,⟨Z2214,(R Z7578 u28 28),Z2214,Z2214⟩,Z3446,(R Z5110 u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1458,(R (R Z6552 u28 28) u104 104),Z1458,Z1458⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3782⟩,⟨⟨Z625,Z5429,Z625,Z625⟩,⟨(R u65 Z1704 65),(R Z6961 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2745 u61 61),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z864,(R Z5648 u117 117),Z864,Z864⟩,⟨Z1977,Z7219,Z1977,Z1977⟩,(R u121 Z3048 121),Z5014⟩,⟨⟨(R u7 Z1135 7),Z6124,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u12 Z2257 12),(R Z7655 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3531,(R Z5152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5195 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1193,Z6260,Z1193,Z1193⟩,⟨(R Z2318 u61 61),(R Z7745 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3618⟩,⟨⟨(R u7 Z344 7),(R (R Z5353 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1542 126),Z6664,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2608 u116 116),Z3840⟩,⟨⟨(R Z701 u80 80),(R (R Z5473 u107 107) u109 109),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1787,Z7010,Z1787,Z1787⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z969 u67 67),Z5769,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2055 u56 56),Z7337,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3207 126),(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5249 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1279 121),(R Z6337 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2393 126),Z7799,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3707⟩,⟨⟨Z473,(R (R (R Z5383 u26 26) u90 90) u107 107),Z473,Z473⟩,⟨Z1591,Z6893,Z1591,Z1591⟩,Z2656,Z3878⟩,⟨⟨(R u71 Z745 71),(R (R Z5551 u107 107) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,(R Z7068 u80 80),Z1829,Z1829⟩,(R u121 Z2955 121),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5812 u107 107) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2185,(R Z7502 u28 28),Z2185,Z2185⟩,Z3385,(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5299 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1389,Z6440,Z1389,Z1389⟩,Z2454,Z3752⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5406 u26 26) u90 90),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6926,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,Z2681,Z4227⟩,⟨⟨(R u1 Z825 1),Z5615,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u38 Z1928 38),Z7154,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3018,Z4984⟩,⟨⟨Z1108,(R Z6044 u80 80),Z1108,Z1108⟩,⟨Z2245,(R Z7591 u28 28),Z2245,Z2245⟩,Z3498,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5330 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6562 u28 28) u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u57 Z2518 57),Z3787⟩,⟨⟨Z637,Z5436,Z637,Z637⟩,⟨Z1726,Z6973,Z1726,Z1726⟩,(R u62 Z2781 62),Z4316⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5673 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R Z7252 u28 28) u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z5021 u107 107) u109 109)⟩,⟨⟨(R u7 Z1143 7),(R Z6164 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2261 12),(R Z7688 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3550,(R (R Z5159 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5170 u84 84) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1158 71),Z6208,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2285,(R Z7716 u116 116),Z2285,Z2285⟩,Z3589⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1487,(R Z6584 u104 104),Z1487,Z1487⟩,(R u121 Z2548 121),Z3803⟩,⟨⟨Z652,(R Z5446 u109 109),Z652,Z652⟩,⟨Z1752,Z6981,Z1752,Z1752⟩,(R u126 (R u120 Z2813 120) 126),Z4393⟩,⟨⟨Z926,Z5691,Z926,Z926⟩,⟨(R u7 Z1996 7),Z7274,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3120 u128 128),(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5201 u26 26) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u120 Z1212 120),(R Z6286 u116 116),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2354 62),(R (R Z7754 u28 28) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3645⟩,⟨⟨(R u1 Z398 1),(R (R Z5358 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1557 63),(R Z6704 u116 116),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2619,Z3861⟩,⟨⟨(R u7 Z707 7),(R Z5495 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1797,(R Z7022 u104 104),Z1797,Z1797⟩,(R u57 Z2936 57),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R (R Z5789 u107 107) u109 109),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u121 Z2117 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 Z3231 63),(R (R (R Z5074 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z5277 u107 107) u109 109),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1364 u28 28),Z6356,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2407 63),(R (R Z7844 u104 104) u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3715⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5390 u26 26) u90 90) u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1604 u127 127),Z6898,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2662 u116 116),Z3883⟩,⟨⟨(R Z754 u80 80),(R Z5560 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u68 Z1853 68),(R Z7097 u28 28),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2960 121),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z1077,Z5838,Z1077,Z1077⟩,⟨Z2196,(R Z7528 u28 28),Z2196,Z2196⟩,Z3427,(R Z5096 u84 84)⟩⟩,⟨⟨⟨Z290,(R (R Z5314 u26 26) u90 90),Z290,Z290⟩,⟨Z1427,(R Z6476 u104 104),Z1427,Z1427⟩,(R Z2475 u64 64),Z3762⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5421,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1692 65),(R Z6934 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2729,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5626 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1934 38),(R Z7168 u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4993 u107 107)⟩,⟨⟨Z1124,(R Z6084 u104 104),Z1124,Z1124⟩,⟨Z2250,(R Z7596 u28 28),Z2250,Z2250⟩,Z3506,(R (R Z5130 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5178 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1167 71),Z6224,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z7736 u28 28) u104 104),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3609⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1497,Z6608,Z1497,Z1497⟩,Z2581,Z3823⟩,⟨⟨Z663,Z5452,Z663,Z663⟩,⟨(R Z1759 u102 102),(R Z6993 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2848 u56 56),(R Z4555 u107 107)⟩,⟨⟨Z943,(R Z5756 u107 107),Z943,Z943⟩,⟨(R u71 Z2019 71),Z7287,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z5040⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5206 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1228 120),(R Z6304 u80 80),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R (R Z7760 u28 28) u104 104),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3670⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1568 63),(R Z6886 u80 80),(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2632,Z3866⟩,⟨⟨(R u7 Z716 7),(R Z5513 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1816 u67 67) u107 107),Z7026,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u57 Z2946 57),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z1038,(R (R Z5794 u107 107) u109 109),Z1038,Z1038⟩,⟨Z2159,(R (R (R Z7448 u28 28) u80 80) u104 104),Z2159,Z2159⟩,Z3326,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5286 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1374,(R Z6384 u104 104),Z1374,Z1374⟩,Z2423,Z3722⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6905,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2668,Z3918⟩,⟨⟨Z774,Z5572,Z774,Z774⟩,⟨(R u38 Z1879 38),(R Z7133 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u121 Z2964 121),Z4956⟩,⟨⟨(R Z1098 u30 30),Z5890,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2209,(R Z7555 u116 116),Z2209,Z2209⟩,Z3439,(R (R Z5106 u84 84) u107 107)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R (R Z5319 u26 26) u90 90) u109 109),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6536 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R (R Z2503 u80 80) u128 128),Z3776⟩,⟨⟨Z609,Z5425,Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z6949 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2740 u61 61),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),Z5636,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1945 38),(R Z7205 u28 28),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u57 Z3033 57),Z5000⟩,⟨⟨Z1128,Z6108,Z1128,Z1128⟩,⟨Z2254,(R Z7633 u28 28),Z2254,Z2254⟩,Z3519,(R (R Z5148 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5188 u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1174 71),Z6244,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,(R Z7742 u28 28),Z2310,Z2310⟩,Z3614⟩,⟨⟨(R u7 Z338 7),(R (R Z5347 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 Z1535 126),Z6652,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2596,Z3833⟩,⟨⟨Z687,Z5468,Z687,Z687⟩,⟨(R Z1764 u102 102),(R Z6998 u28 28),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u120 Z2908 120),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5764 u109 109) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2024 u104 104),(R (R Z7297 u28 28) u80 80),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 Z3204 126),(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5227 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1274 121),(R Z6328 u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R Z7766 u28 28) u116 116),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3691⟩,⟨⟨Z436,(R (R (R Z5378 u26 26) u90 90) u117 117),Z436,Z436⟩,⟨Z1582,Z6890,Z1582,Z1582⟩,Z2651,Z3875⟩,⟨⟨(R u7 Z723 7),Z5519,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z7054,Z1821,Z1821⟩,(R u121 Z2951 121),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z1051,(R Z5802 u107 107),Z1051,Z1051⟩,⟨Z2171,(R Z7476 u80 80),Z2171,Z2171⟩,Z3341,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5293,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1384,Z6424,Z1384,Z1384⟩,(R (R Z2451 u109 109) u127 127),Z3738⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5401 u26 26) u90 90),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1643,Z6920,Z1643,Z1643⟩,Z2675,(R Z4163 u84 84)⟩,⟨⟨(R u1 Z814 1),Z5596,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z7147 u104 104),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4975 u117 117)⟩,⟨⟨Z1105,Z6032,Z1105,Z1105⟩,⟨Z2242,(R Z7588 u28 28),Z2242,Z2242⟩,Z3447,(R (R Z5111 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5325 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1461,(R Z6554 u28 28),Z1461,Z1461⟩,Z2507,Z3783⟩,⟨⟨Z626,Z5431,Z626,Z626⟩,⟨Z1712,Z6965,Z1712,Z1712⟩,Z2772,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨Z877,(R Z5663 u107 107),Z877,Z877⟩,⟨(R u7 Z1981 7),(R Z7222 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121),Z5015⟩,⟨⟨(R u7 Z1137 7),(R Z6130 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2258 12),Z7659,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3534,(R (R Z5153 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5196 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1203,Z6268,Z1203,Z1203⟩,⟨(R Z2319 u61 61),(R (R Z7746 u28 28) u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3619⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u126 Z1546 126),(R Z6668 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2610 u116 116),Z3854⟩,⟨⟨(R Z702 u80 80),(R Z5475 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1788,Z7016,Z1788,Z1788⟩,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z4906 u84 84)⟩,⟨⟨Z971,Z5772,Z971,Z971⟩,⟨Z2083,(R Z7354 u28 28),Z2083,Z2083⟩,(R u126 Z3208 126),(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5254 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1280 121),(R Z6340 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z7828 u116 116),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3708⟩,⟨⟨Z484,(R (R (R Z5384 u26 26) u90 90) u107 107),Z484,Z484⟩,⟨Z1600,Z6894,Z1600,Z1600⟩,Z2657,Z3879⟩,⟨⟨(R u71 Z746 71),(R Z5552 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,(R (R Z7072 u28 28) u80 80),Z1830,Z1830⟩,(R u121 Z2956 121),(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨(R Z1073 u117 117),(R Z5817 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2186,(R Z7512 u28 28),Z2186,Z2186⟩,Z3386,(R Z5089 u84 84)⟩⟩,⟨⟨⟨Z247,Z5301,Z247,Z247⟩,⟨Z1390,Z6460,Z1390,Z1390⟩,Z2458,Z3756⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1659,Z6928,Z1659,Z1659⟩,Z2682,(R (R Z4255 u26 26) u90 90)⟩,⟨⟨(R u1 Z827 1),(R Z5618 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u38 Z1929 38),(R Z7156 u116 116),(R u38 Z1929 38),(R u38 Z1929 38)⟩,(R u63 (R u57 Z3019 57) 63),Z4985⟩,⟨⟨Z1112,Z6052,Z1112,Z1112⟩,⟨(R u12 Z2246 12),(R (R Z7592 u28 28) u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3500,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z6564 u28 28) u116 116),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2535 121),Z3789⟩,⟨⟨(R Z647 u109 109),Z5437,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u38 Z1729 38),Z6975,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u62 (R u38 Z2789 38) 62),(R Z4340 u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5674 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z7253 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3094 u28 28) u64 64),(R Z5022 u107 107)⟩,⟨⟨(R u7 Z1145 7),Z6172,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u12 Z2262 12),(R Z7690 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3551,(R (R Z5160 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5172 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1161 71),Z6212,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7733 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3591⟩,⟨⟨(R u71 Z330 71),(R (R Z5338 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1490,Z6588,Z1490,Z1490⟩,Z2560,Z3805⟩,⟨⟨Z653,Z5447,Z653,Z653⟩,⟨Z1753,(R Z6982 u28 28),Z1753,Z1753⟩,(R u126 Z2816 126),Z4397⟩,⟨⟨Z938,Z5693,Z938,Z938⟩,⟨(R u7 Z1997 7),(R Z7276 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3123 u116 116) u128 128),Z5036⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5202 u26 26) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u120 Z1217 120),(R Z6288 u116 116),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7755 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3647⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u63 Z1560 63),Z6708,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2620,Z3862⟩,⟨⟨(R u7 Z710 7),(R Z5499 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7023,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u57 Z2939 57),(R Z4914 u84 84)⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R (R Z5790 u107 107) u109 109),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z7434 u28 28) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z5075 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z5279 u107 107),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1369,Z6368,Z1369,Z1369⟩,⟨Z2408,(R Z7852 u116 116),Z2408,Z2408⟩,Z3716⟩,⟨⟨Z493,(R (R (R Z5391 u26 26) u90 90) u109 109),Z493,Z493⟩,⟨(R Z1605 u127 127),(R Z6899 u116 116),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2663 u116 116),Z3884⟩,⟨⟨(R u12 Z764 12),(R (R Z5562 u109 109) u117 117),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u68 Z1859 68),(R Z7129 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2961 121),(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨Z1079,(R Z5843 u117 117),Z1079,Z1079⟩,⟨Z2198,(R (R Z7529 u28 28) u116 116),Z2198,Z2198⟩,Z3430,(R Z5097 u84 84)⟩⟩,⟨⟨⟨Z294,(R (R Z5315 u26 26) u90 90),Z294,Z294⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6484,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R Z2477 u64 64),Z3763⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R Z5422 u107 107),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,⟨(R u65 Z1694 65),(R (R Z6936 u28 28) u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2731,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R Z5628 u109 109) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1936 38),(R Z7178 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4994 u109 109)⟩,⟨⟨Z1125,Z6089,Z1125,Z1125⟩,⟨(R u12 Z2251 12),Z7615,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3508,(R Z5131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5179 u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1169 71),(R Z6226 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2297,(R Z7737 u28 28),Z2297,Z2297⟩,Z3610⟩,⟨⟨Z334,(R (R (R Z5344 u26 26) u90 90) u109 109),Z334,Z334⟩,⟨Z1498,Z6632,Z1498,Z1498⟩,Z2582,Z3824⟩,⟨⟨(R Z676 u30 30),(R Z5464 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1760 u102 102),(R Z6995 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u120 Z2857 120),(R Z4595 u107 107)⟩,⟨⟨Z958,(R (R Z5757 u107 107) u117 117),Z958,Z958⟩,⟨(R u71 Z2021 71),(R Z7288 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3197 126),Z5042⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5210,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1229 u84 84),(R (R Z6312 u28 28) u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2364 62),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3675⟩,⟨⟨(R u65 Z428 65),(R (R Z5375 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1574,Z6887,Z1574,Z1574⟩,Z2633,Z3868⟩,⟨⟨(R u7 Z719 7),Z5514,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7032 u116 116),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R (R u57 Z2948 57) u61 61),(R Z4919 u84 84)⟩,⟨⟨Z1044,(R Z5796 u107 107),Z1044,Z1044⟩,⟨Z2162,(R (R Z7449 u28 28) u80 80),Z2162,Z2162⟩,Z3333,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5287 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1375,Z6392,Z1375,Z1375⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),Z3733⟩,⟨⟨Z519,(R (R Z5397 u26 26) u90 90),Z519,Z519⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6911,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2669,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R u12 Z775 12),(R Z5589 u107 107),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1888,(R (R Z7135 u28 28) u116 116),Z1888,Z1888⟩,(R u62 (R u57 Z2966 57) 62),Z4959⟩,⟨⟨(R Z1100 u30 30),Z5942,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2210,(R Z7562 u116 116),Z2210,Z2210⟩,Z3443,(R (R Z5107 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5320 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6538 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3778⟩,⟨⟨Z620,Z5426,Z620,Z620⟩,⟨(R u65 Z1701 65),Z6953,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2741 u61 61),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),Z5638,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1949 38),(R Z7213 u116 116),(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u57 Z3034 57),(R Z5012 u107 107)⟩,⟨⟨Z1129,(R Z6112 u80 80),Z1129,Z1129⟩,⟨(R u12 Z2255 12),(R Z7649 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3525,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5193 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1175 71),Z6248,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2313,(R (R Z7743 u28 28) u104 104),Z2313,Z2313⟩,Z3615⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1536 126),(R Z6656 u104 104),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2605,Z3835⟩,⟨⟨(R Z699 u80 80),(R Z5469 u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1765,(R (R Z6999 u28 28) u116 116),Z1765,Z1765⟩,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z4659 u117 117)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5766 u109 109),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2035,(R Z7303 u80 80),Z2035,Z2035⟩,(R u126 Z3205 126),(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5229,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1276 121),(R (R Z6329 u80 80) u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),(R Z7767 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3694⟩,⟨⟨Z440,(R (R Z5380 u26 26) u90 90),Z440,Z440⟩,⟨Z1585,(R Z6891 u28 28),Z1585,Z1585⟩,Z2652,Z3876⟩,⟨⟨(R u7 Z725 7),(R Z5528 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,(R Z7058 u28 28),Z1823,Z1823⟩,(R u121 Z2953 121),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z1054,(R (R Z5803 u107 107) u117 117),Z1054,Z1054⟩,⟨Z2173,(R Z7483 u80 80),Z2173,Z2173⟩,Z3382,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5294 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1387,Z6428,Z1387,Z1387⟩,(R (R Z2452 u107 107) u127 127),Z3739⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5403 u26 26) u90 90),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6922 u28 28),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2676,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5608 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z7150 u116 116),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 (R u121 Z2996 121) 126),Z4979⟩,⟨⟨Z1106,Z6036,Z1106,Z1106⟩,⟨Z2243,(R Z7589 u28 28),Z2243,Z2243⟩,Z3451,(R Z5115 u84 84)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5327 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1464,(R Z6556 u28 28),Z1464,Z1464⟩,(R u57 Z2509 57),Z3784⟩,⟨⟨Z628,Z5433,Z628,Z628⟩,⟨(R u38 Z1723 38),Z6968,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u62 Z2777 62),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z897,Z5666,Z897,Z897⟩,⟨(R u7 Z1984 7),Z7223,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3071,(R Z5017 u117 117)⟩,⟨⟨(R u7 Z1139 7),(R Z6132 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2259,(R Z7671 u116 116),Z2259,Z2259⟩,Z3545,(R (R (R Z5157 u84 84) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5198 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1205 u56 56),Z6272,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2320 u61 61),(R Z7751 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3620⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1547 u90 90),Z6672,(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2611,Z3858⟩,⟨⟨Z703,(R Z5479 u107 107),Z703,Z703⟩,⟨Z1790,Z7018,Z1790,Z1790⟩,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z4908 u84 84)⟩,⟨⟨Z974,Z5774,Z974,Z974⟩,⟨(R u57 Z2086 57),(R (R Z7357 u28 28) u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3209 126),(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z5269 u109 109),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1341,(R (R Z6342 u80 80) u116 116),Z1341,Z1341⟩,⟨Z2401,(R Z7830 u116 116),Z2401,Z2401⟩,Z3710⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5385 u26 26) u90 90) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1601 u127 127),Z6895,(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2658,Z3880⟩,⟨⟨(R u71 Z748 71),(R Z5553 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1835,(R Z7078 u80 80),Z1835,Z1835⟩,(R u121 Z2957 121),(R (R (R Z4944 u26 26) u90 90) u109 109)⟩,⟨⟨(R Z1074 u117 117),(R (R Z5819 u109 109) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2187,(R Z7520 u116 116),Z2187,Z2187⟩,Z3388,(R Z5090 u84 84)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5303 u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1391,Z6464,Z1391,Z1391⟩,Z2461,Z3758⟩,⟨⟨(R u12 Z550 12),(R (R Z5410 u26 26) u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1663 1),Z6929,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2686,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5619 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1930 38),(R Z7158 u104 104),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u57 Z3020 57),Z4986⟩,⟨⟨Z1113,Z6056,Z1113,Z1113⟩,⟨Z2247,(R Z7593 u28 28),Z2247,Z2247⟩,Z3501,(R Z5122 u84 84)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R Z5332 u26 26) u90 90) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1475,Z6572,Z1475,Z1475⟩,(R u121 Z2541 121),Z3795⟩,⟨⟨(R Z649 u109 109),Z5438,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1740,Z6976,Z1740,Z1740⟩,(R u62 Z2790 62),(R Z4356 u117 117)⟩,⟨⟨(R Z913 u84 84),(R (R Z5676 u107 107) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),(R Z7254 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3097 u28 28) u64 64),(R Z5029 u109 109)⟩,⟨⟨(R u7 Z1146 7),Z6188,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2279,(R (R Z7692 u28 28) u104 104),Z2279,Z2279⟩,Z3572,(R (R Z5163 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5173 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1163 71),(R Z6216 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7734 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3593⟩,⟨⟨(R u71 Z331 71),(R (R Z5340 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1495,Z6592,Z1495,Z1495⟩,Z2572,Z3806⟩,⟨⟨Z654,Z5448,Z654,Z654⟩,⟨Z1754,Z6986,Z1754,Z1754⟩,Z2825,(R Z4408 u117 117)⟩,⟨⟨Z940,(R Z5754 u107 107),Z940,Z940⟩,⟨(R u71 Z2016 71),Z7279,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z3157 121) 126),Z5037⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5203 u26 26) u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u120 Z1223 120),Z6292,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2358 62),(R Z7756 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3649⟩,⟨⟨(R u65 Z418 65),(R (R Z5361 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u63 Z1563 63),Z6884,(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2623,Z3863⟩,⟨⟨(R u7 Z713 7),Z5509,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u67 67),Z7024,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u57 Z2940 57),(R Z4915 u84 84)⟩,⟨⟨Z1023,(R (R Z5791 u107 107) u109 109),Z1023,Z1023⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z7444 u28 28) u80 80),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5076 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z5281 u107 107) u117 117),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1372,Z6376,Z1372,Z1372⟩,(R u63 Z2411 63),Z3718⟩,⟨⟨(R u12 Z496 12),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1606,Z6900,Z1606,Z1606⟩,(R Z2664 u116 116),Z3885⟩,⟨⟨(R u12 Z770 12),Z5566,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7130 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u121 Z2962 121),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z1082,(R Z5853 u117 117),Z1082,Z1082⟩,⟨Z2200,(R Z7544 u116 116),Z2200,Z2200⟩,Z3434,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z5317 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6488 u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2480 u64 64),Z3764⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R Z5423 u109 109),(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,⟨(R u65 Z1695 65),(R Z6940 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2735,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z5630 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1937 38),(R (R Z7192 u28 28) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u63 (R u57 Z3031 57) 63),Z4995⟩,⟨⟨Z1126,Z6092,Z1126,Z1126⟩,⟨(R u12 Z2252 12),(R Z7630 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3509,(R Z5132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5183 u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1171 71),(R Z6236 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2304,(R Z7738 u28 28),Z2304,Z2304⟩,Z3611⟩,⟨⟨(R u7 Z336 7),(R (R Z5345 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1499,(R Z6636 u104 104),Z1499,Z1499⟩,Z2585,Z3825⟩,⟨⟨(R Z678 u30 30),Z5466,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1761 u102 102),(R (R Z6996 u28 28) u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u120 Z2858 120),(R Z4623 u109 109)⟩,⟨⟨Z961,(R Z5759 u107 107),Z961,Z961⟩,⟨(R u71 Z2022 71),Z7289,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3198 126),Z5049⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5212,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R Z6316 u80 80),Z1235,Z1235⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7763 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3677⟩,⟨⟨(R u65 Z430 65),(R (R Z5376 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1580,Z6888,Z1580,Z1580⟩,Z2634,Z3873⟩,⟨⟨(R u7 Z720 7),Z5515,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z7035,Z1818,Z1818⟩,(R u121 Z2949 121),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z1047,(R Z5797 u107 107),Z1047,Z1047⟩,⟨Z2164,(R (R Z7450 u28 28) u80 80),Z2164,Z2164⟩,Z3337,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5288 u109 109) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1378,Z6404,Z1378,Z1378⟩,(R (R Z2449 u107 107) u109 109),Z3735⟩,⟨⟨Z531,(R (R Z5398 u26 26) u90 90),Z531,Z531⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6913,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2670,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨(R u12 Z777 12),Z5591,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1897,Z7145,Z1897,Z1897⟩,(R u62 (R u57 Z2970 57) 62),Z4967⟩,⟨⟨(R Z1102 u30 30),Z6029,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2212,(R Z7564 u116 116),Z2212,Z2212⟩,Z3445,(R Z5109 u84 84)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z5321 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1447,(R (R Z6550 u28 28) u104 104),Z1447,Z1447⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3780⟩,⟨⟨Z621,(R Z5427 u117 117),Z621,Z621⟩,⟨(R u65 Z1703 65),(R Z6957 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2744 u61 61),(R (R (R Z4297 u26 26) u90 90) u117 117)⟩,⟨⟨Z859,(R Z5639 u117 117),Z859,Z859⟩,⟨(R u38 Z1950 38),(R Z7217 u28 28),(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u121 Z3046 121),(R Z5013 u109 109)⟩,⟨⟨(R u7 Z1132 7),Z6114,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2256,(R (R Z7650 u28 28) u116 116),Z2256,Z2256⟩,Z3528,(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5194 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1182,(R Z6256 u28 28),Z1182,Z1182⟩,⟨(R Z2316 u61 61),(R Z7744 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3616⟩,⟨⟨(R u7 Z343 7),(R (R Z5350 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1541 126),Z6661,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2607 u116 116),Z3837⟩,⟨⟨(R Z700 u80 80),Z5471,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1773,Z7003,Z1773,Z1773⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z4679 u117 117)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5768,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u38 Z2041 38),(R Z7322 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u126 Z3206 126),(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5239 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z6332 u80 80) u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2390 126),(R (R Z7768 u28 28) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3696⟩,⟨⟨(R u12 Z453 12),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1590,Z6892,Z1590,Z1590⟩,Z2655,Z3877⟩,⟨⟨(R u71 Z742 71),Z5549,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1824,Z7064,Z1824,Z1824⟩,(R u121 Z2954 121),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨Z1070,(R Z5809 u107 107),Z1070,Z1070⟩,⟨Z2183,(R Z7491 u28 28),Z2183,Z2183⟩,Z3384,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5298,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1388,(R Z6432 u104 104),Z1388,Z1388⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),Z3741⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6923,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2680,Z4197⟩,⟨⟨(R u1 Z823 1),Z5610,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1925 38),(R Z7153 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4982 u107 107)⟩,⟨⟨Z1107,Z6040,Z1107,Z1107⟩,⟨Z2244,(R Z7590 u28 28),Z2244,Z2244⟩,Z3458,(R (R Z5118 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5328 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6560 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u57 Z2512 57),Z3786⟩,⟨⟨Z631,(R Z5435 u109 109),Z631,Z631⟩,⟨(R u38 Z1724 38),(R Z6972 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u62 (R u38 Z2780 38) 62),(R (R Z4308 u26 26) u90 90)⟩,⟨⟨Z909,Z5670,Z909,Z909⟩,⟨(R u7 Z1986 7),(R Z7249 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3092 u64 64),Z5019⟩,⟨⟨(R u7 Z1141 7),(R Z6162 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2260 12),(R Z7676 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3547,(R (R Z5158 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1206 u56 56),(R Z6276 u104 104),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2348,(R (R Z7752 u28 28) u116 116),Z2348,Z2348⟩,Z3642⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5356 u26 26) u90 90),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1553,(R Z6680 u104 104),Z1553,Z1553⟩,(R Z2612 u116 116),Z3859⟩,⟨⟨(R Z704 u80 80),Z5488,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1791,Z7019,Z1791,Z1791⟩,(R u57 Z2933 57),(R Z4909 u84 84)⟩,⟨⟨Z977,(R Z5775 u117 117),Z977,Z977⟩,⟨(R u57 Z2089 57),(R Z7359 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u126 Z3210 126) u128 128),(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z5271,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1358,(R (R Z6344 u80 80) u116 116),Z1358,Z1358⟩,⟨Z2402,Z7831,Z2402,Z2402⟩,Z3712⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1602 u127 127),(R Z6896 u104 104),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R Z2660 u116 116),Z3881⟩,⟨⟨(R u71 Z749 71),(R Z5557 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1846,Z7087,Z1846,Z1846⟩,(R u121 Z2958 121),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R Z1075 u117 117),(R Z5821 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2188,(R Z7523 u28 28),Z2188,Z2188⟩,Z3390,(R Z5092 u84 84)⟩⟩,⟨⟨⟨Z284,(R Z5308 u117 117),Z284,Z284⟩,⟨Z1392,Z6468,Z1392,Z1392⟩,Z2463,Z3759⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u1 Z1672 1),Z6931,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2689 u56 56),(R (R Z4263 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5623 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1931 38),Z7160,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u57 Z3021 57),(R Z4987 u117 117)⟩,⟨⟨Z1114,(R Z6062 u28 28),Z1114,Z1114⟩,⟨Z2248,(R Z7594 u28 28),Z2248,Z2248⟩,Z3503,(R Z5128 u84 84)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5333 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1484,Z6576,Z1484,Z1484⟩,(R u121 Z2542 121),Z3799⟩,⟨⟨(R Z650 u109 109),Z5441,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1741,(R Z6977 u104 104),Z1741,Z1741⟩,(R u62 (R u38 Z2792 38) 62),(R Z4387 u107 107)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5678 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z7255 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3118 u116 116) u128 128),(R Z5031 u109 109)⟩,⟨⟨(R u7 Z1148 7),(R Z6196 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,(R Z7694 u28 28),Z2280,Z2280⟩,Z3575,(R (R Z5165 u84 84) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23962 ok23962)
