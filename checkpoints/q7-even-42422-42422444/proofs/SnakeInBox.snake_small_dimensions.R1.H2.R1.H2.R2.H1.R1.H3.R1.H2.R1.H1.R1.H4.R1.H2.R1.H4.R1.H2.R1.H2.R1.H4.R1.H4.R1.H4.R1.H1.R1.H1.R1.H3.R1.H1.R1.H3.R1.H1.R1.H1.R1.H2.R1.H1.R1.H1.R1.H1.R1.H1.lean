import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38458 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954848891969896476) (lf 130854232637544) (lf 57349)) (node (lf 123705863938193) (lf 1080958476085542956) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295802051) (lf 126458467762266) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720846502) (lf 134704671424600) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 352267) (lf 14630838362) (lf 352267) (lf 352267)) (node (lf 12416508041) (lf 954862084163272756) (lf 12416508041) (lf 12416508041)) (node (lf 8707854107422429315212) (lf 134699302060040) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 6125039683181291503624) (lf 2007219) (lf 2007219))) (node (node (lf 83417800140907063963435012) (lf 1035911484024471576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 1080987063388209206) (lf 11879702701) (lf 11879702701)) (node (lf 135254830104726) (lf 1130507970141470742) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 855765297221812244) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576584) (lf 954848888547098652) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34088820293658) (lf 9150611986836148224064) (lf 34088820293658) (lf 34088820293658)) (node (lf 1008928926708908190) (lf 134701180911652) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 7969876233336327274528) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597573) (lf 1116987274648551468) (lf 1071975465952673872) (lf 1597573)) (node (lf 3422871587) (lf 8855392013067104190508) (lf 3422871587) (lf 3422871587)) (node (lf 1468216364241534982) (lf 9150666047623862812768) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 16175177933) (lf 134703328313412) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552835717) (lf 1080990363466727526) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994736881380184383498) (lf 1026919678201331764) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 130856783569098) (lf 138001058463756) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023543) (lf 7969849198544423469064) (lf 2023543) (lf 2023543))) (node (node (lf 6641530511650192507012) (lf 112160387203096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497320592) (lf 864793390150582330) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2040025) (lf 134701985955866) (lf 2040025) (lf 2040025)) (node (lf 3211535) (lf 999900282278887444) (lf 3211535) (lf 3211535))) (node (node (lf 17594132414484) (lf 8265060165114212745244) (lf 17594132414484) (lf 17594132414484)) (node (lf 864796144299262110) (lf 119860458373196) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9445746397716005191840) (lf 137999850012710) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244369) (lf 101166210400294) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 116553870131211) (lf 2483200005) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 1116987273641803820) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 131956831289446) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 134703731048522) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 8264843990133075312664) (lf 1695879) (lf 1695879)) (node (lf 26391299309580) (lf 102261695397942) (lf 26391299309580) (lf 26391299309580)) (node (lf 14295916691) (lf 1103473178103300116) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 8191020978444014092300) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143619768341) (lf 8855464059666025971736) (lf 18143619768341) (lf 18143619768341)) (node (lf 29140413874196) (lf 8855446063959214129210) (lf 29140413874196) (lf 29140413874196)) (node (lf 51683154018330) (lf 1103473178908606496) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195163) (lf 101165136740374) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 8855446047466539712540) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744817) (lf 8486484175180238897236) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 138000118448170) (lf 1876069) (lf 1876069)) (node (lf 3342697) (lf 855777392386883626) (lf 3342697) (lf 3342697)))) (node (node (node (lf 319495) (lf 12886007872) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 8412553066105004310580) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 1130494775062216712) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153054011731837104) (lf 138004682096744) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10134659219) (lf 810731499434704920) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 1008922871206674486) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 1130525562193559572) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018097) (lf 765688907835981836) (lf 17249018097) (lf 17249018097))) (node (node (lf 88520954929289) (lf 8264916049926136627228) (lf 88520954929289) (lf 88520954929289)) (node (lf 531458844581576726) (lf 8412670166292385923136) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14832804045) (lf 1130525562998865952) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 747685503771656224) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293663) (lf 131951865233436) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624713411) (lf 126458065109076) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 138000521101360) (lf 61029942616135) (lf 61029942616135)) (node (lf 918817895927611416) (lf 909831590682116158) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 548869) (lf 1116978477548142603) (lf 7969903271426765963326) (lf 548869)) (node (lf 123708011454617) (lf 7527109346167288709164) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182403) (lf 9150666044325327929434) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642341) (lf 134706147819630) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 1080987063388209163) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589961) (lf 8265123228703135580212) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 1130484879725854732) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 7969714090555602108424) (lf 2023603) (lf 2023603))) (node (node (lf 99516339626131) (lf 10200989720) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686383) (lf 1080989262411497526) (lf 16174686383) (lf 16174686383)) (node (lf 66526426865689) (lf 137998776188950) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 720657309608706068) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 85769020948508) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078634) (lf 126456722931776) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332689952801) (lf 137999715991588) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342661) (lf 828753601907441700) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 954862086109429812) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 9150566939844758159404) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 8855473108646722584676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906480301) (lf 1130525565414785092) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828891648401540) (lf 131948912394251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082649251) (lf 8855473082258443518004) (lf 102816082649251) (lf 102816082649251)) (node (lf 1513271052884099148) (lf 1130514566540247052) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16712130791) (lf 5903624713299868942348) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957683957892) (lf 8855392002071987912728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 9150503897146556252218) (lf 3557187603) (lf 3557187603)) (node (lf 123709622493337) (lf 138001460477978) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326223) (lf 720658405899059222) (lf 3326223) (lf 3326223))) (node (node (lf 88521223348365) (lf 112160655638556) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935485086) (lf 1026932872340865100) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 134701315325990) (lf 1859683) (lf 1859683)) (node (lf 3178841) (lf 999900283486847014) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000343173) (lf 131950455947318) (lf 10000343173) (lf 10000343173)) (node (lf 15369281699) (lf 136350985551916) (lf 15369281699) (lf 15369281699)) (node (lf 113813212455107) (lf 16643981418) (lf 113813212455107) (lf 113813212455107)) (node (lf 1974385) (lf 138002266128458) (lf 1974385) (lf 1974385))) (node (node (lf 927837191354318982) (lf 9150287705672744402968) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292621) (lf 1008911876090232886) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 1130500273425743892) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 765688905285713932) (lf 2056411) (lf 2056411))) (node (node (lf 48930482233367) (lf 8855473066865280729112) (lf 48930482233367) (lf 48930482233367)) (node (lf 101716973625493) (lf 1035930175990972474) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675210) (lf 1130500274231050272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326235) (lf 101165807435802) (lf 3326235) (lf 3326235))) (node (node (lf 4228112407) (lf 1026906484061798428) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 8486511196778003169364) (lf 141300197630113) (lf 141300197630113)) (node (lf 57181383442468) (lf 138000118644778) (lf 57181383442468) (lf 57181383442468)) (node (lf 3309935) (lf 8191264189316566958122) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 13690830859) (lf 1368199) (lf 1368199)) (node (lf 1324087979878400006) (lf 8043645206227906461748) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 42336164282380) (lf 134702523547656) (lf 42336164282380) (lf 42336164282380)) (node (lf 140753663525040) (lf 6272523563778688778248) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14161207443) (lf 8412526029114077249560) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 1080980466318344246) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 1130534358286712852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952513) (lf 855785093665898508) (lf 17248952513) (lf 17248952513))) (node (node (lf 88520954912905) (lf 94568469331996) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622745) (lf 9150539929242110165056) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 1130534359092019232) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 855785095008075808) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293657) (lf 8043591158634331406380) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 9150666041026793046100) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 134701986414640) (lf 61029808365607) (lf 61029808365607)) (node (lf 1026904286984699928) (lf 104465953521726) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 548875) (lf 954857688062918700) (lf 8191327254005001420868) (lf 548875)) (node (lf 8265006124671624773784) (lf 864785693569187884) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15369674949) (lf 1026943867457142880) (lf 15369674949) (lf 15369674949)) (node (lf 61030076801067) (lf 1130514569895690302) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 9887797121271134789642) (lf 15033171979) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 101166211170440) (lf 119858847760436) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 1103472078054785036) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 99516339658901) (lf 8412580072309605793816) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686381) (lf 1080990361923141686) (lf 16174686381) (lf 16174686381)) (node (lf 1549304248956297240) (lf 1130525562327777302) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3326217) (lf 828752501322055700) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 7527109337371195686940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 9150666030031676768320) (lf 1564735) (lf 1564735)) (node (lf 53332622835744) (lf 1130500274633703462) (lf 53332622835744) (lf 53332622835744)) (node (lf 3260743) (lf 855785095276511268) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 1080962874132037643) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 123156845821996) (lf 12013887651) (lf 12013887651)) (node (lf 1605768) (lf 1117018059967381604) (lf 1605768) (lf 1605768)) (node (lf 62129856929871) (lf 16442327110) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647199) (lf 1117024658043895920) (lf 647199) (lf 647199)) (node (lf 102266125508770) (lf 12080463924) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 66528440295513) (lf 6493920523659648335884) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84022336846697872777953286) (lf 119856968712216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 9150539925943575281722) (lf 12550840499) (lf 12550840499)) (node (lf 16711950553) (lf 16844980250) (lf 16711950553) (lf 16711950553)) (node (lf 3277077) (lf 7010483406417541988374) (lf 3277077) (lf 3277077))) (node (node (lf 120957017759892) (lf 954848890023739420) (lf 120957017759892) (lf 120957017759892)) (node (lf 4362584112) (lf 8855473095452583051340) (lf 4362584112) (lf 4362584112)) (node (lf 7181492323) (lf 1103478677137915946) (lf 7181492323) (lf 7181492323)) (node (lf 3211615) (lf 855775195645329446) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074117765) (lf 442379) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 1008905279020384308) (lf 12148121765) (lf 12148121765)) (node (lf 981897982156300482) (lf 1130484879457419272) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129454063665) (lf 16845176912) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715081) (lf 7084324427007554584600) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577741) (lf 954875276826345526) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734814781461) (lf 1103489670777962516) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056413) (lf 909804095509053452) (lf 2056413) (lf 2056413))) (node (node (lf 48929945329673) (lf 1116976278525526040) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098977826827436180) (lf 1116994970223198266) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1126021967331868874) (lf 1130507970812559392) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277089) (lf 909820588183601178) (lf 3277089) (lf 3277089))) (node (node (lf 12819112095) (lf 1035913683316555804) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231053472) (lf 8486529211176512684116) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 130307497435301) (lf 1103486374122078256) (lf 130307497435301) (lf 130307497435301)) (node (lf 136348502523915) (lf 972878686393663536) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 145136138895364) (lf 116555346771979) (lf 145136138895364) (lf 145136138895364)) (node (lf 15503515811) (lf 8412634130898297126964) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849485) (lf 1103489669972656136) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 5903624711100845686792) (lf 811091) (lf 811091))) (node (node (lf 29139004465171) (lf 9150395792063801491480) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040583343) (lf 1035947767908483126) (lf 16040583343) (lf 16040583343)) (node (lf 16577667223) (lf 1130493676490096662) (lf 16577667223) (lf 16577667223)) (node (lf 3187075) (lf 855760899712466956) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 8412526031313100505116) (lf 119307280490633) (lf 119307280490633)) (node (lf 16711688377) (lf 9150566950839874437184) (lf 16711688377) (lf 16711688377)) (node (lf 1576312102422429726) (lf 1130496975964553252) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3178801) (lf 101165807829024) (lf 3178801) (lf 3178801))) (node (node (lf 10625756967207516225560) (lf 9150395803058917769260) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 55531042086981) (lf 1008926170412744794) (lf 55531042086981) (lf 55531042086981)) (node (lf 4353927054535982596134) (lf 134702926594110) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 1116976279532273688) (lf 130854232637510) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973791243) (lf 130849266532422) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 112161729380396) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1035951066711900256) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320978986) (lf 134702925938750) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 112710479126669) (lf 1080989262411497483) (lf 112710479126669) (lf 112710479126669)) (node (lf 58826892337187) (lf 8855446060660679245876) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 1130496974353940492) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 101164197216264) (lf 2040053) (lf 2040053))) (node (node (lf 99516339626117) (lf 7822338305145354944536) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460881) (lf 1117024657037197366) (lf 12953460881) (lf 12953460881)) (node (lf 14564368537) (lf 137999446966298) (lf 14564368537) (lf 14564368537)) (node (lf 3260685) (lf 101165002440724) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 8043645193033766928412) (lf 18143888236557) (lf 18143888236557)) (node (lf 1432179870104207390) (lf 8486457149184428113996) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 123709890961569) (lf 134701315047462) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260747) (lf 828755801064947750) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 12080021515) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 125355869110316) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 136354743648356) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 16442523718) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433745) (lf 16643981323) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 918836583665713206) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 1103469879568367636) (lf 6107586579) (lf 6107586579)) (node (lf 8121024600) (lf 666609715362562060) (lf 8121024600) (lf 8121024600))) (node (node (lf 10671562903) (lf 9150593950447406153752) (lf 10671562903) (lf 10671562903)) (node (lf 12550824083) (lf 8855419042361449857082) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905947) (lf 16845176858) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 828753600967917590) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 981870487788011548) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 13691076684) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 1130511270018580522) (lf 15369789603) (lf 15369789603)) (node (lf 3178857) (lf 972878685991010346) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221798021) (lf 954868679756480523) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 1080962874132054068) (lf 15369412773) (lf 15369412773)) (node (lf 119860593516738) (lf 1130491476527284232) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129386946608) (lf 134705073422430) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1204243) (lf 774702705905336344) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907596) (lf 1080976068271767606) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734747664404) (lf 134700107169812) (lf 46734747664404) (lf 46734747664404)) (node (lf 2007277) (lf 7010483400919983849484) (lf 2007277) (lf 2007277))) (node (node (lf 88520954929301) (lf 136349643374616) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 136351925076026) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 137999447277600) (lf 14832853149) (lf 14832853149)) (node (lf 3227941) (lf 882809985133166618) (lf 3227941) (lf 3227941))) (node (node (lf 14966841503) (lf 1080949679992946716) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 125358553464916) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 138000521019440) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 810731504870522904) (lf 96764003221552) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1187977) (lf 14227767307) (lf 1187977) (lf 1187977)) (node (lf 12416508069) (lf 8043735278220454035508) (lf 12416508069) (lf 12416508069)) (node (lf 1062970472097464516) (lf 1130514566271811592) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023669) (lf 828744803935240200) (lf 2023669) (lf 2023669))) (node (node (lf 46732801155093) (lf 954846689523843096) (lf 46732801155093) (lf 46732801155093)) (node (lf 167130062790700) (lf 14630469686) (lf 167130062790700) (lf 167130062790700)) (node (lf 122060287918230) (lf 1130500273559961622) (lf 122060287918230) (lf 122060287918230)) (node (lf 3252619) (lf 1071933684510949388) (lf 3252619) (lf 3252619))) (node (node (lf 119309428007049) (lf 98966515908636) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576115739) (lf 9150593972437638709312) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321423) (lf 138001058660388) (lf 15101321423) (lf 15101321423)) (node (lf 3309873) (lf 855771895499833376) (lf 3309873) (lf 3309873))) (node (node (lf 88521223381137) (lf 981879282806997036) (lf 88521223381137) (lf 88521223381137)) (node (lf 11953940561512599404548) (lf 8855464095949909688410) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108016365720846502) (lf 16845832262) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 774704906874748956) (lf 12348883024) (lf 774704906874748956) (lf 774704906874748956)))))) (node (node (node (node (node (lf 90117) (lf 981870486713761803) (lf 882809985267433534) (lf 90117)) (node (lf 123708011454621) (lf 1116987273641377836) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369543875) (lf 1080983764853407834) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 138003206307928) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 12416589989) (lf 8855392017465150701620) (lf 12416589989) (lf 12416589989)) (node (lf 1062970472097415308) (lf 137997836943368) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056439) (lf 828750301493461000) (lf 2056439) (lf 2056439))) (node (node (lf 83418980732527781374738436) (lf 83569997692952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 15033172022) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1103489670912180246) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 828750302298767380) (lf 3326211) (lf 3326211))) (node (node (lf 7969822190145161560200) (lf 1008892084880850972) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34088820228122) (lf 125357211287616) (lf 34088820228122) (lf 34088820228122)) (node (lf 1843297) (lf 1103500666968145956) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 8191237162221244547104) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 11543085067) (lf 130849266532432) (lf 1204359)) (node (lf 6644097059) (lf 9150539918246993887276) (lf 6644097059) (lf 6644097059)) (node (lf 12027736546106338197510) (lf 131956428636256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177901) (lf 138001863196740) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552966797) (lf 1117019160485757030) (lf 112711552966797) (lf 112711552966797)) (node (lf 10994736881380117200906) (lf 8855464075059188760628) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192781) (lf 1130507969470382092) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 1071931485487693832) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822122132367603810436) (lf 8265096191712208519192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 8855301948771138011194) (lf 1466419) (lf 1466419)) (node (lf 1777817) (lf 138000520839194) (lf 1777817) (lf 1777817)) (node (lf 3244303) (lf 101165002719252) (lf 3244303) (lf 3244303))) (node (node (lf 17594132414476) (lf 8412634117704157593628) (lf 17594132414476) (lf 17594132414476)) (node (lf 105565935583406) (lf 1008918473831350348) (lf 105565935583406) (lf 105565935583406)) (node (lf 1153045214564941984) (lf 1103500667102363686) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260753) (lf 909828290939273254) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630683653) (lf 123151745204235) (lf 4630683653) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 11543593004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979607107) (lf 136354877866086) (lf 58829979607107) (lf 58829979607107)) (node (lf 131957436039342) (lf 138002265931850) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433759) (lf 8412417942723020161048) (lf 1433759) (lf 1433759)) (node (lf 24741830492172) (lf 1080966172666970166) (lf 24741830492172) (lf 24741830492172)) (node (lf 1794259) (lf 1130494775867523092) (lf 1794259) (lf 1794259)) (node (lf 9445854497302812229816) (lf 666609717644263436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 13745439023113) (lf 9150611964845915668504) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557064724) (lf 123157785346106) (lf 3557064724) (lf 3557064724)) (node (lf 50033282596890) (lf 1130494776672829472) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244315) (lf 972878684648833046) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 9150593952646429409308) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 981901274113589332) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731139264549) (lf 1103500667370799146) (lf 57731139264549) (lf 57731139264549)) (node (lf 3211631) (lf 7969849217236121141290) (lf 3211631) (lf 3211631)))) (node (node (node (lf 581639) (lf 12885426187) (lf 581639) (lf 581639)) (node (lf 125906229436549) (lf 837768493851426868) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 1130496974085505032) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124990128) (lf 5460866824533992112136) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12013707411) (lf 7527082313574408159256) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 1026937269984591926) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 134700107366420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249018081) (lf 7969759128750899150860) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715631349911) (lf 8412490002516081475612) (lf 101715631349911) (lf 101715631349911)) (node (lf 531454995955236886) (lf 8486457142587358347328) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14832803997) (lf 134700912672800) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 7969741125347505913888) (lf 3260711) (lf 3260711))) (node (node (lf 35736342732825) (lf 136349911810076) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 1080980466318524500) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 1103500667773452336) (lf 61029942616103) (lf 61029942616103)) (node (lf 954846692946640920) (lf 104465953325118) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 548871) (lf 10469212171) (lf 972881979022901310) (lf 548871)) (node (lf 123708011454609) (lf 8043618180232095678508) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295867589) (lf 131956025983066) (lf 14295867589) (lf 14295867589)) (node (lf 1621357445551800420) (lf 138004682702958) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9887652997285959254020) (lf 1117015860944044043) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 828759099600830600) (lf 8412697181293080428596) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 1130485979237498892) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 720650714149552136) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670547) (lf 8855274908481676066840) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 1117018059967332406) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769369) (lf 1103492969447112726) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 7969714097152671875092) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 1080949679992520732) (lf 50031738740763) (lf 50031738740763)) (node (lf 137451705688242) (lf 1080969471202246720) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332287299617) (lf 1130534359360454692) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162439) (lf 7010510435711887654948) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 1008905281637974068) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 119858310889516) (lf 12013838499) (lf 12013838499)) (node (lf 14564237449) (lf 9150621013826612281444) (lf 14564237449) (lf 14564237449)) (node (lf 1080994217999302828) (lf 134703328591940) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 918828892453732493) (lf 136348502524010) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 837765199746654370) (lf 9150620987438333214772) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12396716473473078771788) (lf 134699570298892) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2040055) (lf 6051198665889813790732) (lf 2040055) (lf 2040055))) (node (node (lf 7822230220957885309060) (lf 9150539907251877609496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 112162668904506) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 138001863180314) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 855766396733440022) (lf 3178773) (lf 3178773))) (node (node (lf 121506840682645) (lf 8265096193911231774748) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015844126878) (lf 8855464088253328293964) (lf 105015844126878) (lf 105015844126878)) (node (lf 6913040483) (lf 137999850209318) (lf 6913040483) (lf 6913040483)) (node (lf 3227993) (lf 101166210678822) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074084997) (lf 136348502523958) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499043) (lf 864790088797044788) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410282221763) (lf 136355548954736) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913489) (lf 1130534361910591562) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940489) (lf 85772107743256) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577771) (lf 1026926274868150326) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569875) (lf 134702523645972) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 101164465209356) (lf 2056379) (lf 2056379))) (node (node (lf 48929945346057) (lf 9150620972045170425880) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296319140) (lf 8855473085556978401338) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1126021967399051474) (lf 134702523744288) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178785) (lf 855771894291628058) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 8855464061865049227292) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 1008922871877861460) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 55531914428452) (lf 1130534359763107882) (lf 55531914428452) (lf 55531914428452)) (node (lf 3252619) (lf 93465468338218) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 981901273039798283) (lf 1122313) (lf 1122313)) (node (lf 1324114368157466630) (lf 9150449850652492824628) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 43985633050636) (lf 138001058430984) (lf 43985633050636) (lf 43985633050636)) (node (lf 974947) (lf 6493884492663606050824) (lf 974947) (lf 974947))) (node (node (lf 945853788350218387) (lf 8486313005409049673752) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16040452267) (lf 1117009263874179126) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 137998775828502) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248821441) (lf 101164465651724) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715631349909) (lf 810733698457960476) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622837) (lf 116561118134336) (lf 16711622837) (lf 16711622837)) (node (lf 12913153249393756454942) (lf 1103473179177041956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195179) (lf 882806692772347936) (lf 3195179) (lf 3195179))) (node (node (lf 10625612834976808796184) (lf 8264952087519248678956) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1017928978064244931) (lf 131955623329876) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 65428391780423) (lf 138000521297968) (lf 65428391780423) (lf 65428391780423)) (node (lf 1035911486239457304) (lf 1071961177267748926) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 286739) (lf 954857684640038923) (lf 1071964470836527172) (lf 286739)) (node (lf 8265006124671624773776) (lf 105564659515436) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295801989) (lf 8855464099248444571744) (lf 14295801989) (lf 14295801989)) (node (lf 61030076604459) (lf 138001460625470) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95117487743109) (lf 1035953267681312868) (lf 95117487743109) (lf 95117487743109)) (node (lf 101166882275464) (lf 8412724202890844700724) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 1130493675819008012) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 6494019600652427411464) (lf 1859763) (lf 1859763))) (node (node (lf 117108525703317) (lf 8855301930079440338968) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751766673) (lf 15435874358) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 134700241584150) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 8043618171436002656284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 131954281152576) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332220182560) (lf 134702523793446) (lf 53332220182560) (lf 53332220182560)) (node (lf 3293511) (lf 101166076461092) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 1116991672695062580) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 8486529189186280128556) (lf 15235113123) (lf 15235113123)) (node (lf 14497120392) (lf 15301689444) (lf 14497120392) (lf 14497120392)) (node (lf 62129856897103) (lf 16844980294) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1216014782356865030) (lf 16107044871) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 102266259726498) (lf 9150666023434607001652) (lf 102266259726498) (lf 102266259726498)) (node (lf 6107603027) (lf 1103464382010146836) (lf 6107603027) (lf 6107603027)) (node (lf 66528373178456) (lf 828743704692031500) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10256524826167014998022) (lf 8412724187497681911832) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170915) (lf 116560715481146) (lf 12148170915) (lf 12148170915)) (node (lf 15101272217) (lf 138003205521434) (lf 15101272217) (lf 15101272217)) (node (lf 3293461) (lf 720658408449245206) (lf 3293461) (lf 3293461))) (node (node (lf 120957017759884) (lf 8855392004271011168284) (lf 120957017759884) (lf 120957017759884)) (node (lf 4362584096) (lf 9150621000632472748108) (lf 4362584096) (lf 4362584096)) (node (lf 7181459523) (lf 1130500274902138922) (lf 7181459523) (lf 7181459523)) (node (lf 3277151) (lf 792726999885283370) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 1116994971229945914) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 1026919677798301748) (lf 11611185285) (lf 11611185285)) (node (lf 113263389532354) (lf 1103464381204840456) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129789796432) (lf 134706147213392) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 11879456905) (lf 7822194189957278826520) (lf 11879456905) (lf 11879456905)) (node (lf 130303739076749) (lf 1026932871938015286) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 1130511268542185492) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105589) (lf 76971182866444) (lf 2105589) (lf 2105589))) (node (node (lf 48930482233353) (lf 10201415704) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098979476296204436) (lf 12483117114) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101305051) (lf 1103489671583268896) (lf 15101305051) (lf 15101305051)) (node (lf 3326241) (lf 104465953177626) (lf 3326241) (lf 3326241))) (node (node (lf 14966595743) (lf 8855473069064303984668) (lf 14966595743) (lf 14966595743)) (node (lf 1153027619828400288) (lf 1026937270387376212) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1099008066820260036) (lf 1130507971886301232) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 702645113813434392) (lf 1071957878195994672) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 145137145552902) (lf 1117009264881107028) (lf 145137145552902) (lf 145137145552902)) (node (lf 15503581351) (lf 918833287144243252) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871693) (lf 134699301781512) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 828743704423596040) (lf 811059) (lf 811059))) (node (node (lf 46732801122323) (lf 98966247473176) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 119853881704502) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967005335) (lf 1130494776001740822) (lf 14967005335) (lf 14967005335)) (node (lf 3195139) (lf 7453340366678639755276) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007061) (lf 810733701947621404) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622809) (lf 119859653066816) (lf 16711622809) (lf 16711622809)) (node (lf 15101321435) (lf 1103478676735262756) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 972878685319921696) (lf 3211569) (lf 3211569))) (node (node (lf 88521357631641) (lf 98967589650476) (lf 88521357631641) (lf 88521357631641)) (node (lf 46734412128261) (lf 123159932829786) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407143526567) (lf 138001461477438) (lf 131407143526567) (lf 131407143526567)) (node (lf 1116976278524854283) (lf 111063023288394) (lf 1116976278524854283) (lf 1116976278524854283))))) (node (node (node (node (lf 1106053) (lf 1035922481355735084) (lf 999910174259544138) (lf 1106053)) (node (lf 2617548835) (lf 8265096202707324796972) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 8855473106447699329120) (lf 125907840311429) (lf 125907840311429)) (node (lf 60480320782378) (lf 138001460822078) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 112711552868493) (lf 1117018060974129252) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 9150593965840568942644) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1103478675124649996) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 972878683709308936) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 8412634115505134338072) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174817457) (lf 16107044918) (lf 16174817457) (lf 16174817457)) (node (lf 1843417) (lf 137999715434522) (lf 1843417) (lf 1843417)) (node (lf 3293453) (lf 909828289731313684) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 8412580074508629049372) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432179320012849182) (lf 954875278302806092) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 141302345441441) (lf 137999849930790) (lf 141302345441441) (lf 141302345441441)) (node (lf 3342667) (lf 828759099599880230) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409392645) (lf 112159246352438) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 9150620983040286703660) (lf 55528894275619) (lf 55528894275619)) (node (lf 50032947060803) (lf 1080990361923174502) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192058031) (lf 16845176902) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695889) (lf 6346382606463792283672) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 981886979388424246) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 1130491477332590612) (lf 1745107) (lf 1745107)) (node (lf 141303956299961) (lf 7453151215494289850380) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10671546515) (lf 123155503644696) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 9150566947541339553850) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 138004682096666) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 747680008495218710) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 8412724189696705167388) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 9150666036628746534988) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 138000118366250) (lf 15504007363) (lf 15504007363)) (node (lf 3211625) (lf 101166479114282) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1105927) (lf 1008911876090232839) (lf 1105927) (lf 1105927)) (node (lf 15369281669) (lf 1116991671687888948) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 1103472077786349576) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 138003608305758) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1543675923) (lf 8855211858086892765208) (lf 1543675923) (lf 1543675923)) (node (lf 1062944631225090188) (lf 1117004865827602486) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48384216432660) (lf 137998642053140) (lf 48384216432660) (lf 48384216432660)) (node (lf 2007261) (lf 738667311682322444) (lf 2007261) (lf 2007261))) (node (node (lf 84122774184073) (lf 6641602571436743295004) (lf 84122774184073) (lf 84122774184073)) (node (lf 65425170161703) (lf 8265060184905422045248) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101305045) (lf 1130514567882424352) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 828752502127362080) (lf 3309861) (lf 3309861))) (node (node (lf 999903581619609750) (lf 1116978477548781596) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 5570601027) (lf 1035944469642133588) (lf 5570601027) (lf 5570601027)) (node (lf 1099008066820014244) (lf 1103492971191943216) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 83571943850008) (lf 972874283515314224) (lf 83571943850008) (lf 83571943850008)))) (node (node (node (lf 1253513) (lf 119855827992666) (lf 1253513) (lf 1253513)) (node (lf 11208532105) (lf 8265096207105371308084) (lf 11208532105) (lf 11208532105)) (node (lf 990904631520952460) (lf 134699301863432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056437) (lf 7010438362724686807048) (lf 2056437) (lf 2056437))) (node (node (lf 29139004465157) (lf 981868287690719256) (lf 29139004465157) (lf 29139004465157)) (node (lf 167133284016172) (lf 1026943867054456886) (lf 167133284016172) (lf 167133284016172)) (node (lf 1108007568621060246) (lf 134702523662358) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3260675) (lf 5903633724897170210836) (lf 3260675) (lf 3260675))) (node (node (lf 6789122479188201341064) (lf 837755296490635292) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576050203) (lf 123158187999296) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 1130507971080994852) (lf 15101321375) (lf 15101321375)) (node (lf 3326257) (lf 7969849211738563002400) (lf 3326257) (lf 3326257))) (node (node (lf 106113677893785) (lf 1026915279751790636) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953940565910645915652) (lf 125358956118106) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130857387704486) (lf 138002266783818) (lf 130857387704486) (lf 130857387704486)) (node (lf 810733703893778460) (lf 130854232637520) (lf 810733703893778460) (lf 810733703893778460)))))) (node (node (node (node (node (lf 155653) (lf 85769020735499) (lf 909831583300108350) (lf 155653)) (node (lf 106113677861009) (lf 11543167020) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289283) (lf 1117012562409242714) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 138003608961118) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 1026943867054456843) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 9150539922645040398388) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 1130534357481406472) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 7010483398720960593928) (lf 2023651) (lf 2023651))) (node (node (lf 86321931657363) (lf 1080947480969265176) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 1035953265466703926) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 1130511268676403222) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 7010483405318030360596) (lf 3350935) (lf 3350935))) (node (node (lf 32437539397651) (lf 1026906483658768412) (lf 32437539397651) (lf 32437539397651)) (node (lf 32438948806682) (lf 1035933474525855808) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690018385) (lf 1130525563267301412) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195205) (lf 972865486348402720) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 98965106638900) (lf 1071975465952804952) (lf 1335431)) (node (lf 3615787041520735256611) (lf 116559775957036) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 1468229558381068294) (lf 136354475212896) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15906676941) (lf 134703328395332) (lf 15906676941) (lf 15906676941))) (node (node (lf 774704907479523460) (lf 15436144742) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816082665643) (lf 9150611980239078457396) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396716473473078771788) (lf 1130511268005314572) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8121147447) (lf 5534689831825006821388) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957885309074) (lf 8412670144302153367576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691421747) (lf 105565599039546) (lf 3691421747) (lf 3691421747)) (node (lf 16711884953) (lf 16845832218) (lf 16711884953) (lf 16711884953)) (node (lf 3260687) (lf 7969849205141493235732) (lf 3260687) (lf 3260687))) (node (node (lf 15944663597068) (lf 8486421093999130017820) (lf 15944663597068) (lf 15944663597068)) (node (lf 105565935583390) (lf 123158993305676) (lf 105565935583390) (lf 105565935583390)) (node (lf 1153045214564909216) (lf 1130522264866586662) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293521) (lf 101166210482214) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630814725) (lf 125353386082358) (lf 4630814725) (lf 4630814725)) (node (lf 11611185315) (lf 9150666019036560490540) (lf 11611185315) (lf 11611185315)) (node (lf 99739700883462732043010058) (lf 1117024657037197418) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317645164718) (lf 1130525565817438282) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695903) (lf 8486204919017992585240) (lf 1695903) (lf 1695903)) (node (lf 26391299260428) (lf 1116994970222805046) (lf 26391299260428) (lf 26391299260428)) (node (lf 1728707) (lf 1130496974890811412) (lf 1728707) (lf 1728707)) (node (lf 1121531563521802424) (lf 8781316788803793485836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48929945346069) (lf 125354526933016) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973740197) (lf 9150611983537613340730) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610379350219) (lf 1130496975696117792) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277083) (lf 101165136936982) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 123155772080156) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 119860995244116) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 1130525563669954602) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260783) (lf 8781505956480817807402) (lf 3260783) (lf 3260783)))) (node (node (node (lf 1122439) (lf 112157300195339) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 9150422829054728552500) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43985633099844) (lf 1103478674856214536) (lf 43985633099844) (lf 43985633099844)) (node (lf 1153054011731837104) (lf 6051162634893771505672) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161191059) (lf 8043591147639215128600) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 1035944469373550646) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 137998642249748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17249018049) (lf 765688909446594572) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307280507017) (lf 774704904928591900) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953526453) (lf 954868681233039424) (lf 12953526453) (lf 12953526453)) (node (lf 14832738461) (lf 137999447556128) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 7453250305681208459296) (lf 3309863) (lf 3309863))) (node (node (lf 53328528777241) (lf 810742494550982700) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 1117009263874359380) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 1103503966308384816) (lf 57731273252903) (lf 57731273252903)) (node (lf 1008889888475185176) (lf 972881985465417790) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 155659) (lf 810742499986800684) (lf 1071961172301643838) (lf 155659)) (node (lf 7084274890716363292816) (lf 9150422824656682041388) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 15369609413) (lf 136354072559706) (lf 15369609413) (lf 15369609413)) (node (lf 1621361844068098150) (lf 1130511271360757822) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 9887797112474035109892) (lf 15033171975) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101166882275492) (lf 981883681927544884) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449747535) (lf 137998104739852) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 6272631650169745866760) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283283) (lf 9150422813661565763608) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 15301640246) (lf 12953460909) (lf 12953460909)) (node (lf 1549304248956297300) (lf 1130514567211335702) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3260681) (lf 8191075026037589147668) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707987) (lf 1116978477548355612) (lf 50031738707987) (lf 50031738707987)) (node (lf 137451705688234) (lf 1116998268758081600) (lf 137451705688234) (lf 137451705688234)) (node (lf 53332622901328) (lf 1130496976098770982) (lf 53332622901328) (lf 53332622901328)) (node (lf 3211591) (lf 765702103586127908) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 1026919680147488820) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 1008900881645305900) (lf 15235063971) (lf 15235063971)) (node (lf 1769668) (lf 126459138850916) (lf 1769668) (lf 1769668)) (node (lf 1957999) (lf 1130534361507938372) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453707908) (lf 1106026) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 95669055742114) (lf 126455917625396) (lf 95669055742114) (lf 95669055742114)) (node (lf 1513271053890756686) (lf 1130525561656688652) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2023655) (lf 6124985642184786214924) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 8486457139288823463994) (lf 3959840803) (lf 3959840803)) (node (lf 14564368537) (lf 16844898330) (lf 14564368537) (lf 14564368537)) (node (lf 3195157) (lf 6125039690877872898070) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682637) (lf 8412670146501176623132) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 9150611993433217990732) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1103512761730449446) (lf 7181475939) (lf 7181475939)) (node (lf 3277145) (lf 1071957877524906022) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221568645) (lf 442375) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 918833285130797108) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 1130480481410842632) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913457) (lf 138003608223824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715085) (lf 6641602569237720039448) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 1035933474257109046) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 138001058529300) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 855760899175301132) (lf 2105595) (lf 2105595))) (node (node (lf 18143619751945) (lf 126454038577176) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098979476296319124) (lf 126456320278586) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1126021967399051466) (lf 138001058627616) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211553) (lf 101166210138138) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 9150611967044938924060) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231119024) (lf 8855446078252865290324) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57181383196708) (lf 134702523875376) (lf 57181383196708) (lf 57181383196708)) (node (lf 3187075) (lf 1071950177185366058) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188963496369373188) (lf 1008922871206674439) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1324114369164140550) (lf 105565196386356) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 130305886871749) (lf 1103486371437723656) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 828739306377019400) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 810731502924365848) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 14227767350) (lf 12819226791) (lf 12819226791)) (node (lf 16577716441) (lf 1103469879702585366) (lf 16577716441) (lf 16577716441)) (node (lf 1157561459784024256) (lf 1071957875780075532) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 119307817394325) (lf 7084360458003596869660) (lf 119307817394325) (lf 119307817394325)) (node (lf 136901614280857) (lf 8265123235300205346880) (lf 136901614280857) (lf 136901614280857)) (node (lf 12913153249393756454942) (lf 1130494776941264932) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 101165807747104) (lf 3244331) (lf 3244331))) (node (node (lf 10625756950164884652056) (lf 8412526040109193527340) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1613893) (lf 136353669906516) (lf 1613893) (lf 1613893)) (node (lf 65428391780391) (lf 1103512762401538096) (lf 65428391780391) (lf 65428391780391)) (node (lf 83571944275992) (lf 107764488208452) (lf 83571944275992) (lf 83571944275992))))) (node (node (node (node (lf 548883) (lf 981879282806915083) (lf 111056043720774) (lf 548883)) (node (lf 8265006124671624741008) (lf 918828889097732140) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15369543813) (lf 9150612004428334268512) (lf 15369543813) (lf 15369543813)) (node (lf 58830516477995) (lf 1103500668712976446) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112709673787525) (lf 125351439925259) (lf 112709673787525) (lf 112709673787525)) (node (lf 101166882259080) (lf 8486511179185817124916) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 1130494775330652172) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 855785093397463048) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235077) (lf 9150449835259330035736) (lf 117108257235077) (lf 117108257235077)) (node (lf 132504104607917) (lf 136347495776310) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777877) (lf 1103512760656707606) (lf 1777877) (lf 1777877)) (node (lf 3195149) (lf 828759098391920660) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935570974) (lf 136352327729216) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 123710025179297) (lf 138001058676774) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342663) (lf 855774093852000292) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 1116991671687872523) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1026915280154820652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1769608) (lf 9150666049822886068324) (lf 1769608) (lf 1769608)) (node (lf 1648379043718709326) (lf 134704670638150) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 1187975) (lf 16107044875) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (node (lf 5704933443) (lf 1130485979774369812) (lf 5704933443) (lf 5704933443)) (node (lf 8121139304) (lf 7010429357724455305228) (lf 8121139304) (lf 8121139304))) (node (node (lf 10256632915856606773254) (lf 8486511163792654336024) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 8265123232001670463546) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930329) (lf 138003608223770) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326229) (lf 7969714098252183502870) (lf 3326229) (lf 3326229))) (node (node (lf 120956816359564) (lf 9150539909450900865052) (lf 120956816359564) (lf 120956816359564)) (node (lf 35738289045536) (lf 126457528238156) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504023779) (lf 138001058709546) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 855785095679164458) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 12483354682) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 1035926877187260468) (lf 15369347237) (lf 15369347237)) (node (lf 119860593524939) (lf 1130485978969063432) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129789796400) (lf 138004682096720) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 11879587985) (lf 8043555118842196099096) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 1035940071326974006) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48384216547396) (lf 134700107087892) (lf 48384216547396) (lf 48384216547396)) (node (lf 2105581) (lf 1071933684510310412) (lf 2105581) (lf 2105581))) (node (node (lf 396330512580509704) (lf 9150666008041444212760) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 34638307680295) (lf 9150666026733141884986) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853205) (lf 1130511269347491872) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 12348686362) (lf 3178789) (lf 3178789))) (node (node (lf 12819095703) (lf 9150620974244193681436) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 8855464092651374805076) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 1103489672657010736) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 774702707851493400) (lf 7969849220534656024624) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 1122437) (lf 1117009263874179083) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 9150503893848021368884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 137997836664840) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 7969660047360073564168) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 864774695634255896) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 1080983764853276726) (lf 1450033) (lf 1450033)) (node (lf 16577716375) (lf 1130496975025029142) (lf 16577716375) (lf 16577716375)) (node (lf 3219847) (lf 7969849200743446724620) (lf 3219847) (lf 3219847))) (node (node (lf 101715631349897) (lf 8855247889082935050268) (lf 101715631349897) (lf 101715631349897)) (node (lf 1116998273120764056) (lf 8412724209487914467392) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 123710025195727) (lf 1130500274499485732) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 101165808025632) (lf 3244337) (lf 3244337))) (node (node (lf 106113677910173) (lf 918828887084285996) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505150469) (lf 8486529214475047567450) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726941351) (lf 134703329247300) (lf 135805726941351) (lf 135805726941351)) (node (lf 10200743943) (lf 1071967774337515594) (lf 10200743943) (lf 10200743943))))) (node (node (node (node (lf 1204357) (lf 94565113888779) (lf 1071967769371410506) (lf 1204357)) (node (lf 2885984291) (lf 8486457131592242069548) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 126458870415456) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830449360938) (lf 1103512763341062206) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 95118293049477) (lf 15301927012) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994520700901422022666) (lf 123157382692916) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16040714443) (lf 1130500272888872972) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 101164197412872) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 8486421091800106762264) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686353) (lf 16643981366) (lf 16174686353) (lf 16174686353)) (node (lf 16711950553) (lf 137999849668634) (lf 16711950553) (lf 16711950553)) (node (lf 3326221) (lf 101165002522644) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 9150449837458353291292) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 116561923440716) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564942040) (lf 1130514568285077542) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178833) (lf 855785095410728998) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 116553870131207) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338053) (lf 126455380754476) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829040083011) (lf 1117019159479009382) (lf 58829040083011) (lf 58829040083011)) (node (lf 131957436235982) (lf 134706147213382) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1302663) (lf 702645108377616408) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 1026922976333217846) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 1103472078591655956) (lf 14698586323) (lf 14698586323)) (node (lf 141303956054201) (lf 666609716033650700) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 711652314142883974) (lf 8486529178191163850776) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557179428) (lf 119859250413626) (lf 3557179428) (lf 3557179428)) (node (lf 50033349713947) (lf 1103472079396962336) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 855785094336987158) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 8486511165991677591580) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744825) (lf 131955086458956) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007331) (lf 1130514568553513002) (lf 15504007331) (lf 15504007331)) (node (lf 3228009) (lf 1071957877793341482) (lf 3228009) (lf 3228009)))) (node (node (node (lf 73735) (lf 105560230330379) (lf 73735) (lf 73735)) (node (lf 99517413499013) (lf 12080037940) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 1130493675550572552) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 1130534363252768862) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812111379) (lf 9150359763266782461976) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693858444) (lf 13690830902) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 1103500665894404116) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941725) (lf 828753600296828940) (lf 1941725) (lf 1941725))) (node (node (lf 101715094462613) (lf 774704901438930972) (lf 101715094462613) (lf 101715094462613)) (node (lf 65425170161687) (lf 9150503900445091135552) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305037) (lf 134700912476192) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 738678306798600224) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 10469851164) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 8855473099850629562452) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1130514568956166192) (lf 1892455) (lf 1892455)) (node (lf 864774695634010119) (lf 8781623053369664536624) (lf 864774695634010119) (lf 864774695634010119)))) (node (node (node (lf 106507) (lf 119853881704459) (lf 106507) (lf 106507)) (node (lf 12416589991) (lf 8412670159695316156468) (lf 12416589991) (lf 12416589991)) (node (lf 1062962225558880396) (lf 137997836746760) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 7969669054559328321544) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 1008889885857595416) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369155863667154988) (lf 1035951066443415606) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 135254427451542) (lf 138001058545686) (lf 135254427451542) (lf 135254427451542)) (node (lf 3285391) (lf 828744804740546580) (lf 3285391) (lf 3285391))) (node (node (lf 7969714099905612644488) (lf 864776894657511452) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 32439015923739) (lf 1026926275271098432) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070927) (lf 137999715713060) (lf 14967070927) (lf 14967070927)) (node (lf 3244351) (lf 855771897110446112) (lf 3244351) (lf 3244351))) (node (node (lf 123705863938201) (lf 1035922479140749356) (lf 123705863938201) (lf 123705863938201)) (node (lf 11953940565911115702276) (lf 1035947768177016922) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 135255434215590) (lf 16443179088) (lf 135255434215590) (lf 135255434215590)) (node (lf 810733698323546123) (lf 118759604682840) (lf 810733698323546123) (lf 810733698323546123)))))) (node (node (node (node (node (lf 286725) (lf 1116978478555529244) (lf 104460584534078) (lf 286725)) (node (lf 123705863905425) (lf 7084387488397454164012) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311491) (lf 14630600794) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 16443179112) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42333143932933) (lf 123152416636939) (lf 42333143932933) (lf 42333143932933)) (node (lf 12416491657) (lf 116560312827956) (lf 12416491657) (lf 12416491657)) (node (lf 5436465227) (lf 1103463281961631756) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 720650711867850760) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235091) (lf 1116976278525100056) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 125351439925302) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332377) (lf 134700241305622) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 720657308937617428) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442067) (lf 1035913683047727132) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015911276715) (lf 8855473088855513284672) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018337) (lf 134701181108260) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227973) (lf 8191327234213792120864) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 864790088797028363) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 981879283881033772) (lf 11208532131) (lf 11208532131)) (node (lf 1468229558850871302) (lf 1035953265735155812) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15906676909) (lf 138001863278660) (lf 15906676909) (lf 15906676909))) (node (node (lf 918820095555379332) (lf 15435874315) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (node (lf 1513262256791076940) (lf 137998105100300) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7986798647) (lf 666609712409772044) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230218758660702340) (lf 8486457120597125791768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959857203) (lf 8043699252721969889338) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 134702925594650) (lf 15101272277) (lf 15101272277)) (node (lf 3293455) (lf 999880487445594132) (lf 3293455) (lf 3293455))) (node (node (lf 17594132365324) (lf 918820093004709916) (lf 17594132365324) (lf 17594132365324)) (node (lf 864796144299262110) (lf 8486529206778466173004) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214430691488) (lf 1130525563401519142) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3342673) (lf 972878685722574886) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 126452897726518) (lf 9463472261) (lf 9463472261)) (node (lf 12148056227) (lf 131952938975276) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 16107044970) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 134703731245130) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 8855139800492854706200) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 12482723894) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 1103478675661520916) (lf 1728659) (lf 1728659)) (node (lf 1153058410180837560) (lf 747674506507796492) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 18143619768329) (lf 1035911484293300248) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517816152213) (lf 125356808634426) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439179) (lf 1103478676466827296) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293467) (lf 7969849206241004863510) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 8486529180390187106332) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 8412724220483030745172) (lf 141300197695665) (lf 141300197695665)) (node (lf 57181383442500) (lf 134701583761450) (lf 57181383442500) (lf 57181383442500)) (node (lf 3285391) (lf 909820588586516522) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 1117004866834595916) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 43985633099788) (lf 1130500272620437512) (lf 43985633099788) (lf 43985633099788)) (node (lf 140753663541424) (lf 6124949611188743929864) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 12013723795) (lf 8264952076524132401176) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 116555346772022) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 1103512760522489876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248952545) (lf 792710507210866700) (lf 17248952545) (lf 17248952545))) (node (node (lf 119309428007063) (lf 9150359765465805717532) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288703129) (lf 8855392024062220468288) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 1103512761327796256) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 7010555469509138186272) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293661) (lf 7822230229749414133804) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 14227947604) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 1130525564072607792) (lf 61029808365639) (lf 61029808365639)) (node (lf 1008889885857349643) (lf 999903583229689918) (lf 1008889885857349643) (lf 1008889885857349643))))) (node (node (node (node (lf 286731) (lf 810742494416699403) (lf 999906875724660804) (lf 286731)) (node (lf 8264866511433774596240) (lf 102266124582956) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13758931077) (lf 8486529217773582450784) (lf 13758931077) (lf 13758931077)) (node (lf 61030076801099) (lf 138001460543550) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 9887797121270128132100) (lf 15033491552) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 96768164659336) (lf 9150566944242804670516) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 1130491476795719692) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 6493992579054663139336) (lf 2056371) (lf 2056371))) (node (node (lf 86321931657349) (lf 102264782405656) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686289) (lf 126450951569462) (lf 11879686289) (lf 11879686289)) (node (lf 1549291054346960920) (lf 137998776270870) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3293449) (lf 720657311219318804) (lf 3293449) (lf 3293449))) (node (node (lf 85231410240267290920763402) (lf 10469425180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 137451504287914) (lf 12885770304) (lf 137451504287914) (lf 137451504287914)) (node (lf 53332622901280) (lf 1103478676869480486) (lf 53332622901280) (lf 53332622901280)) (node (lf 3227975) (lf 792723701350400036) (lf 3227975) (lf 3227975)))) (node (node (node (lf 873787397950718084) (lf 1035926879402246196) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 9150593961442522431532) (lf 11476983971) (lf 11476983971)) (node (lf 14497120392) (lf 1080989262411546724) (lf 14497120392) (lf 14497120392)) (node (lf 62129856929895) (lf 138002265882694) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647179) (lf 868363) (lf 647179) (lf 647179)) (node (lf 102266259734699) (lf 1116991671688314932) (lf 102266259734699) (lf 102266259734699)) (node (lf 1513271053890756684) (lf 134699570495500) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 2039929) (lf 6272559594774731063308) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 981868288764755992) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840787) (lf 8855392020763685584954) (lf 3959840787) (lf 3959840787)) (node (lf 136903762026649) (lf 138002265882650) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227925) (lf 828750302432985110) (lf 3227925) (lf 3227925))) (node (node (lf 87971467526284) (lf 8486457122796149047324) (lf 87971467526284) (lf 87971467526284)) (node (lf 35738356162593) (lf 125358016593996) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806307) (lf 1130534359494672422) (lf 6778806307) (lf 6778806307)) (node (lf 3342681) (lf 7231979452087373643814) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000375941) (lf 1105974) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 981883680853508148) (lf 125906229436579) (lf 125906229436579)) (node (lf 981897982156300482) (lf 1103463281693196296) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856716849) (lf 16442523728) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 774702702415675416) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 12885426230) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972369429) (lf 1130507970007253012) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056429) (lf 76970511777804) (lf 2056429) (lf 2056429))) (node (node (lf 48930482233365) (lf 1080947480969691160) (lf 48930482233365) (lf 48930482233365)) (node (lf 9002839869819446395028) (lf 1080966172667363386) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126020867820241098) (lf 1103486373048336416) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244321) (lf 93463186325530) (lf 3244321) (lf 3244321))) (node (node (lf 10805829783) (lf 125354795368476) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231119008) (lf 123159530176596) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 125909316706469) (lf 138001058758704) (lf 125909316706469) (lf 125909316706469)) (node (lf 3219847) (lf 101166881570864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188963496369373188) (lf 1008922871206674443) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912192639614982) (lf 8265060178308352278580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 1130507969201946632) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 5534689829625983565832) (lf 974899) (lf 974899))) (node (node (lf 29138736029715) (lf 8855247886883911794712) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 1026940568519524406) (lf 16040452263) (lf 16040452263)) (node (lf 14967054487) (lf 1130491477466808342) (lf 14967054487) (lf 14967054487)) (node (lf 3162371) (lf 7231979437793722482700) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 8264952078723155656732) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 981890278997311552) (lf 12953526425) (lf 12953526425)) (node (lf 1576312652513787934) (lf 1103475378200330276) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3309867) (lf 909828290536620064) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516225564) (lf 810742498040643628) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55530505150531) (lf 8412724223781565628506) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808136231) (lf 1130534360165761072) (lf 61029808136231) (lf 61029808136231)) (node (lf 1080947482513244184) (lf 12348686406) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 548899) (lf 1008900883591462956) (lf 999910174259494982) (lf 548899)) (node (lf 8265006124671490523280) (lf 9150503889449974857772) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 125908377247941) (lf 125359358771296) (lf 125908377247941) (lf 125908377247941)) (node (lf 60480320979018) (lf 1130525565012131902) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 95118293082253) (lf 1080989263955099748) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 1008905279691817012) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1103475376589717516) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 101164197134344) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136316053) (lf 105563317338136) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833297) (lf 868406) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 1130534358420930582) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 855785094202769428) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 102265050841116) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179870104240158) (lf 8265096220299510841420) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 141302345490593) (lf 1130507971215212582) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195211) (lf 855774096133701668) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 12080701492) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 9150611975841031946284) (lf 1351717) (lf 1351717)) (node (lf 14497120392) (lf 131956697071716) (lf 14497120392) (lf 14497120392)) (node (lf 1648379043718676558) (lf 138003608223814) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 136351522422836) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 137998641610772) (lf 6107586627) (lf 6107586627)) (node (lf 8121139288) (lf 7231790286609372577804) (lf 8121139288) (lf 8121139288))) (node (node (lf 10268893331) (lf 8855446045267516456984) (lf 10268893331) (lf 10268893331)) (node (lf 12550824099) (lf 981886980462428218) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 16442523674) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 720658410730946582) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489035404) (lf 116558702215196) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362469408) (lf 1117004865827848268) (lf 4362469408) (lf 4362469408)) (node (lf 15369789635) (lf 1130507971483648042) (lf 15369789635) (lf 15369789635)) (node (lf 3342687) (lf 101166478917674) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 12482723851) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 98963160481844) (lf 12148056197) (lf 12148056197)) (node (lf 119860459299010) (lf 137997836304392) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129789599792) (lf 134704670769240) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 792721505079361672) (lf 8264916047727113371672) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1062946280693907620) (lf 112157300195382) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48384216547348) (lf 1130514567077117972) (lf 48384216547348) (lf 48384216547348)) (node (lf 2105565) (lf 828750301761896460) (lf 2105565) (lf 2105565))) (node (node (lf 396334361072533512) (lf 131951596797976) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 34638307680279) (lf 131953878499386) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853197) (lf 134700912394272) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 12348882970) (lf 3195173) (lf 3195173))) (node (node (lf 14966579351) (lf 126454307012636) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 9150611997831264501844) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 134701986136112) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 774702701744422923) (lf 972874282441506864) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 10268844169) (lf 14228185172) (lf 10268844169) (lf 10268844169)) (node (lf 11879637157) (lf 112162266251316) (lf 11879637157) (lf 11879637157)) (node (lf 130305886822541) (lf 1103492968507588616) (lf 130305886822541) (lf 130305886822541)) (node (lf 64877763379250) (lf 5903633718300100444168) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 46731190542357) (lf 918817891968008216) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 1117012562409111606) (lf 62126769446957) (lf 62126769446957)) (node (lf 135254830153938) (lf 1103478675795738646) (lf 135254830153938) (lf 135254830153938)) (node (lf 3227907) (lf 76972793921548) (lf 3227907) (lf 3227907))) (node (node (lf 119309428072601) (lf 9150395794262824747036) (lf 119309428072601) (lf 119309428072601)) (node (lf 1531963) (lf 8486511185782886891584) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 134702523777060) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260721) (lf 7231979448788838760480) (lf 3260721) (lf 3260721))) (node (node (lf 123705863954589) (lf 954857684640120876) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953868503918561476612) (lf 1026940568922259546) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135255904018658) (lf 16443179078) (lf 135255904018658) (lf 135255904018658)) (node (lf 10201653272) (lf 118759604551760) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 1335429) (lf 1080958476085461003) (lf 118754235842640) (lf 1335429)) (node (lf 2886000675) (lf 954857686116761644) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 15033253984) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177957) (lf 1130534361105285182) (lf 16175177957) (lf 16175177957))) (node (node (lf 112710479093893) (lf 15301640203) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994736873683535806474) (lf 8486529193584326639668) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16040845519) (lf 134702523580428) (lf 16040845519) (lf 16040845519)) (node (lf 2007221) (lf 1071957875511640072) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 9150503878454858579992) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607889) (lf 8043645209526441345082) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272217) (lf 138000118136858) (lf 15101272217) (lf 15101272217)) (node (lf 3162383) (lf 972878684514615316) (lf 3162383) (lf 3162383))) (node (node (lf 144131132739452940) (lf 105563585773596) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 106115691405471) (lf 9150566957436944203852) (lf 106115691405471) (lf 106115691405471)) (node (lf 1013431976714764448) (lf 134701315129382) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211601) (lf 882806693175001126) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 116557292929078) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 1080958476085968940) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 15435907174) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235950) (lf 138004682096710) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1433735) (lf 7822122132363240767512) (lf 1433735) (lf 1433735)) (node (lf 26391299309604) (lf 1035930175722176566) (lf 26391299309604) (lf 26391299309604)) (node (lf 14295916739) (lf 1130493676355878932) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315284696) (lf 7969660049559096819724) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1253401) (lf 1026904285038542872) (lf 1253401) (lf 1253401)) (node (lf 3557179412) (lf 8486511182484352008250) (lf 3557179412) (lf 3557179412)) (node (lf 51683154083914) (lf 1130493677161185312) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162395) (lf 101165136658454) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 1008892085552283676) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 136353133035596) (lf 106115691323553) (lf 106115691323553)) (node (lf 1035953273856082082) (lf 134701583564842) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309929) (lf 7231979454286396899370) (lf 3309929) (lf 3309929)))) (node (node (node (lf 188423) (lf 1116998268757737483) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 7084387492795500675124) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 1103473177297993736) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753663541484) (lf 134706147213416) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1812127763) (lf 94568200896536) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 981901273039798326) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 1103503964429336596) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153058959936815324) (lf 7453250294686092181516) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 119307280507029) (lf 7822194192156302082076) (lf 119307280507029) (lf 119307280507029)) (node (lf 531458844581576742) (lf 112163071557696) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15101304989) (lf 137999447359520) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 828753601639006240) (lf 3211559) (lf 3211559))) (node (node (lf 53328528793625) (lf 9150666010240467468316) (lf 53328528793625) (lf 53328528793625)) (node (lf 5570617411) (lf 9150621005030519259220) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616163) (lf 134701986218032) (lf 61029942616163) (lf 61029942616163)) (node (lf 864774695634010123) (lf 104465953243198) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 221195) (lf 1117012562409111563) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 8486457135990288580660) (lf 11879637129) (lf 11879637129)) (node (lf 1062970472097464460) (lf 1130525561388253192) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007251) (lf 765686706262458376) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122309) (lf 1026904284635512856) (lf 46732801122309) (lf 46732801122309)) (node (lf 167133284139057) (lf 123152416636982) (lf 167133284139057) (lf 167133284139057)) (node (lf 135254830153878) (lf 1103486372377247766) (lf 135254830153878) (lf 135254830153878)) (node (lf 3293443) (lf 7969669061156398088212) (lf 3293443) (lf 3293443))) (node (node (lf 7969822186296669536392) (lf 918820090991263772) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34088820293674) (lf 8855464081656258527296) (lf 34088820293674) (lf 34088820293674)) (node (lf 14967070879) (lf 1130514568150859812) (lf 14967070879) (lf 14967070879)) (node (lf 3277119) (lf 882793493264105504) (lf 3277119) (lf 3277119))) (node (node (lf 106113677893777) (lf 94565113970732) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758931139) (lf 8855473103149164445786) (lf 13758931139) (lf 13758931139)) (node (lf 135255904018598) (lf 16845832272) (lf 135255904018598) (lf 135255904018598)) (node (lf 864776894657298443) (lf 1071975470918910040) (lf 864776894657298443) (lf 864776894657298443)))))))
set_option maxRecDepth 524288 in
private def p38458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44960048422a247432c02f80631a11448603f80811a3d447e0d490bea23b1f3439b511b832a065c052804f197d43e602f90f8a21b017c01b814721f701b4862c0b3218a1c1a005c2ed001601a434586830bee09d26c4c1d503b206e46d98d1f19ea371403f805f093202cc38f86f10ee21b2c1d183ad05fe289e3268dc88e8b1f1c3a2400b805a007c36782ed21b60b5c86986cd0d961b241d190bb07560eb405480a5018a06e40ec81d503a2116c0ca845907a60a04330800b1b1233e46788ceb1a1a344415b86130a76289a6c4c05f221a184c521861309261b2487d82b71a3636146c4853b0c9a300a87dcd491a46319c0a390fa8017002c67a510d810237746bf8e45056e1264865400b9a3e37146de807f01be126429d800aa1b71b2c88d50d38d9e1b2c869910d219e0bb486d82d7223708bc15951158bba10a287fc6cb21fd433e88690d30d9e1b2c88a81b9219e35a488082d722330ba41d55115a22a37bc86dc6cb21b60e8a88ad10d1b5e434c15a86cf05ea0b5c69d807f222a1b2c17482b3004a42ec24290bd0192076472e511580c21b2c88b90caa21b44540dc910d21a60b346e58081059e37bc0ec8e5d217a075468b805f01661c7c3788771056a0be43659117875a0e8a88ac6cb222a0bb41d551159c1644548688d68a22b443486982cf1bde0b346e58daf00c2020415a86cb219e0e8c1d690e2a1d343a43ae5113838604c2888c7cd0eb9443665890d3221644046b4807d0d9e443416d911103b2075472e8d171a7644540a39112a22b017c85e90cf21f14446869910b05c61b2c8885113850a3212888d0db074d443e3e78740a21b32c4869910b220235a486782e300fa0ad436586c9058e0acc6c5802d007a34ec0cc808b0e261bc439f910d074e03140ec81d508b2397468b8e4b01be14ec0c8510da1a6436c885c6cf0d960b6416e82e9220d442616e910784520aca828c45b0d9211bc71f8e2d1caa018c24483d72206397424d85810b064142882c7cd0f15440e2448063038e1e6605987230df21e3c21046fd8e821bd63e78720801706443a087450dea1bf439087990166002c222510183a21b2c87ec2e3077e0e9a869d0d31c1543ee02f808121f143d606f805f21e943be862874aa1a743546e590d300ca02fc64290fd21f635a2869c6cb21de43f48698def21ff0ee41d150fd8d9607441dd83a6a1a743546e590d3056e362c8778d69050e321487dc05d219e020487081d903aa397468b8d3b217a051c87cc0df21ef02cc87ac72321e71be439c8132a1df434c86a8dcb0d9602e406182ed05c636bc6f782b70572362c6588051014a06541d183ad077635a48778287190943be877813f029a051c6748d1721e3038409e50efa19e01840f5874f0df21c2c03950ed8e761f1c3b150eb826201b439b90e98f9a1c1a873c1eb02021d363a690e58f9e1cb2869d0d521a6372a86dc3b91c15434e04090d7075a436c86986cb07560bb41718daf1bde0184871d0c31ca9438636583aaa1bf1c043b250dd8b5a185a86dc68d0d0607640ea8500a1b31d9405987010e4d435e36583a2a1ab1b2c17482aea1a7433c6b48e0b21a31b2c1dd83a2a19f06ec69d50cd843e09a2865c2f9219302cc863c771218b1f3438f50c385f21dc4378871f0166122471f50c1832a065c0cc8ce9196242fe02780a4a17b125471f50bb8d9602dc85cc0b907550e9612c8bba87470e9406183a2a16f1a74205856109c51b0e34e85170d85424e2b29092a16b0814859c31907a542c60f2858ea15f06240d050ad85ea0ec2855c6990dc21b02854c6990dc21afa853c22d005d428e34c84bb0a2e428a1b6c11106d942960f483b2a1470474272436d8d320cc41b6834ca1431a7425d85190ac6044c272509f83ce0eca84ec07b0869426e34c86bea133080c2d3431f8d960e2c1c6833705590c2e18f830b019116fe014802b0b7d02662b28099040206ca84bc23305d60ab2849c1ff013206ca2f8c2e905550f6e29f85c70b9219b41ed80450be2086c849509585ce0ab2849c4b3097242461fb80190f061f34377508f8d36174c36e84e2a11b08ac114838ea1170e2c1c7822921130ba415650858dae156c84250878dae1574842c211041e07441e65067891219448334bbb8d3e0d941a54bb382b22ec6070812097572eac5d886030c122eca5d8cbbb0c0a2ec25d5cbad1756181c5d346c78dc61b1a841c75d0f9a1dc21c7c6cb071d420605b80bb0b0141fe05d80c5041d41f63c8907b8f8e1cea83cc331069541de060802e845b08ac1168696a0eb126c22c50738d561afa838c0d1039e0584106506f8cbe19a4172906d893e0322835c55d08fd41a6342869109f5419e00480010842413425450658dca1b1a255c4870955418e06881cf02c2083a830c15920bf0384091505d8aba120a10bc0b5017a084a108c217016e084282dc5310d8d416634c86c6a0af030c10950558d962d4a829c0d506414146210904f894e41363c5904b8f9a1e7227fc2e50c8913e627f868709f1412663c853b18fd411e34f82590bb5093e131824f005d411635290438a161ada820c5650dbd40fe21f853ea07b08bc155503b8d1a19fc81cc629206f157436f5035887e150a819c6a50d6d40c625f84c1005d40be35b902d8cde0cf2815c52d11dd40a6195839306fd409e11782e704e9) (ReplayFast.packedGroup 6 0x42f28f8c6c915f10e6605983990e4a47be3e3877ea1df02cc87781f0a3db12546845107892202ca67ccdd306b233e237ac01901661bd4379476f8f6a1dba6bac6cb1aea441c6d951eb85ca191a8f3d1e71a75476611491d8a3d3071403f84af0f4e1e0439487490166063c24691e786f6372a8f2c4591bb91e1e3e58786a3c703848c747958f021e528f0c6cb05920aba8add15b01651bf61bd80b30dfa063a8efc0b3095a412c38f51dd85ca197a8edcdb306f6374a8ecc6cb058e0ac28ebd18303d5332634586830bf932fe0198035197e32248b28cc8a3ab460438b51d381be04c28e8c37b05392e9e5fa843f174d473e040829ca39b1b34367865ea3970b7c15951c98d9646fa8e3c05d037a07ac098912b0e9d471628185a0a3871e9c3c0871ca3831dbc38dc7b50e35459606782cf22c946fe11782e7056546f6259850909ad465e39380b2a2c70c9c19f4b8b88b238425bec6cd0d9e465251fce1f0c9e384a508c2b31b6d0cbe5be8d29065e22b61d68a3f20a90cbe1978a111a4622b468f9121237a347410f829f22c61da2456c6cd14222df46948b21079a0d94456829705d62e2c55890db864e0e12590c6cb16412e2e69d8d230d9a1b3c3658d310cca2d3e3278b4e915b2df46948a11065e1b3486d8d1d171622b48cb83d0a1b7436c8dec6cf14860b5c13c8d24915b28445be86cd17160eb41e6837106de22b28cbc1cf19d60d6458b48ad9422348c19788ad170a1d748b1c7cd0ee20be2456ca1116fa34a419786cf0d960d6452188ad189233ac09e80290566347c16b916304aa34e43028c32971741545be8a3f1a512e1603086cb219a09a48a08d1e964328fc5904b7d9422465c6914a11865e284436583a307723492508d055142246fc51fcb1707262e3a508d1bd05ea386c1d8868b0cf60a0c36785d5147e09f43418a1116fa0c445c586030bfa2e1251fc30d06e20c6c51f8a350c1229028ded1bd237f0c3452151bd971e41546f98393162d0cbe1979054a377080c1e851b99be609e413e8d7b056e374a8dbce110926387a20bc22905610cbe1978417070a0cac58b51b58c9e311a20bc417162d46ce01c8070882f0e4415a867b0d161b343678393115a2e3c8d98d2504f20a0c1b2836f1a3a348c1e88ab112a60d6415c8ceb191a073c09e80cd00a2447c01480a9196e099407c85d3082e2f9a8d9c67b0d1e1a2c3678d1b17762ac411f85d5186546ae30286b4865f0e041c1832f06560c9c8d551b1a23e0f4a8d5d1ab18ae349414482871a460adc68d51ab9a52017404086cb235246ac1d381b903aa07640e88ceb1a6a34640a381310e761f1c39291af816646b624a848b1c6546ae692836514ad46a617891a785c644328d2c2f10755447e066911e8e5b1cb43e78708a347347c3098d2ea093412462b51a18d9a1b3c24f9194a33f1a2c341919d8bfa191a8cdc49f0b0144b689683d2a3330f7400c519785ea1b34367910d05e2438406291958cd2190a8c9c0cb22ad42fe05b90bea32346448c98c89032e32328c9c19d033232da8c8ccbb1a32066c647518f80ce075409e518d81a208328c5cd450376347a8c2c7cd0ed145d68c29175193146261d682fea30f1f2c3b05185857a0ae46b851838e9e46063e5870aa2e701848b9517f828e07aa8bec4971b351be602f86f8a2f7037c68e50d9a1b209aa8bcc327067945de06283aa8df302cc39186f90e7204d28bac2b7192545ce01a806ca2e31b2c896516d9b3a17bc717510da21a45b48b847158f9e1c52864d0c905f545c600590d322df366c2f08daaa2db4434869916b8bde178c71d51699a3a178c69c51678c5e301a8b2c0510149458e0408061043e44fc14f875f22c31f3c3b5515f84060f4a8aec061227d456e38f87cd0e25456602980a8a2af011c05251558d962d328a9c6d122a3011c02481b48de300cc380807104d61c1c00b86f10f16108a892c493092e38ba382c79501661c1439447018eba1d9437887010e0e1e4c892514f8e4602ca5a5c6cb0d92448468f8dbb1b82318c24b864f17fe2d2c0c5914d81661c7c39186f10df21c1c3c79125a24a01c2886c00b0d061a2c30090d3221a1b3c36686651b1231028a5c7cb0f1d45263b287b50f25451e03080631b35451604086cb0d924514246864f18762ffc5a5829b05f61dc4378871f0eba02cc89f818b1a3945166d08e33227e125c3b287010f26109a8a1c26b2283086415950d19ac24344702513f843e09aa89ec4271bb144ee2f7913987ba10a2886d0d32266002c6c880610d96443406181b91a4601fc05987230df21d846f585e304d6086410f82b31b6544360058d9121a6443488cc6cb223144de2f78422a21b36cc10f80611bb217bc135910d1bc144d62f18deaa267125c6ec51318c260f7429d8446a21b1d943808793091a01846ec85ef084d002e36582ed001606e41d54d898c9e1934728400ba1a6362400582ed0d964434896c1d10755443636686cb225a020417686cb04f20a041d183ab075a07640ea9131226a44cc6478c8b1926443462651359a9235d4633910d19f144ce04082b9224544c624c90d5892e38da6c4c00b2216435417690d30d9636241d5512f80da0014098512981160be438a87738f9e1dca005c00b04f21b34365912903a244b61e983a2a2571f2c39c512985da4382893c7010ef1)) (q (ReplayFast.packedGroup 6 0x1b2c22c802d07aa0acc6c691371b7547b634586830c0247b28f8c5ef227d47b606286c9073207540e784990372017403f80b30e4a1f1c3bf91ed08b20f5439187cb0f1e47c46a191371ab147c63bb8399039e1b3436885a30d9203140ea84990372017403f80b30e4a1f1c3bf91ed08aa116c38f87cd0f3a1b2c8f8837b169a2d0c2c48e330bde36828f8ce130b12129a8f6c1b90d9245f48a08e10a2fb1b24365837b167a0e6c5a9853b0a7218446ce835b86b60d561aa86768c671b243658d511ab60dec309853b166d0e663bb8399037201746758cf31a2201fc31991ed22fa345c38dc71b21b145f61cc8ceb0eee344406280c319e647b4319807f03720174323917b8bba43628a0c53b0c26301a86bc5ef0e0a108a3bbc39903ae33cc34180c501861a2c3bb919d1a2d32de24380b28eef18cc675807f037201743bb87650f6a1c9c0598b85891a125c719477784d61c6e2f78d088c67030c3658219043e0acc67a43998c6632dc38d877707320d645c280df072204b40dc805d2282076c86b821b23e1420e24b8d58873318cc65b871b0eee0d645c2805d21060e648a0917b1cb945061ac9141170945ee03f86cb22f637141bd8ac6a2f706e406280c30d921b2c15982af005a0ad422c90cb092639121ccc05d06b2420c5c2807f0372030c8bd917d09320e628bec6cb21c6479c15a82aea107031406186470c861774324908304d92e16061917d170a1d943da87270e1e06e402e8d31091602cc0018070a1af030c8bd837b1aea435c1e28acea1af36d48ec8d788eef435c3198cb70186484c3bb92011c3e0314061919ea40334a403f8a110372017424c9171a41a4362897c05d01661c7c39187cd0f961dc43b082ff04d618bc5c75083a1060bfa86bc0c30c661c6c65b917121ae0314061805d0d9635341dc8d49240235a432386430bba192417f87750f961d84135913f225d4806316910c8e3718cc061871b2426480469491711a31484e0e981d91aa1480606186330e361ddc1d68cb721ae284402e921304d61d943da8793242a38442489200a42b031436484591c1e0f5424a8428a427031406185dd0c8e387c906c5e31c35480603f81b900ba465a8f8c2690eca1ed439e81348eef385c8b88d608e3732dc319812d0372030c36786cb07220d648f8877722fa45040ed871b21d6050c6708ac706f606246e2898f05660abc0d4822905b91c6e1ac86cb158e01fc061805d0d960dec0c48dc505660abc8f08219056a32b4134803301161c6c3b2514186b245028e3c21f06f646be15a829ca283074c06f81b900ba04d439d87c70ec645028becd3503a634623bbc5670eed45ee3658ac6a1eb1b2436591f107262cf2661c6c916e532de3198d4303a61dde09691fe8c671ddc8be863322f6484a39bc05d243201ca319c14700ba18cc3a787cb0e161ce403681470372017400281328c67330c0ec8147037201740f881eb032a32dc39b873b0f9a1f1c38387710e4a1d8c03680310006001c01986331bce16246f046338372031405b80c305f20bfc059826b056a192431980a50c8632c265bc1b9028e07ac0ca81f1235e1b3436583a303ba330c1e981d900ba43d468d8d350b0e34cc09980d901b632dc02a834902e604828d7c6cb1986051c061805d0efa1c1c38587cd0f961cdc3ba90f51a460be415a82b7055e347a87ac1b901be04ca879c2b5217d330e0ec90ff1c0a349403f81470372017487a91ae8efb0174906477783721ddc905877722fa051c0dc80c300ba34746cb80df23a648548e38739192a06540cb87cb19861df485f921b1b1a0e561bd83948eef07748be81470372030c02e92011a3a365c03f80df06ae485464a8777032a065c66190bf056a486c6c6837b243a45946b6821d053a43cc3b6521d9a3a365c6c6837b1986365436686cf0d960f4416b8349067e297a90dc2b500ba47841668d911ada00dc17c806d242f46043ba4777a42a325468e917d028e06e4061805d0d9607ac907875106f61f1c6c68777055e478415a82f91b21485668e807f22fa051c0dc80c300ba1b2c0cc81eb241e1d441bd87c71b1a1c6415782b50066022a907c0df00fe483a900c147037201741ac8d2901be48040ca921703d548061ac8d2900fe04b40dc80b700ba384c90d8031006600dc01c8ca31af6383405280a722ca0ad42378cf91c22121c865517d875a45f490a9200a43734a406f81470372017403792198e0e1f3439b81329423030c3658219043e284290bd0f30e9d485636583a306b234a406f9213828e06e402e81330e6e1f343838147242301740395201875a1b2c8be83a3028e06e402e8d1d1b2e01fc06f83931b2a243c9008195241f063c8798742a40334740ee86d10d9a1b2c4cb819703ce330c5a181730b4d45f60a381b900ba480468e807f23a61cec3e3872522fa02ca906c03700d9481e0199206a2fb0314061868b0d0645f48ce8daea417051c87552098bba191a903c199011548166e591d91b15480e3238deea403051c0dc90eaa3ff1a0c3468500a3fb017401c806ea3f747246da82791ae1445606280c3017a1b247088459222a383a8fcc3d5084147de6c582791c15445601683d5222a09d28fac5890959450606186cb219a09a4897d1411a8943ae02e912f0f6a1d941348013000e43aa897c05d0e1e1cf489751f38932) (q (ReplayFast.packedGroup 6 0xe648e49121240e06e402e80b30e421f3c3b5818906ba1c8c3e5922b194a061c0ca87390c66075c6788cb519de32ec0a18132996b065c6aa8cb499e30e648e49121037233c46aa8c8f1a8a46bc69f4cf199ea322c67891afa17e08748d74d5580ba051c0994ca58332351469f821d05760a72319c35d240e0e648e491210372017405981892456061c0ca87210f9e1dac3798391018a02f4368867b0d921b3c34681db0c66065c0cc923301c232949178d55246a138c2028459005e11fc10c90bf00320ad41ee829d1b7948d6070867b0d1e048c094815d069548ce3658cdb19c248c62c48b42a45f0d741cc867b0d1e03840af8ca5024209f41a54d55818a02dc3648455014e32a429d8cac994b0e648e49207224206e402b804f24523292319c399239246e41c89207224206e406286c91ad235146b092290c663554916c3e108b148ae13b8398a2370e648e49121240e06e402e80b30e421f3c3a0871f0f9a1c1c1ae80b704ee01c40028033006e063c69f911b192548a602e9224a44f0e648e4920f865e468c69d44478c26111a8e9c3992392347c0dc805d03ae33d40a391d3241e0e4c0f552258166488e38f87cd0e0e488602e91b2a40f46e4901c497091239528fdc147241d46e6062806b0d9246e424784891c8647e622c91f787c210c28f2c05d084d46e606281b90732472489080c30c8e177431851418e5202ca891c58923bd42f687f8e0499d743fc67e4a3fa3021e821aec35d018a030c36686cf147e44cc8ca8dee947f0d7451f8dd89717184c5a9444386f6005400b819308860a8a51fc399239244841ae81b900ba02cc39187cb0f1e03143648deb147e108c1ea83dd23c928fe06280c30bba1784901435d818a030c36686cf232a0d72318c05d22990e5e382842686bb18c41cc91c922420174364800b147e0d741cc91c9001618c436686cb217a2e2c1cb8d191a8a0f441bd8b24872f0e648e491210372017405987250f8e1dfc0e7835d072e448c67a837b19d5448e1cc91c9224206e402e80b30e4a1f1c3bf835d072e1c7c3e687710e0e073c36791231b6a47ec13c803705ae0be403691750286447c66251238732472489081b906f60cbc14d9122a17b0e648e49121037201746b48dcb03a6397485e80b30e3e1f343b891f7170b0adc17c435d873247240058631224206e4062805d0d922e141ae8d3b1ad2479c0e781d31a2e397406f90bd01661c8439187cf0f961d043c781930a76392c22c91f91c7d0d7602e83990c62002c8e48b85224206e406286c9115a45043098b8b01661c8c3e5878f06ba34bc22c91f91a592e2e841849917150d761bd863107321a0c346911523921b3c3658d4d04f234fc16b82b7141d0d5e1ae83570ced4506341868d1a8a44560e781d30a012e2e24b81d31c6d2e168e491210d9228fe9098d291c3e36dc70b9141037246b405987230f961e3c88a4a27873247246db9121018a01743648037043a006414f83d50c262e2a318c399018a030c903864300162e1431883af147d18c69038399018a030c321800b0d9a07741e88b85144e472489081b900ba438c1cc91c9224206e402e90cb0c622e3a513c0c50186190c51f82f716420bdc3658b25018a030c32183992392479c14d8a26970b1b340ee8399018a030c903864300160f445c28b9323920ebc8dc8db6970b0e6406280c3240e190c00586cd03ba0f445c983af1c3e2e141cc91c9224206e402e90c8a43f449471f848f1c95487670b81d71a01486e38f80b2a41b001c0384a07875e0dec50352078d9a48063678668a3db448468f90d5843e43621ccc0c50186467c1cc50c781660ebc508d0c705fd1dde18882ae87330e640e781d50eee06e4061805d0d9628446d78d3b1ad2387c72e90bd00fe02cc38f87cd0e0e43546e582b3045244be6c5803700e1435669d807f0372017485e80b30e421f3c3b58741016e0dec10f829d056a43040c780151c7e440c72a4a11873207543bb8a111b4e385c69a912f1b8a0dec86a912f1b8a087c69a807f0372031402e86c901661c8439187cf0f961dac3c782a30c26391422c8e3707aa44da897cd3500fe06e406280c300ba1b2436582b3005a08a422c8d851c8a00dc249921894230e640e781d50372017436486cd0932481c1e891ed243601fc05987230f961e3c9008a111a86365c6ce920d1b21284689786cd03aa073c1e880c30d921b2c10c821b14220acc6ba8d451b7a48361d7853b16e544be24c81b900ba01fc05987250f8e1ecc36681d5039e0f44906921d225e356c29d90f4a41b12640dc920d1c21487689783af243a43d2897c07f09321b245b9912f243b14ec6ee521b8d9a0e640ea81cf07a212640dc80c30d9634746948d191a46347c1d782b310c6086489751ed8d9a0e640ea81cf240e0f4424c81b9010247b468e8d291a32348c10f83af225d481e24c81b9018a01743649207065e486c89091a30166116439191691a5a0f543e5878f0845486e0dc80c300ba4784646807d0066486605992158e3e1f343838070a40f12641cc81cf0372017403f80b30e461c943e587c70f1e1ecc8f69201240e48346ad5207893206e402e807f01661c8c3e5878f23da480439287c70f661c7c3e6871301861b2c90a853b1b7a0abc8f082b5240e32a290ac1b90ae1483629d8570a4030314061805d0d92) (ReplayFast.packedGroup 6 0x122432186470c921774254904d08450a862478630831b2df4722853d031a01fc02e8e4d090e0a8417782f105d6369c70b8dc5043e071405987210e461f3c3e5876b0ec20a8c866861506b50a865be8e4d030a1b2c15091151b8a48340e29198a41b2df472281850d9647ec8cc5207890e017489c51fb8c8e1774243807f00ba02cc39087230f9e1f2c3a0876b0f1e110c71b842380ba108a88ac643030a1b3436786cb055e0acc01280c9062e19a2150cb7d1c8a39341508e171a0b061487042a196fa38dc1ee80bb090e063403f805d038a34146e280b30e3e1c8439187cd0f9e1f2c3ce876b0f1e108c2ee863f0c9212a422d843f08ba117c1508e29195a440e15a91589a0b017436582b3045234146c250d5892a17943184b7d96fa0bc4063853b0d9243547078e111c2611641ea90bea1ab2df417780c70a7214ec0e3818d00fe01743649103222a115422c845b07aa0f8486a85dd0c7a19248fd8e331c4e125491251fb838e01fc02e848b23a702cc8dcc71f0f9a1e7425450d5838e01fc86a8e33092a18c286ac1c700fe017424590bf21aa366a88ac05d1c863674245821f0166436439087230f9e1f2c3b58761054609a42d8835a96fb061436886c90d9e445424e845508b2009c5be5115a20646e429d81c7031a01fc02e8cbb1c86037c24580b30e3e1c8439187cd0f9e1f2c38387410ed61e3c0c791d3017644c488a829c940f0ae450351b980ce06340c286d10d921b3c88191b9093a115422c8b7d81920f845be8482a37314ec0e3807f00ba390c24580b30e461f2c3c791b923a7191c2ee8e2f091647928dcc07f0a76390c0e3805d091602cc39187cb0f1e1c843e7876b0e821c7c3e68707017638bc898829d222a063c8d7c015084144c602e920ca22b065436886cf056a445405280ab00a611e288ac6d10d9e1b2c23f8ca901122caa881c53b038e01fc881911b222a36ea881ce43091634fa0c6c18b031a440c8d782f12262385a8d7c1850d9644c48ccc3ab1c2d445e1d58e10a207445c03f86c92332127422c83d5235e0bc470991031c1d46be36791990d92127422a86d108b20f842418027030a03245bec0cf16f9466688b853b030a1b2c8d28e10a26301fc365837b1b8a0bac88d82b31c8a08641148d85006e393402e848701661c843e786f3233238da88bc53b06f6445c6dd8e2f22371b2c17582b3005a1b2424e8458a22f0dec0c59115892a14ec03f86c90d9634fc24e8459005a0f5485f8dc121e70bac15950bf80fe440a69fc05d0d9636f41758d11856608a46bf8d05816600dc90a4cf186f6064a65ad0ff1b690e6636486cb06bb0dec59e4185830a0d7465a839899d70dec669c6cb171532ee688853b1a1932d613e8df8944f38fc2468e328e73121c72a46338f961bda0f5c05d243106161cc91c9224206e402e9207030a32d405941858c6646e41cc91c90d921b2c39c818503d62cdc51381d91b6e387c66986131c21289e67891fe83d71ce40c28cf10c6606e402e8a2703d6076490991fb1a0107ae9038399239244840dc805d0166289c39c81ea944f1ce40c38a268e7333c465d4185830a481c1cc91c9224206e402e8739016633c4319835d0732472489081b90e421f3c3a0819101be33ac6804739830a481c1cc91c9224206e402e818d016618cc0dc87230f961ce40f5856703b2484c6aa921c83d71c7c3e6874b19e20d740dc86cb03b643fc6a68d05028e445c0f54d0599e203143648d110a76343422c922307c23412678c633240e46e41cc91c9224206e402e812d03aa48746db8e1f01661c843e7879719a644c47084cd38732472489092070372017431980b3018a1b24667c45924460f8470641858d061a340c29115144f289c0ea835d073243fc90391c9224206e402e80b30e461f2c39c8d4d1aaa33f2513c1950c66481c8dc835d0732472489081b900ba387c6a88197033202cc6678ca30e42459485f87cf1af60ad4379876b144d18ce1cc91c92242481c0dc805d016632d431981cf1977074c8ff4cb5a3720314364922708b2488c1f08d2a8c670e648e49121240e06e402e80b30e4a1f1c3d987230f961ce438f87cd0e9618cc65a8dc11a8a32ec8e98dc5198b16242b64cb58c660e648e49121240e06e402e80b30e421f3c3b5874106f632d40c74cbb8c660e648e49121240e06e402e80b30e461f2c39c871f0f9a1e743a580c50d9237046a291d31b8a14ec2c48dbd094e329622d84548c670e648e49121240e06e402e80b30e421f3c3b58741016e06543198ca5232232ec1bd92290326004c06e829d19a60ad465fc053014932ee6a281971989329631983992392448490381b900ba02cc39087cf0ed61d04652837b032632d6009829d056a446a652c19507324724890920703720174059871f0f9a1e74383835d016e37046a281991932459402780a71ae2116c01b84a703ca01ba319c1950732472489092070372017405987210f9e1dac1ae82f5031248ac6528633000e00dc65f8d71192643cc14e463387324724890920703720174059871f0f9a1c1c36886cd0c66168c0eb8cf1196a33bc65d814300dd32d60c383992392448490381b900ba02cc39187cb0e7232d2678c6cd0da218cc2d181d70732472489092070372017405987210f9e1dac0c4835d0e461f2c9158ca5030e065439c8cf08c67)))) (q (q (ReplayFast.packedGroup 6 0x1fc02e80b30e421f3c379871f0f9a1c4c64980371afe367464a83dd030d35fe02e8d5899271c843e786f30e3e1f34389807f00ba35fc64983dd0066061e0c3808aa3c301fc0e2805d01661c8c3e5878f1b7a36346dd911980ba44ea39cc0912232392c39c81c500fe017405987230f961e3c71f91b387ba469e02e8420a27b1c8c3e587610e3e1f343838dcb239236bc0c2805d0d96481416f821b0efa0acc134813f004a00a41ac813d1a2d44660e2807f030a1b2424f85810b0644f48e482ef0c8636ec8ce864922321e2c3e6879d095a370289ed19d227943ae1ac90eaa33b450c717917d890e38ca8a1c48f0912390a89ec49f038a01fc02e80b30e461f2c3c78761223236ec89782eb241144de36686cf05d64652897c05d0d96366c6dd82eb2285446602e8d3f21a30f7421050bf893e42f6345868306fb0b948ce435b81aa03220c6c0df06b21be2048c18d012238dc1ad86151c2e0df40dd90d086fb39741be849700fe0174828c21f1ab317bc86c461586f6185231ac6cd0d9e1b2c327866516ad18568be8e5c86b706340488e5d1c6e125c03f8dc52392369c2f7835b1c2e07143188e368bdb17845a445eb8c0217a62f78b4888770b7c8f0437d9b4e42f4005435b830a44621aac3550c9a396a1aac0b30e461f2c3b086cb21920ad4158821921b209a42f685e906a90bce90a808b0876061e0c38018812302440c6835b05e618546dc91f3038e01fc02e80b30e3e1c8c39387cd0f961ed43ce878f0f920df40058dd31c1e384c2f3c64f0a7218d21bec18d23e601fc0e3809106b60bcc30a8db900ba02cc39187cb0f1e1c7c3e6879d06fa17ac36886cd0d962d4c6ac853980ba1b248f2862f20a10df603f81c70a7206241be85e70bd7384c87f8dfe8bcf0b8402e80b30e3e1f343a58185217e18c42f585e70ced4146254845b08420f5422b4615838e01fc1bd861505c247cc02e80b320a21c8c3e5878f225e1b3436786cb0cca37846c48b56a25f1b2c5a991f300ba1b34367866516ae18bc327913ca0a31b3436786cb1bde39543328b571c3f19447304615a3e6017405987270f6a1f2436686cf0d96387c5a986150c5e197c5ab46158c6e192430a4e1fa3e60174059871f0f9a1c1c0348e3f0c62177413a8227225d0bce0c6835b0122387c17986c9018e11641ea91f3038e01fc02e80b30e461f2c3c791a7031a36e402e8e0f226e365a179c6c9018e11641ea829723e6071c03f805d07220dec17980b30d061a2c30086cb20a22d345a9862f06122d5a828c7230f961e3c8f9805d084238fa714d1011abd387e048818d1c52387c82891f300fe071c6dc805d01661c8c3e5876123e244346cb5051a21a383a70fc18d23e601fc0e38e291b720174059871f0f9a1e74341868b0c021b4436686cb2366387c5a68b530c5e41446acce0f220235642d19230a0a317bc8fa8d972202350a70fc07f038e0174059818920a2387a906ce0f074e47361dc8df8a0a31c7c3e6874b030a414485fce0f217e44042c48d589c3f06143658d971c3e0e9a828c7230f961e3c82851b3830a1b2c1d58e12a17f1b2c70783a722020eb40f78d589c530634048837b217e38a2869c3e1019e120a85fc6cb16a61a0c3458601169a18bc8e68b569c5336bc341868b0c0238fc3658b4d0bca398270fc3b91b2936e68698e1e81230d6c0c691f3038e01fc02e86c90122031c22c83e11c5247249128db89c530d6c3648091018e116401686cb1c520b7c158818d0d061b241ad868b0c0211641f0845523e6071c03f805d01661c7c3e687071c5a1b4436686cf0d96120c33280a3242606245a98b4d0c5e2d5a716c05d236638b2714c35b0d920244063845907aa36ec85f8dc08123063404891c91c5236ea8bec6cd0d9e197c30a4e29a39247cc03f81c700ba02cc39187cb0f1e372c8f285e11b9102460c686830d920d6c345860123e6071c03f805d0d9a1b3c36580b30e3e1f343898e2922fa0abc15982b5005a115c22d809103122d4c5a6862f16ae19948f0920d242b00cc047409188b60ad402e80b30e3e1f3438986830d16180436686cf012248348f080a30cca484e4f089dd0c5e275a906cc95194e46662f78630a2fb06348f9807f038e017405987230f961e3c6dd8d8d20a317bc8f24e2980fe061436486cb1b960abc15982b5005a08a422b8d8b08b6414401b808f196134461e28dfa96fb178472446158d962d4c345868316ae18bc2fb8b4c86f3392c34586830d962df21adc18d0a7614e48f981c700fe01741ad80b30e4a1f1c3bf83791b7a18548d48e108c2b14ec7218e4b0d9a1b3c365837b0c2a0b8471446158a7618547254b7d8c0245b45a64379a3e601fc0e38e4300ba02cc39387b50f92392c36686cf0d960ba48e482df1c2236743328ddd0c9e2d5c31b83790c2317b42f4867686b714ec0c68e4b0a7247cc0e3807f030a01743658b7d1a2236f405987210e4a1f3c3e3876b0efe0d6c03491171c86392c36686cf0d960dec064861101aa38a63328ddd0c9e2d5a308ce430da21b3436585a32462356a1adc1850d96445c6ce821f038e01fc1bd82a3073618441ad4d1180ba1b2c6884b7d831a128230ac1c722f906363648b7d031a127422a84591c6e116c1ea83e11c5200e430a8e4ca22b46043b6461580fe0174244861505e2385c0e292188c2b) (q (ReplayFast.packedGroup 6 0xdf403f805d0912113c87f8db90016374c32784ad0f4e1e0439480b3031618d287fc2ef1c51113e2448cd30d9202440c281870b02160c1be807f00ba45f46dc9119031602cc87f844ea2331a0c3458601223145f6244805d1c520bc41758db71b2e087c8a1842107aa0f748a28e10a2871e2c3c987cd0f6a1e743b284ad04d619242ee863ca2031b2c0dd83ab1aa1334e0c380910d9206142c08cd30da21b343b4851b192538a624486430c8e19242ee914299a7061c1be807f00ba42f46dc849719a6445c3c787cb0e4602cc0dd91011c523542880d1011c25445e24b805d222e0f541ee914522da109a8a2c6c908b1445e24b91a699a70df40c390bd1b72125c3648091030a16042c1807f00ba445c2278cd30bde365c88080b30376350a669c05d030e024436481850b02160c1be90bd1b72445c22784970d061a2c300807f19a645528a1c427209a12b2227c4970d921c7c39187cd0f961e743c784a70842109c22d83d5089e45b288bc37d030e42f46dc84970d9202440c285810b0601fc02e83dd08421e2c3c787cd0f961e7439184a7087e4154669c18b0165061e1be8091093e061c707910d030a031c365837d241a061e1be8091093e061c709910d030a031c365837d030e384c1d383b91bfd061e1be8091093e36e424d86cd0d9e061c6698665222e002c7088dd30c2646d288bc091093e1b343678cd30cca0df46dc81870936121403f805d0d161a0c3658601222e184c87f80b303162d4a88bc05d1bba45b48a250ff8e461f2c3c791b299a70df4048849b19a6384487f8dfa99a7445c1be8091093e36e46698186a22f024424d80c706fa06143659117090a01fc02e818b05e5061e048849f06fa061c8a191c9001636da8a1c091093e1b3436781870cca0df46dc849b090a031c34586830d96180459582af056a32d40c59119a2aa17bc31a8d90996b01fc02e91e51bba2d2e32790c8965701740358db31b1a17bc5a5418786fa061c8e48cb51b6d061e1be8091093e36e424d848500fe017434586830c02450c8be8b2b030e10ec6db8d8d220244648c58704830f0df46518187220206ec6474b2b8da21b3c042845f08fe2caa8bed16d22a92cae3658b2aa2870df424280c700fe0614365818b031245f48a18187087636dc1d383b91b69061e1be8091093e36e424d8485030e32628bec37d0122127c6dc849b090a061c6de514380660f7422f808d0e2e1f2c3c791a69c4f0d64513c61315811da603482e101910f6e7218e550c260f6a308cdcb087632c22f5cceb1b810f6e34586830d9617ac6d0437d81220614364861106f60df424d85812286389c1ed917b1c661c2e36686cf091a480c71f43db8d92024424d845907c2388c0c285810b060f5422a845b0872159c03f8d9b144e18b4719821f0072017403887070e121c2c3e687cf0f961d743b487850f4209ac15183f9095e16c430183da9c4f450c3648091030a0df424d85810c221b3436784970912395466d82ef22f6465266dc6c9093611641f083d50056009c03f818500ba3684713821f007201c438387cd0dde006406e80df19b6343c09e815d1bfd45ee364845907c2009c22a86cf05c20324067905ca2870df43648091093611640c2858108aa116c1ea807f038a0174059871f0f9a1e7439187cb0f1e469c2c184a71c650df61be91431c5e0df48a1917c96fb42f471f407380e6460c0f8437d8c220df45be8ceb1c5d2df61be807f038a0174059871f0f9a1e740488b7d1c7e46848bd8e2ea3431b240c285810b060bbc8d082e11c66190c32484aca2f71b24048818516fa16042c1861100fe071402e80b30e421f3c3b5871f0f9a1e741bd8d9b043e0a8c21f8e3f22f618f432484ab1c6545ee02e917a831b071403f818c96fb127c71f437d8c220df4675807f038a017405987230f961e3c38f87cd0e0e48245be8422a41301748f8c00900e1449602880ac86fb024436686cf06fa47c48928e4b093e480e1779194a3e3184403f81c500ba02cc39187cb0ec244946ce913f0bca39221bec07f038a0174059871f0f9a1e7404881850d920df417091251c96127c32185810c92390c8f0c58309590df6048868b0d064494725849f06f94496308807f038a017405987230f961e3c39087cf0ed61d0422191a68e73127c72a4611838a024403f86110e7235f488d9203144d35f66dd84891b811ce6364849b08b20f841ea8027005a017436587392392446c15982df01661c7c39187cd0f961c1c3c78e2d234e35f46cd47398d92061424d85810b0611641ea845508b636ec8d3878b0f9a1e742538dc08c231ce489281c500fe017405987230f961e3c30891c91b7a46cc6dd46118e7207148f0818723e2184471751f5831a3432308c1c500fe366c29e805d0166184405f8d7d8e461f2c3b0871f0f9a1dc4383818500ba1b2c6ec91f5056a0ac40148219045209a46be83590efa342409f813ca3eb0bec3278e328c231b2c15782b3056a086411487230f961d8438f87cd0eaa01746be8037048209ac13483250c2147c603f81c500ba02cc39187cb0ec21e3c8f28d9d22da09ac00b8428a3cb01fc02e82f381661c8c3e5878f21a1061e03f805d01661b2c16f91d908760abc15982b50432061c1798e2e992703542d342f38e421f3c379871f0f9a1c4c03f805d1afa329c01b82f2830f) (ReplayFast.packedGroup 6 0x1c843e787410e3e1f343838091240601c42f780051b72479c0c946158d9e0d6c06386cb06fa220415782b304520b7415a802d00fe0174059871f0e461f343e587070f3a1e3c30a8b2b196a46cc7254b2b8d92115c22d846f0952193c71648818d061a2c30086cd0d9e19945958dca8c2b36446ba8def043635fa1bec0c7030a1b2c24f837d0ae30eac906437d88860df22b6c0710e0e1f343c584208887061406390e086fb127405d80c706b601fc02e80b30e3e0df43e685dd0f3a18fc32484a9074e116c7088dd308be11748648ca3220638321adc18508860d6c2b68e330ada121424784950d923934721917b0b0115b624286c90912121c440858122f638ba1adc44305c2061436583ab06b6110c8e480910d921b2c709835d1b810d6e22182e100d206142b8856d038a0d6c880456d8ada110c0c282e121c115b62b8844300fe017430a80b30e3e1f343ce856d16fa383c8e48091030a1b243658e370b0238fc8bd8dbb06f62cdc3098e2e96fb468471b456d80fe017430a80b30ada383a30ac57108864724048807f030a01743648b7d199e02cc39087cf0f2e18546db8db91c2e111c2c0917b1c21185639187cb0f1e1c843e7874108864724048807f030a017436486150b0245ec2109223002a33c230ac6151b89333e22182e1239243fc6678e16a1ff061402e86c90b02160c87f4ccf80d61b246e291fb23f239125bec57108864724048807f00ba1b245be80b30e421f3c3cb856d1b6e36e42238ccf1c2115b62b8844305c201a40c2835b0e4a1f1c3d984432392024436486cb167a15b41bd85891a892df622182e10ae2191c2ee807f00ba01ac36480b323f20df22b8c44305c2061436583ab0ae1111e1ee84468eef071470745718ae2383c22191c90ae2024436486cb242515c62218571038a48722b8cb7d012201fc02e80b30ae21c843e78797244a385c6dc849b1c220f743bb5225888601fc02e80b30e421f3c3a0871f0f9a1c1c2b88091244a0dec913c193000a01c2912d1c91b8a126c911c7230f961e3c8e491b31b79487613e8df28ae301fc02e80b30e4a1f1c3d9857096fb110c8e480910d921b2c24f920d16fa4866707921386ba36ea906c1c5038e385a5bec07f00ba02cc5be849d074e37ca5bec27d08850df639187cb0f1e1c843e78741240e108c1be8e108887061436591a708862df470951af9b72484c6cb50d79b720f7486b4b7d88862df424290bd222f38cc24b8e5496fb2df422191af038a01fc02e90bd01661c8c3e5878f241a445c719520d80ba462c71f51af81221b243458683093e1ce4719920d1b4139462f78c0096fb071403f805d088602cc39287c70f6639340e28571812215c2227c5e51ca1110e5be844f1b2e110c04891af217a36e470792138d921a2c341920d8bde48263008c00a35f024403f849f0936383c6dc8e110bde0f74903877723331e3489ec7cf0f2d113e2278b7d890a12242468b7c889f110c22786c9030a42f403f81c500ba02cc39187cb0f1e388c39087cf0f2e1c7c3e6879d0e0e16042c18e3f094e116c89e84551c5d44f6048807f2412117c2238ca7087636ea711c05d2315113e0e2844300fe017424d80b30e461f2c3c7844f1b3646cc6ce444f80fe071402e80b30e421f3c3cb876b0e3e1f34383849f093602442278e2f1c464824222444f80fe071402e80b30e461f2c3c787210f9e1d04048844f06f646bc0c9444f80fe071402e80b3233244f2221c44f0886383a440c48b1c6d110e221844f0122061485e86c90d161a0c3658e3f0c02300459e8c07110218bc1bd8c0b1b760b7c8f8520380ba02cc38f87cd0e0e01c400390d8a3e31b2c15791e5862e03228e6c0d5041d110e22784431c1d1dde22384451b6e117c21d8ca28887113c02e809108861dda8e3c053014d1dde06380910d921a2c34186cb1c7e180459e8c0718020dec3178dbb0eee302a221c1c5090a031c03f86cb093a38bc6cd80b30e3e1c843e687cf0e261d043b587971c46111400484431b7610ec1578ca7056a023a711c0bb00fe116c22e845f1c46329c21d80531b76471c054444f80fe0174244844f217a479470b81c72399479622790bd091201fc02e81c5239b02cc39187cb0f1e462a8dacd8d087632528c5c421084e0f541ee914522da392a227c48900fe01742278e171b2e071c8c58db90bde0e5a8c5c48900fe017424e8e110e0a481c69fc5e51c353416651843b1b6d113e244807f00ba071422784a101661c8c3e5878f0e421f3c3a0871f0f9a1e7438381c501761224048807f030a01743648421084e0f54004801508ae01bc0c9819108b604fc1bd8195094e44f42c181e50bde083c6a1444f893a0714244807f00ba02cc1d3c05d0e421c8c3e787cb0e821e3c210837d838a024403f801507ba064c1bd8d3e830f0bc468240918122061c1be918b074e46d4005844ea36b06148c586cb05c20eac22743a7830a1b3436786cb05de190c70783a7239a19a28c5c1852316113c88686cb234f0b8c1d5518b86fa061c85e80911c1e1b343678cd385e24652227c09106fa383a048c18706fa334c048844f2232002c70951198d9a1b3c901444f8122334c1be844f221a384a227c091030e113a31ac0b30e3e1c8c3e687cb0e0e1e3c8f88420889f0df48cf82f11c25024666986c9012206140c385810b06))) (q (ReplayFast.packedGroup 6 0xe647098e0f07ba111422d845f08ba328c7068047015210ac186859d04290d7629d800b0d921b2c1ae8c6e8887110c85e476181a603221ccc53b073115b60058c63051236d2221d147093e1214890800b0166110c2b687610ed3315c1448d248ec312148a380b30e461f2c3b0849f0ed2365c7078d3f227d1da6005857120920a246fd875d8a763812398cda70e1714ec2b845e7853a004c10f81931b3a14ec6d3456d85ca0c6c664863e88871c943e387b3090a36f468f8dc11b8a351429d8cc4830b1f1c398400b801646a436581850756002e00584431a5114e624f91188887110c005805d0d9214e42b691c90e16179c058835b0936451422a83d508b6348c6968d3b084234c43c5904b0eb9179e00585e71a591d7632784a88bcf002c02e91211a76125c059871f0e461c9c3e687cb0f6a1e743c787c9001634ec24b8d230bce34c2385c49d223115b629c800b00ba1c2c058835b093645141ea83e11a5634b401c856c8e17002c69685390e16002c02e8d3b1a3a45a424b92030e02003c135470b8016017424e911b228a0f846958d2d1a3a347c01c80710e0e1f343ae8b2b227d14e638585390ed247245fe4b7d96fa345a652cddd1b66184c6f747698a72110c341868b0c02002c36686cf1a76348c68e85ef0cca34c43278c408a7314e438547658b2a13f229cc5390886002c697911907ba123c0058d1d233e0bac68f821f0eca1b240c285810b06002c02e8421228634c23b2c00b1a3a020c1ad8d3521aa34e229cc00b093e0d6c242805d1a5e34b404182f28887002c6948443030a1b4436486cf0a721d948e48bfd08aa116486987688ecb1d943854c038e4a02ca3b2c4430a72002c02e86c90d96300c22c802d07aa34ec68e9169092e10a43c987b50eca472c005805d227e347a601c443243e002c02e8d3b1a3a34bc5fe85ef07ba47642148d1b0f26086c3da876504d52ff6005920e8a7314e40058d308a731c2c221853896fb184c67a46f18de2343259ecdcb0bde3632378c359162514e6242800b065e017469d86f1239244848d1849b06b602cc38f87230f9a1f2c3ce878f0a711bc60058d3b090a0cbc68e85ef0de2468c24d8b3c8de3002c02e843b0de2323259ec00b1a7634742f786830d161804242805d06b6229c8a64443801634a42218b7d05ca2cf43214b7d888642f259ec185063a1da2221c70b093a110c005849f06b612141ee808300ba1e62595c5e51a711dde88287068e17002c6964443801634ba1adc1cd1a69061e6cb8db90d921a2c34186011c1e17bc5fe400b8016110a048c3af163d002e0c3800b1c660d6c04884852232002c24784951c86336c7264571a1ea330a0c3c1870885111e1d78cc288870244005911686fb44cc6f7418781220d6c6be8485226d02461ad8091221a061c048c00b1c2602441be43a78c9a302a1bec37d2392002c6e0437d80160df4709809181220e621bec00b1c26111c6cd800b088601fc02e83a706fa0d6c04886c90d9a1b3c6e086651caa15c48b388808ae302cc38f87cd0ee21b2c86c821921ea0ac415a82f8888f002c1d38091088d113e15a90c8888f1a0c34586010d9236847288e54874f002c1d38e328887071470943a7874e002c03f805d1b42384c10f81c5089e43621d3c37d00161b2c6e08e1305d60abc0e282b5088d0df61ad8de100170d6c36686cf00161214244870b0cd212242468e3f090a332431e400b874e0d6c36686cf06fa199400580910885111e03f805d012243d486544438c2a38fa1d3c35b001637621bec1850d96469400580910d921b2c1be91c924310df600587770016383c1ad86cd0d9e19a403f805d01661c843e787410e3e1f343838b3d00160df4221864305d60e9a221c09100fe0174063849f241a383c059871f0e461f343e587710ec2110c2ee863f0c9243d417f44439b36017489f912e86fb0d6c6ec400b86b60244364868b0d061b3436784430cca0df400590cf0c0218547288d9086fb0d6c36686cf088619940488b7d23922cac1be81c50c2a36e21bec44316fa4724048835b16560df403f805d0d9202cc38f87210f9a1f3c3ce87970ae236e46db864f088e12a46528e108ae3110c5be91c900fe017405987210f9e1d0438f87cd0e0e02441ad86cd0d9e19945958571167b0dec59e45718d9215c25bec35b0d9a1b3c221866506fa024403f805d16fa02cc0e28db90c2a374a5bec7230f961e3c71146158c9e2202221c37d06b61b343678cd306b60df488c81850d92110c0e2920d0b02160c8be444380fe017431a43a780fe017405987230f961d8439087cf0e821c7c3e687710e0e02446c68db7240601c42ee8005000e18f40c982690c920e4c17f437d86b6024436486cd0d9e0df48e483a7001619945958443038a48346dc8db70936193c70886131805110e048835b06fa47241d3800b0d9a1b3c3328b2b00fe017436480b30e3e1c843e687cf0e0e1d0430a8b3d06f6110c6dc4b3d812201fc02e922696571b2436591db1679185636686cf0cca1b246d985719b96110e3278c0a874f031c0c286cb093e15c406381850d960eac24e807f00ba02cc39187cb0f1e01741d390d11c210df61ad80910d9a1b3c1be86650c2a07146dc88810c9e110c6e948818d92302a30ac35b06fa44341be8615052e024444083991b2d220603f805d0166) (q (ReplayFast.packedGroup 6 0x33462880a501ba06540c7435d86f6071400586d10d921b3462c856d075e127c2c083950b4e0d642778c54830f1b2c0c380c303720de46978d1d010601842f4920f1a76476421d82af0926346c64682b5007a0d7422f8d308bd334740308d2f010606e406280c30d96191c69885dd090e17a4159821921b117a66978d31090e030c06286470bba34740dc806123d9129636886cf0d9611fc0d9861106f6129431983591b42350c2f48c948c671b2c6778d0f0bd2322a308cdc11a8a363464c8cf508be06641ac897e8bdb1b2c6568d611c9a17a60cc845f132115b636686d10b46002c36486cb209231fc63e8c590b122cd2252c6c90d962b0455d843f15710de61bc800b09490de63418187018a42f434586010ada3674725916d0de2031485e8e4b22da1a0c34586010da21b240e7837918020dec0c48dbd13ae10ec0d9456d830e031485e86830d16180490f914700fe06e406186d10d9618443ae81d30ed215b414b91d908760abc15981b3056a08642f485ed1b3633cc6a191b51ada0f7406f8199007a0064319808a8bdb0d6438d45e98bd245bc8b585e98d921b2c55f8af10312261a2b6c6830d161804365856d0bd2366c6c68dab06f6184c2f647698d061a2c30086d10d921b2c6d78d171c7e0d6473085e5157e2bc48f38189087606cc4c3475da3fe18460c380c5217a1b340e781d716920a241e7875d0ae117a61ac85e906f633d22b6c6cb0ada12861bd8a26830f061c0058768830f061c14b86111a0a47646bd803d1b2e018425091b71b72384403f86cb05be0acc10c8e0f07ba17bc4d08d0101be006437987cf0f1a44e24d0cd97094236e470785ef0d061a2c300800b18de061c14b8d051c221b2c16f82b30052009421d86d10d9e04f423f8e1302b6058422f81b5232226923c5c64b0e77178c6204611838a01fc2508187243e1e2c3088d9d031a3432308c6cf0da210ec23f91d905be1b2c15782b5056601fc0e2873b0d061a2c300914704320a5c30889a117160a246ca4b8b8d9e1b4423f83591a1e322c684845f0bde2ed24d0c43b052e268465191b5171636824d0c6c913422bc2651c5ef1c66329c5c5c45f15b92686587843f15a9184603f8d171caa18449028e3f01be2e2a39dd21f228e1cea3c5c68309421a2c300921f228e1b2c0c382df056600a401282af056a10ec8ec82970da21b3c3c5847f0e76034c14480c9027a056c0b281610af206d48c88e0b194646d46d28da11a86162c4d0845f1bf5328e6fc8d4d1bfe380c2f7858b13791e2e25086cb030e0b7c159878b16931a0c345860100161b246308c8518ea412472844a18d96061c16f82b300161a0c3468b49093e12846518c568943061c5a4849f0d960b7c159800b0d061a342508c6f19471e2c2804b498d960b7c159802523e2190a250c07f0942061c16f86cb055e0ad4159843b23b2451c85f919d0e761e2c5a491f51b392d2685f914700fe10ec36582df0566086415782b523b22d2406f8ca30a760c342b84ca39c9a38dc6c28cad17170f7401e845f011e0064319c6330e2d2d2636786d108fe1b2465d8d0f19162cf622f8ba08e77002c39d8c788f1700a401286830d1a04f40b284f68e77002c63e8c5d189a00f422f835da2b6023a0c3c68b0d061b2c1ae84a1241e07147088d971b6e36e430986011c1e061c2f7818b169112862508d29217e0d6a250d0bf24190d76005835d0942483c39d84a50d960dec3c58d9d1a1a0d64563478b86f61e2c59e8b2b06b20a2467e4b3d86f61b243658abb158211045be8613031a36ba252c4a518dd17a636583591a12345c5be85e8965733ac6d7478b80161b2c6308c551c4e321239dc4a1241e0d740058c631b6e363467a806101be0d6409a873b0f8e1d8c1428d71043609a22b6c68b0d0636ec3008b3d162512861ae84a0894b0a246f944a18d061a3485f850086bb44842b6835d241e128422180d300ce1b4433d868b0d061b34367868d0c022cac0b08b8b042a41c43c58583032a454c14285d5085a197c09e802b01b20384272841f08b612941bd8ca31c21129690f914707b6063c3a187410f961f3c3c7879f2316129471d864b1c7d2e2e0698067060e0322595c6d10d921b345958e111c1e46bc29d8b8b1c2d2cae341868b0c020dec5958d9d1c5e392c2f79154996b0c240644b2b8da21b243668b2b1717160427785a696570dec3658b8b07323972250c35d0ada2cac2218161017612842bc8215078a0c6c6fd86830d1618045fe8ca39b2e384c6dc8e1b22d6184c3258c3a97fb1b2c1bd8b8b1c152cae2b6835d090a44848a38b2b1b3a38bc8288e4a96570d74890856d0886451c2428b2b1b2e435c70743db87b638ca595c37b228e33ac24280bb00ce36bc6b4821f01661c843e787410ed60a7415a90c1031e036406e8ce902b604f2221c00b0d161a0c3658c6118de31e4642837b0c2618042f48c7486bb019c172844301aa032422180d505ca002c34586830d1a127c1ae8c5709ee2cac3c5435d893e110c06a800b0d061a345fe835d18fe13dc3c583c51c092ff606a800b0d061a3463c84f71a221e2e0b0851b04290d76242844301aa0b942b691210d161a0c29d835d0f9e1e343d8878b02c215ac2c1821516570c6c3cbc5fd0c7d1e2e8a384850016434463a435d8a76127c24280d50da21b343cb835d02c2) (ReplayFast.packedGroup 6 0x71403f868b0d060eb41e6835706fa17e46c483a71b420bfc3bc87b50e4e451c65b43a7a2d631021ccc0b30c9e28421bec6cd0d9e199434586831b2237842fc878b1bd50de629e867686bb002c3658c6318fa0dec3098b4e86af0eb436481d3001632146f78daf1caa034414384871b160d741ed8cb1056a0adc8ab8dcb04060e9c2c04355853a061c1aa8e4b1bba367434586830d9a1b3c1bc435586aa0a740c3844306ae0df46d3868b0d061b3436786610bf20e621bec68b0d061b34367837c88871c2c72e4355853a061c34586830d9a1b3c1aa8d9d1bba392c1bcc6610bf20e5472443558d9a061c1e68091053a1a2c34186cf06aa0de42218da706fb19842fc837c88870de41ab868b0d061b3436786610bf20df41ccce5b072b193439d437d8d9214ec4408c070c5e30021bcc357075a071403f800b0cf61b2434586830d9a1b3c6428daf1cba05d414380610a7619842fc85d51cc20df41ac8d17039e0de21becaf115ea180c57743798016321403286cb027a00a415882b521c50d766c582bd07b50d5e6f3853b1bde3644364868b0d0644d49044355830e02440058355094a31821aac091053a061c1aa863308850d56005863318c507be15b8a0a81230a740c386cd07a20d740488d9d1bba356c03083af03de39140eb8d0d06b22b3a048c35d01861b340c383d1053a1b2c048856703ae15c41aa82af07320d5c6a18cef06b22b3c456843f06f10d5e15a85710a7a071403f837d075e2c8422083db0c1e0e546798357159d0f6e6d7839580c2432a1bec5710a7a1b2c6c88cf9159e22b481f8379958e15c40c4898f01462b721aac6cd07a21b2c2f383551a8635146b48cef06b212821aac571038a01fc1d78b2108822df402f80b30e4a1f1c3bf83550c2606346c64355838a36bc6e5835907290246366818707a202441aa861086bb1b340c383d1053a071403f86d10d920d746ce8ddd1ab601841d7876903de39142f684850de107be6ad81c500fe1b2436591f301662dcc592871f03121f343a581ef0b12390a1aec6cd030e0f4414e81c500fe1b44364837906fa0d541ae8d431ad20f6c2f647218b8a30a21edc06121061b2c06382af1abe0ad45a5435d875e0f6c6d786cd0d9e19941ae8da087b70ebc0e2807f0da21b2436683db092617b4378c0610d96031c15782b5219515b689d8c7487b70ebc0e2807f0da21b2436685ed074f018436580c70e720abc15a90c286ab1b340c383d1053a0e9c1aa8730874f1b3436486cf1ad2358429d8661074e35921aac6cd07a21b241d783db16e61b341e8870b0a7a124c03081c500fe0d521edce5d0a76111a1bec6cd07a2071403f86d10d9236441be8def0e16379c1ed85ec84d7018413543db80c21b2c06382b31bb208646ac43998d9e1b2c88482ae86f31b340c383d1053a071403f86cf0bce19948a3837906f60f6c65b87210f9e1dac1cc821f16550e6636582a30c2635a41d78e1f16450de66e58d451b820ebc1aec64f172502460c386cd07a20d741bc80910ada0e646d345e7994a476c82a429d830e0a74175868b0d061b3436786690f2d10ee334863e853b0a7406280c30c861b340c3920086bb1b340c383d108750a760c381c500fe0d746ce8dbd00c2087c1bd8769053a1bc41bd8d9d00c2071403f8e450bce1f3c39087411c851d760ba8dfa8e83122c05945e7801631e4068807f0e821dac2f382b522ae447c0ca875d19ad0a766de8ddd19520ae414e876b0f9e1c840598e43091238ba3b4cdbd06f6377436683d11ab60ebc3658b248c231c2c6f343798da21b3c36582d903660de41bd86110ed214ec6b08a0719591da636486cb163e282c1d782b9191d184636486cb1a9232746f381990a76264a1bcc6c91b6632646a28dc503320ebc29d89988123002c36486cb18c6319c62c904906f602421aec18706ba0de430886f1094b12946d3461186f236341bd81871b221b4436486cd0d960f446a183af163e14ec3088da686f3061c1ae83790c661bc624f868b0d061b3436786690bfa18f2319c061038a18cc378837b043e129472684870ed11296319804701a21b4434186cf0d1a14ec38d828705ae12923b4c0d100fe02cc39087cf0e821dac14e82b522ae447c0ca8ce10ebb03740c746f1808e03440e2807f0d9e36cc6e28dc1092214ec059871b0e3e0a1c3e682d70f3a02a46e4845b0ca212a2319c6d10d921b3c36582d908fe18cc1bd875d0de2378472682b90a76282a3aec6cf05b21b243658c9d195a14ec5059175050e1c6e36683cd0ae11bc636486cb08be282459382b90a76379a319c6c9193237146e0853b16790de60c3835d0da21b2436683d106f215b4308c49f0bdb16042f4c51b0b4d15b603081c500fe10ec1bd821f0bd21c843e7876b053a0ad42b645e9996e441c726456d808e032c36886830d9e1a34252c0a908f210ac27b443b8d9a1b442d186c91b6635146e28dc1075e14ec2c48b6c86f31b340c383d10da21b24367847f03660de424f85810b4e13bc25243798d9e0b6436886c90d9a1b2c2d1837906f617b429d8993164e2cd458f8a0b0112079c64743798d9a1b442d18db3193235146e28dc108be0ebc2c48b5a86bb071403f800b18c231f46318c6700c2121c1bd821f01661c8439287cf0f8e1d043b5877f053a0ad415c82b7189a3174028835d223e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1637090588edb0904397876c8ee700f415e87728f0316dc017477f832a02921cac04f03520e52136c26d0ef34524214407380ba01ca3b9c07d22511dc603090d88543020c150470180c61c023b5c08123a11da634c90728ebb1594843475b8ac642123acc6cb21151d5e0de8d548ea306f490544238912108a3a0c07d24291cfe34c905a80e30174038406f80ba01ba0c7c07f031d09a60308268811f01f4047429f81020a7a0c8c07f0321064e03f8192884b018c212408b80fa022a210c063084110a60318428884f018c213426f80c209ba136c06104d904d602f81348267017c099413180be04c2222c0830889023603e808c8e77128c23242a381020a8a220c69908810d6e0b1835a8d831f2c36047398f961ef2398c7cb0f551cbe3e587588e531f2c39747278f9a486a319c7cd0c651c963c087c08e471e043db471f8f021eba38dc7810f4d1c2e3c087888e071ed43e446ff8f6a1efa37dc7b50eb51bde3e387b28de71f1c3d646f18f8e1d4235fc7cf0d7d1bbe3e787848d8f1f3c3ab40198e060062362c6ff00311b0e37d80188d831bdc00c46bf8de60062319c6ef003101b602e806c8c2b0184866461181be017c88944938376124a307c563214517b635586c28bd71a6436345e78d3241922eac69b0ba90d3e34f834e86a31a7c1a8427580d209d21c5c6cb0715139634e84e48a971b242a5454d8d9215322a7c6c90a9d15263648548827b019c09e45d38d36174a2edc69b0bb5175e34d85d68bb31a6c2ec44eb8d3a13aa273c69d09cd138e34e84e289d31a74274434d8d3e0d321a9c69f06a50d2e34f834a8ae31a64360456d8d321b121c6c6cb07190e2636583888aa31b242a8453d8d5242a229cc69f20f112ae03490268017002c64144a582a607b2036d1d700d912860e7806702b243c2249c07f01ba065c0c740738b1601ca1cac0cd014e029410783950419111e03381cf02c204f2221c62905ad1106290907288770ebc17c43db8ee61daa1cac6eb20710df6314847886bb0ebc5c2435783a61654107432f8b02130c2a7429d8dae0f320f7c7810f35062e3e6873e830f00ac20f4091801602440c38c57050234920c3c0910016061c04891c90d9e062c14e81ef050209ec16b8dfb065e14e45fe432f86f61b243658dcf1c0a14ec50582b71af107be14e837b031602448e4800b065e0d5c0f7827918d507be0058c670d921b3c3658c5d05ae07ba1adc069039e04f21abc00b0a724122197c00b18ce31e436686cf190a19941ae429d812247240058c63050236d20c5c09104fe062a10cc1cf0191062e005827d18d5061e63782811be502ce0ad84fc81231b343678187012234bc691818b016634c410c8d3b0cca193c69d8d1d0d161a0c2fc873b1a7108663648d31090e074c68e8061093e16042c18d2d07ba38a421082eb2286087c68f40b38316024468e80611a5e020c0c38d2906b634d40598d3b1a5e020c691800b18ae0cbc36886cd0d9e199469886150e82193c21f871f177a1f3423c879d085612ac2c28d32816734d48d68d2906b634740308d230016315c36686cf1a621d0438f87cd0f3a02cc6928175050e346c3348d390436194486c837d0bba030c31f40b39a520d6c69180611a6a1d0438f87cd0ee20eb405982fe8317024469781871a461b341e88d191a523474197818b0882111a0c5c083031602cc698418b837e018486340b38ca234e2048c1870d9a1b3c03f80911c22365c6e980b3043236e48db8e130cca062c14e8df2831736e46cb868b0d06180470786150bde062c8aa429d801631bc1438d7b043601848b842199b2e002c637821903a6384c14e8d7b050e37ca14ec6c9093e16042c1848700c2086c70783dd2286108210ccd9700fe483470b84911be6002c63782871af6086c03086cd0d9e384c86c85dd04320bac21d42199ba635ec6db82b704324322059c091030e38440598db91ba6365c34586830d9a1b3c33085f9072a386a059cd97053a02ca1aac2eb0c8d0a7624f8dd31aa206ec3668d9700c201fc3678e13090e32dc38f87cd0f3a086414e80c323290a7670986c923c2160210cc6511c3502ce6a881bb00fe018470b849101661c943e387b30a763314709409180fe061c00581c5053a02441aa81d3043231e46ce8ddd1c96390c030848d0c9e02cc38f87cd0ee21e741ab875d06fb03448f0821486af46246ee4219853a061c36686cf01220d5433281d3038a01fc1ab83db09260df410c871b088622b46ca8dff087e018432791b9196d110e5c9864f1bfd08660c3829d01220d540e9835707b60df424986cd0d9e19940e2807f001608646308da101a205d432782150b0612b43d387810e5222cc65b421980fe07140c3829d01220d54366835703a60f6c24984430cf61a3c34184a101a205d4143820d042a165435f821903520d441ba421980c2071403f86cf0d960b74158821922d64362250c061092602cc39187cb0f1e002c03084930ad9110e0c3829d01220d540e9835707b6179c2218ceb1b69110e36686cf0cca074c1ed835d01a20194368868f0d1605d4143820d042a0b5c11a819522a6160c6c48a4722ea02a422d847907fe451c01780d923d217aa1edc1c500fe37bc6d78e5500c2121c059871f0f9a1e74705800b190a03440ba82151cc2160c1d3c65109590d5e36686cf0cca) (ReplayFast.packedGroup 6 0x157c2d151018b9219ac35a50ff83a23762268c67109a2172a87ec371217943de36e90f5836606c402780a8a1e316d42e950e98b56171a871c335021a0d42870c62f0b62185a86cc62901460b6286bc403082a00ba0c3c01d030d43562948d5aa1a7014c05650d181da0d02867c25105a94336128835298ab315403850c780f60a52861c6a70b6219da860c0ed09ad4166372852120b11636251858ca17b1b942b850a985ea0b12851c20907a5423e1f884d4a117159423f5087863619a2842c52309f5420e07c833ea0f303f419f507381da40e2836c52709c541a635286b4a0cb03d419f505b864a0cfa82ac6ad09f941462ad85131a49412e31b8703232d41262d685c8a073141467c5027887e185a80dc5071c21405e21f861ca02b12cc28380f909ad404636e81b29f070dcc82c4c85891e3212730c32b1cb5397672e8e609db31a941b04e5d9cba3c140cd8ed89cc339847a54f818d3e1b7a7bbc4c30a9d3d66019806f23aa1d02780c39307653bce28290329da706740cb8ed29d9b128c0448eea9cc33c040ce8ecc9cbb065c0cc8eb49cb70a6c1bf4231846208cc34b4e558d2e08cc1c74e519eee06647ac4e4d88a61164725c55719dd39260e6914e9c8b086c1204e4388ba118c7794e3f9c7e16142c58f829c7f40442c48f808593033c16480a89c7703546e4446d8aba11b436f4e3781aa38ce0e980c89c5f0b7c1638e2d84520aaa714c1d121f9389e35186b49c4718242e64e0b8c0e1ad2702ce0506ea382c0e883a307520ba41c74e1f80ce13e270dc55f0a26328e25d8ca29c2f16b42e54e138d2217f2708c4b309ad383e22f845d1d6d383617b83b09c170cc41d14e0583a2085428ec6ab0a3931e663c84209c07033475e4dfb891231fc2134df98066117c0464def857237ba6f9c055024d37be04591c1239d37ae05c82149bcf1d1438c808c9b6f070c06f818e8a3b14746db4de1947e12a26eec4b3207d264e02189929bb30ba40644dcf89a6373c0374dd381b6037c7534dcf8e5a040a5becb7d00dd372e35f87089b9307440644dc58776074405c83a89b8300d40374dbd80be43da3d6c1c30f5a1d0c0c74dbb843a0aec8e74db78dc6426a1edc2f907b6473a6dac21d056e0a7a6d9c4970bc210a2235c08908d536be30c8391052e0e226d5c2d11b4f033c0544da5879e06ac36f4da18aca028c0db4d9d8412156c2d34d9b8b5617226cbc30d07a536461b5834c9b1b0dc42f34d8b82220d326c4c2510695361637286de9aff156c36f412b8ab6138a092c12b003a04926bec4e30d22174a6bdc4bd216d35e617483a89aeb12f42714d718dc21b7a6b6c07d010235a611f82c29acb19cc2e54d618c3e19a26afc3250679356e2aa84bd09c9330e041807d1986139a6acc07d0102332212fc25f06a1355605184829aa31ba418d86609a9b10446a4c4bb09cd351628286b69a8710442754d3f84b20d4a69cc5090d6d34d6375859c9a6703542ce81d320dd34c637386de9a5701ec0c14d298dce169a692c4bb09c9348e09b90689a37140c2ce4d198dd6080c1e74d178ab2152a688c411211d343e2918d0d80f610da684c07f01063272682c67507093406374831b07a533f637486de99f3135c67ac66d0d6d33ce0f4859299e319ac2e347818b721e02677c4c30a9533ae18291e499d319e436f4ce183ba471266dc5130b39335e10081f70191334e28186b6999f04741a84cc985ee0b02662c0fd0349330e1f68468997709641a54cb785d632c611482ac9953020c03e8ca8995b020c0408ca49953128c2334ca780fe01f40f381a2994b16b430e4ca3823a139264ec4b30a85326603087932296437c8a7800f04d5325606680c8991f155c2a74c8d88aa11641f0905c99171c543c64c8587ba320e2148c7f8eee01c2389d11d0e2531f62af81b698f31ddc0374c75808e029a637c0bb0172190a2d2c5330b3f169436b859e98d7179c2f58212826307241ac81308a93130c2a985730a91319e09e84ef0305318e28d859c98c3074410a4c5d98ba122c24a901498bb406c244901698b30f1406a911f0352013c16882cf014e2cac2b0869d18a1315e2b186de8dfb020437e4c55a1d209aa30ac35901b61854876813098a30f2436f4c4d8976138a5fec4b30a7d2ef60ea83a8957f2afc1374b9389161c9a5c5c03308c62e1603791d501192df6388871b09592db60eb813c96b7058c1064b4f861a464a10cc06704312d2e019806e96930dec0e2818e967b0e7c0644b3583b22b02595c1230256038c1a54b278a2a2c8e25d90b69643162c2534b1f87ae108257ac26b002e10a2577c49f13212b06178906c957f45242134abb8116040439487169573484451f84a6944f162c908918303d926964d281009423118c0464a0b8b1607b2504d07b0d850b4e16986de87030cac1c04a07801210824d2d11d0e552686014826493330424123802e9327134c081477f856a1dfa4c8c2f10c8922ce0ec8788915b0ad40544881806601c23e7c22d04c91f3601b80708f971a7c34c83748f9317943bc915c8f8f0f5c21447c181c204f23dfc1c301be04ca3dec02901ce0d3413247b787220eca3dad18124211ece03787af8e0e44743ab47ada25604ca3d5d11500e11e9e04587170f374604038479787ca0f8c34b478f838e1c9a3c5c64f091a12a23c4c2f10751)) (q (ReplayFast.packedGroup 6 0x347488d8d3b0d161a0c40f4ecf8d9602fc05e80270d92030422c83ab012139fe19883888e7f1b8c39f4d6d85ce40f26acc805102a02a22a0c05104c902be03e80af010615046ac4cad88aa114c25e83e109d1313622a845307ce152a2a0c541015e208a432c2890cc5208e03e808100fe3b2240ac01f0042199e15680c708a5150641c854110464254333886505d62052432d09510ca116c156802d08a6127440ac083010217ec42e88a6902717bc17e40af90721504057866710ca116c6268813102a39fc36e86d5019a168c06786671026020c040861f1ada3f247e38f650b1232b44424d6d8172425415682291ad93b1e33885429cff199c409886500fe020c0408f5108b602a400f9095055a0b7c22d80a9008e01441474c4d90721504432845b189a02ec06591f708a53136432845b1046456473f80a89153152c44ac695071d208e409866780fa0204333481d8a2a3132402c0b901760ab40168452815f150441c807d010202bc333c8a9100a187c6b48894815f20e42a0881d015e208c041808100fa3b7c432881308b6199c0678dab22b239fe02384308ccf020404186d50cce18b430d4823815e20e42a0881d1026425441180b9055a08a418e8d6d80fe020c03e8ed101960a3a411c8390a82204c057882300fa020c6acc07f1da1221e24f82eb0191208e84a886508b602a400f804700a20ab416f828e815f20e42a088651026116c0088003015e01fc041807d0102126c229802d00420fa44118ec91e9e02a40658e7f00e21c1c882842910bb16c430e482380fe01f484a82b1055a02e417482eb01520e2c76a8ecf1d8e1a2440fc5ef0c02229a40ec8651026116c40ac81f0c56020c03e8081058611a430e823707da16a42eb48138c4e188c6568898900b22a4311881c8a8320e491b882300fe150443286dd0daa01f465488870a36169c0ee8203034620122a0c8230ace219403f808300fa204c6b68ca908d2150444383ed07e221f428d922f10e1204e42e88230ace219403f808300fa356491a8ca908d2150444383ed07e220544098513245d2176411885ca46f20e44118865246e32a444352378dba1b546315235903a35b63138894904721946b68cad1046189c44f4d6d8106020430d808300fa0204160864f08cd2196432862510d1219644f8d6d246a18a44325235995a2072432ccad10c948ce30486b8a4631454271522f897a04aa915c52309f122b634985fc8e030cc41c54641893a0bac32042fd800e1c020f0c7a10c9e453c25684a903c2116c45682fc9fe7127c0ec85809f773fcc80086131f7548a63048607184d489e1f88e16a44b156c2724ac180ca032c5604c75819631d2911c04901c2056c091521f897a152a90ec6970f2e486e2de802ea433141435952158dd2199284ac22f2129484e02285c507f146be2af86e7235d483e35685f68c7f089c13a463d8c7a031c31f4f159e2a39cc1428f10a3bf19448ef520d88c600fc24483d7163e1e348a586ef0f420fdc28384a68deb01fc06f81c30de9444e10791130419482e19286768fcb1f9428291670fe148262f7826aa40b15940db52038ebe09aa900c0ed20a147fe33f86790a0147ee03384f9018202f46ad85809c27384c27e46fb8df6090a722c1bd01b604ca3b9c1cb02651cbe15e877323f60eb438b872f1c8a0cec1ba51fb857a022a8fcc2f7076d43ae0e490ea80db06f403647b381b6053401a87b2a3eb067404651f38102087c35f51f18ac634928f6c5e523d3326421480110ee3005c3b851e780d2479635685fc8ea30d643a851e1857a023a702c3bb1c09476e30f90f0a3b30f1c36f51d7843609a28e8c29b2051473e03391c58d221a1428051c18d2a46e63448500a36f1c9c6de8707000a01ba8dac21f0ee146ce11f8342a35f188c36f47af8cde0cfa111c7af0ef9088611182210ced46b63c8914b20f6453c0068132a34b16d42ea51a38d221a1427e51a18d3e41028cfc6ad22d517fe37491148bf717fc34285faa33b158469251958c5235528c8c21b0ee1462e1ee8444a1f3070c87c5189896613528bec821106608fc44d517b817a02d409f82151001320e3108452800f005c0038c82a2eb187c2e951718aae3e02400c06700ca20028b7c707220a1082645cc8b011943f635590fca2db019421a5169a42e0bea8b3d1690d56148406080bd00ce459c2c0516b80ce12ec27e516980ce148427c5167898613f27b6ce9b029239e2400c8011eda39cc0338065028239e27b6c0671002019474148019002051c0a68efc90033c0c0a18f2e8e5b1cb403747fb8ff6200279fc06700ca3cfc74b81471ed9455e2da85fca2ab1c343c88421001201ba380c70104d5454e10d826a8f37129c3cd87a0a29b02ec05c8646a29311bc6f7c3e108a11dbe1bd82b90ede063c00280131bdd1dbe3a387450ede1c643b580070115451e05290410151450e29d8192873707341cd513f898a0fa434b513b80ae107c26f84348cc7198c36a8666a273072409a513783ba0eca89ac1e3076544ce24e83e908a544be66b9102a25344a489788c301f226b2897c0f501fa2492894c8e912e203dc53e48018fa61f8c07e87d88ff744a43fd80f9100144a607b80f51051233e467808911794486480860511fd445e04481a6a22b1b2c36f51138dd61b7a884c5ad0b8d441e33684d6a207) (q (ReplayFast.packedGroup 6 0x13462b28bc317ee301434c8d850dbe2dbc3718bf110f6159426883ed1aa9134605184db09aa03b42688da1046e077416e82f5076d21ee43d8507125e48ac93d8137098a00bc2078d2ea55b392c0ed8385054e0a5c5a992ad24774abc91d92b0a57707740d952b9852e329295bc6e70b394ad660785030d5a4ace27b8691241d48ee21c923b0872496e2b28ca524b6305c93e81fd128a46f607c91bca56315943658d7108724992957c2a716a60a5c21c89b8a55b392c0ed925717cd4aa60da929581da0cfa92bd295151a495c95452aba0662c5a954c5650d9635c462452a786220b7294dc60920d14a660f980c8a52b127422c928d87c234ba1c2c38519fb10346974b538aca1b2c34d86df014633f43738d2f080e2d4c705c0c108b12d4e2b284070836116401780bb018a06d40d9810504290e1614b8439070a4782546c6e70cbd0e1621c8297070a2a2e25980a30aca06d407684d907da34ba1c2ca8d194a2a2a0edce4b03b60a5c21c838516a6487c705527f8d5a13da86dc6ad0c01382e65292971d8e06245a34b53852e10e490f89b9994a2fea1c2c1db070a26e44ee82971c162d4a4dcce4b03b626e41c24e0b8312436a59bc6e11c16197a4dccb3713722f0c935c0fd22c5382e24e82eb1c153b1e763861c870b392c0ed8385243f298415980c708b240ee1f4929494c70b7c90f4a61846608a42ea4385852e10e48f08a63194a0e145308a8b031225c2531ca63151a25cc0c48c9c9c170acc016845883b7076c81d82970872382c5f58be7254649aa922c4c7005d382e92282a503b649fc81d9299052e10e4946929b1c16186c30e862f0ce64a8c83c89d69c17382c9528c3e9c171a8c705529b93c203f482d8b1aa51b0a5c21c928d0c3a278c2d486710ce603f494d528da51a276a952c5b5241d491621c81db20762ac455a92452547103487852a19382141494fd03313154a7607e861d0b5219c4339929b8682136411b83ed0bb14a3607e928ca52b0f842e95285950249e62829243a066295a81dd27f1c960a5c21c924320761bac93c92692476494494b5279a4862ac45f3928507da146c2cf842f20e213e281dc29724861574365903b0dbe19e493c9295247619e494b80fd24e6490294cc49d0c854a565f389dd207603f460384b3249749cc26b5243a4f24a5491d924b24864a5e65289cea48703f49219264a52b2f9c60f89dd01fa31242828e11180d4a4e652861d139a19ac6a252918c121ad43528ae6a51f1ebc35a528da0b62c52941cef312d549fe725927f0182112422092832517103491e52838dae0a9c14b92830906028401784c724f54a260f381a6a50710e41f6928924d248ec65289cf25062fea944cab117ce0fb494252878b56180c2e35285980e2774941c0fd09661362940c4b3241549fe725845907ce49ee355852109ed49de14982c70521496635485f695972b2c29291f4a3ef03f407c88caa3eb0f9c01586ab1e1b04f428041db96ca076a784c3110cc93c1e01783391c7f131c34b4acb8d5613dc34a8aca96cb1274188866295970ea41c541db8622392c22c83e107d2174c72581db059a49fa0edce4b08b20f9c01382a505ba026c06481db21fe073c8dc838a83b710e4725927708b2009c1f0802b004204a494082dd08e20a9404d80c91e1a06e414b845b03b60e4493d8b651596329471f8bc71376498457d4e3f97b219247844b65971e2d945e589bf17df498457f4b6596ca427c4d84b658c92116c78389db131238fc81941db852e076c93c9259159632945b28bc717de26ec60a80fd237a04e44994b6597b238fc8fb837502ce47d44e74acba4922d9471f8ca5159640cc5c05259a4b22f9a939c50309ed3c3636586e724fa1b7c87f92729e1338fc783926313993c1e07e81e71e1a3c1c784848b00c6474a8fbd1f7139d2d965b28ca516c14a063708668a4ff11641f0927e9ae31a646b8527f89061b5c334527d8dce168a93dc29724f349a455852778dd249d618a8668a4e71a041c5527185d244ba937c50509b5361634c8d84a4db030c10a526b8c3618bc5f05269994a2a9a933c30d05b949966528c38a4c740cc4c2526181fa416a92fc0fd09ad497660b925b9de62c3292ccc4924af307c92acef3162d494e28d842ea4a303f430e8673067d493e2078482a42b0c5490a524d8836120a925cca5182d4926652861d178e26ec3399078a48f03f41a15245a1c22ab2921c505248348e426b523f8d461ada91ec2550bb548ee6528bd8a47319c430e523783ca244291ac2eb0cc548be07e84daa43f0bac33051fb80f605f28fbc0fd03ce3c0a8fac0fd03ce3c2a8f9c3110cd1478653e8ca51501403e26b8f7f8cea0cfa793c2eb0c8538fe2818f270b0a162c71f84d31e193c9e793900f0b0e3dfa1c2c61d0ce616b41c28a60a3931a9452e5195a0662972793c4d31e4e161c78451478a0a141c47851438d96451a633c1d718cd266612b89988dfb071437e47bd81c21ef2726c49d1c99446e3028e269c93018472446158392185281ec69307153f2601e91e09f8f01848f94f65838e450a71dc2e31c751eb606f87ac9ea31b9c3344f4f8c4219a276fc55b20d93b562ac854c9da3155490f4d3fa0a247ea69dc03b23e934be2b291949a5b180c6cd4d1f8ab233ba68ec3651a7d207e03f80831a5e34b40408d1f2392) (ReplayFast.packedGroup 6 0x22a62ac88a8810f069c40a80868edb4a4c95e86e7183d021e8f980870eda10e44f649ef8dc211024f6c0fd13da27bc044905b08d20fc458349efa3662ea24f6c0fd20b627fa3b6c43913de29cc81d8453093a186c3b68aae936346942fd82770cc5021e04381a7259121c695e8c16810f069c0438815a076114c24e8803900622a23b6c76d10071b5c32f476d8d361b2c21c86df0dce1db4044846907da174c2ed9133046e42a4331476d94de1414333d0331499021e21c80870dae2a9c2a3d0dd0c5a197a043c08723e61b2c21c854721ba18b453b83f108d202244f8861b8dc2197a2a3cd711549021e8f983770872151c5538a7707e211a49138089010e08743b68dba8a8f2a84652861b14e227b4549862d01121b9c96982c08587152c33f86de834f47cc3338a61034e0b0c2a38d1f1361151e14b84390a8e1ba440a8ca51359151e14b8439194a35644d68b610ab231340d980c703ba0ecc1c8831e8587069c8f9866714c20a5c40182c3212a0a5c21c8546900710e48f982970cce29840d391e08587287c5cd82c317a5151e652885d0c362f4431685fa834f200c3748815034e47cc3338a61052e151c4b98965139208fc15f82f50cd120562ac8a348a8f0a5c21c8a350ab24a5a0d3c80323e6199c53088151ab20a5c0ca812910e228cc53180fd0dd21b2c21c8bad034e36142a38a1507e2495c26d4a15942a2b5c11f8b6e94c70a5c21c9250946710e453984390c361874652862d0b52487c92c8aa490e31ba484a8297087221c451980fd1ab210e40d38a350aa6298c1f8905b24de2bfa531c6af174633e251ad1150cfe152a0d3ca35175202247608c87222a069c23385530b123042519c0fd052e1ba4652861d0c3619c42d8862d09ae140c28292b50aa61672438ca730c361874652862d0b52436c90f4803a3e6199c5308d59212a0a5c21c8a63100621c451989db176e30c42ac81b507e2152c07684b109b128ce652861d0c3627342d485b10c5a15645198c2a96a707f40934871900647cc531866714c2425414b84391702347c43889c916a6446c91d89d090e310e414b8ca514c621c42a98cee970310e45c08ce19a3e25ca5c0c61b0c3a329431685a912e2487c2ac8a338c021a1c2a54803a3e6298c3338a61052e10e46748803171a32945c04803a3e633a4531866714c20a5c21c880314662eb2531c6e115a6114c0168a6305592eb65208bb7058630c2569c6e1252528ce0ca8297087228cc569855324912b4e07e82970d9610e46b88ca5182a2eb43738ce1248128ce21c8297194a03f40f38bad15a6217492085030a7a069c0448a3295a7329482d8ad2975b28dc88b8bac9007200c5398ca50c36187490f862d0b524962161c23f01120b0a674c43923e60a5c3338a6115421abc40a81950252356467480fd19f2140c67785530a8e49245168ba309ee304411f80890d121d647554ce988720a5c55090950d9629cc6528a930aa6329430d861d1526487c31685a90dce33a43004667805200ac3334aa1a57a49a4539c9ef154229cc1f892d9811211a2530c8152076114c5309076a4d34af493452d780a2029a96ac325255d4b4e17a8660a5a30c4416b52cf90d62aba966c505247d4b2e11b85da860b0c4418252c981fa0cfc963c323071d4b1635b866d0d7240bc26a85c5139d4b0e2829194a58300ac9585293893a197a8f9d29323e54afe1c883b0a57b03f481c52b1a1ae174c2ed83e904c200ba957c23706794a4e36b8ceea4f70a5493ccc7505b9199624e8664a4e7132c2a552578d5649ca91dc503098649fa90fcaa110ba2a7a8dcc505137d3dfe07e8ec79efe13625d1cbb70a0a2e8a725c3f109b52d4e6528b5307e2136c07e89dc96a72edc43e89a6966f2cdc618887d13912cde30e867109aa135c1f680fd225221c44dcc51f085921f607e8cf890e34a4c4dd486ba4f22a5a401caa5194a2aba268c42d009a10d21c2c49d0c8d0c1612a82d683b70e1418280c508b20f9c0ed838d03aa46e41c7430583b613441c6878907520c1433144d18d961ba418a82d705b211c41698681071d0e160ed85571151076e4018e4b24f6200c72581db09a2487c1538b5283b7392c401927b03b6392c268880283b7392c40181db052e10e41c28b37107221e445789b911710e16725880303b60a5c1c2923b24ae21c2401ce4b03b601fc14b843910fa200c763886a900710e414b81db1c9621f441c807f00fa3314763880290fb01fc43e8c9d10e14ab643c8d0911053c2624e8f08a553128427c4abda2c60cfc1928abca523079c0f18932a51b23cc8228a5ca46f48dc4cd51cb818a0ea25fbc0c50279076e72581db0aca028c5fb91caa4f7028c2b291cba4b606d40d991cb02b205b427c51cb9be6049c16e801f2395496e014802b0566031c22c4e0b81da458a6aac02b0042049a4dcd25b13712fde0ed8e4b255a134626883850146159414b84390c3a19cc9544b6f864a0d02268c4d116de2fdc67e8bd297ef4a445f14b6f99fa2dba5f8d1bd12a52dbe1c284d1054e028c5458c0716de307c5f88c330c121ae428185090b3e07f44a94bf1a37a2fc44a744d199fa13425f8c1fd1b42043c082928d005d2a2e0138e0a89a30a9c36584d115162f9a5e1c6990dc61b7a5b7c565096606d40d980ed2036135c4a9850302b213e243dc4c5005d)))) (q (q (ReplayFast.packedGroup 6 0x40ec22c849d13622f843518ce08ad3187c81d84568737076c5b5839b0dce021c0ed8bad17e215a43108a608ad31b9c21c8455093a29ca1cdc1db175a021c5f88b6b17da2f1421c8d1b21ba0e6c5e744938cc617ec13f8434873719241bb862d0bba124c336839b0a7e15a431b44938d5a1adc28192b287371f148f787c3221e19b433786a50a7e150c19f839b09260eca68dd11b17c12fc60ed8bd894e7197c5398623047e28925d6c1db150d2ea61f38ba896c33bcc529486b8c463c22163c3f12311076e04381db0c42115c22a849d0c46031c01682ad018a2a845b041db810e076c43582c70dc21a644ee8bef17592ea68fa852509ed21ae04382c703b621ac3738c07156231244ee910303fa2fc2435c1db010e21ac5d4903b08b212744d88d1a99c3338435b4d1b9892307c9668c3e9753151c6194ad39aca0cf22a3cab1148631245d48c1e83b7076c16380870a8e1d1e81d8ad308b1151e370869908721d1c5f78547139d2fbe36590408e8f1b845d641db83b61d1c373808717de157493e8d1b093a2a3268dca8b08b2323401080cd22860294340838f24e20e2a5f7c7470dce021c5d641db8e8e021c0ed86e71e1211523a3c0870e8e2fbc81d8459093a354481d8459018a031c4d34ce9996a3386281840d085932d635b8c118d461a945894bef8e8e021c54581db08ae00b49604bada52611523a3c86b058e021c3a349a9847e357c57b4747887226a45d687471872292450ac23f1abe2c723a3c4b30c920ddc92e90dd142a03cc29f8c9d0932071c0c787470e06446c31b4bad97e630345fd8a2b175314145b2c23f205d269e1d4831e90d7021c0ed8b6508a91db607c8cf8858f021c163886b2076116424e861b15621db4624486b858e21ac55880fd186646cc521486b810e2a2c0ed8457005a00ac958808703b60b1c4354871833611a2435cc0718662ac45dc84b301fa0fc426c46658a0a2bea163c9a7010e0b1c435903b08b22b4c07e866490d70b1c4d380fd010e21ac5308870966f08fc824487198722fec56984b308b20f9c355924a90d703f43708665a0b62c72163c195058e076c4d380fd010e2854332849d08b2008481d88710aba323493e8803819a0292332c087134e03f4163819503b62854332903b08b24a4c36b886b0a06200a565c5030869199632f86e710e10b1e043845508ae031c24e802d058e0ab46a880c5018e2d82163c08708ae0f841f48455093a031406389a7087248545b08297166e2ea433282c70bb22b2c9324ba988721b8494e9264966f115424e9215018a031c5b08a8d052e10e494e86af052e32940ca8b370a0a49225d1c0f711e52e6e33c867d0bed0e164b98384934f021c4d3843917362a9c86e862d0cbe1b8455b4b9ba07611645698ab696df15742ce49a788722dbc86e862d134d2e0634486930bed269e4d3865e96df021c553903b08b24a4c4d3c6e7134d2d861d4838c95d718b43314087810e1b746774ad78dfe1e4a33ac67506812a8618d866293070c7433442c38a0a2a52043c2c3010e347c4db4087810e260c8f9896694e70cf433983230c3a185c14b862d0712198c1c890ac93070b0c4c186e708722f9c2a38bd8930710e4161898294af08fc6af8ae693b70c6c1e649bf8dd2295a4c6c3ed1a19260e5f38bd9179e43743168d510cc62dac17a81e7076d25ce8ee866892df47ac33442c3858647cc0438967881a25962e985db0d261d623b4c5250ed12586281876890d7135c26d867507da4b2c1a04803881a120c8c984368a7b030c10642c38586200c043855723e621ac5398d1f12e625944ed823f0dc214f41f68f4f09060bd404282c490d70b0c40191f3087221ac4b7843912f2259c11f85470dc2357c4c642c39006021c2ab82c312c2260c4df4a5786363d3a4dfcd1f137e141496249618586200c043855723e625844c1c6e71469258621c886b12c225be95c88a892c34b14282896114c6260a435cd1f139d0b0e4018ce11006021c2ab86cb087221ac4b786e7058525c6819896a92df16b430e829711524a0c4b7486b9a3e25c2401c08723e621ac4018a5701fa155c53991b30d9635c45204a738d9635c46184a578aae03f467c8503256e4af45f74803810e21ac21c8a57194a437414b862d100529c61f6848294af03f482d8b0c942b0d0c19f86750cde13642e286b490d7155c50a886b155e1a64370911490d7155c3578a7114ae40cc68d886a94e31b9c9674a15942a2a9c530c4390a8d285637386e11351272618e8cb493532adc4d3d2c31539268e5758a631445205635391aa834f133c19f4087834e22a404389b7010e2f9c0d38815010e47cc21c8a87173a28945ec8089047e4374162862d05ea198a4b1c27f0861021e0d388a923e6021c4bc8963134e25944d189c92076114c24e89b10c3627444ed86a3093a186c4ed92930dce46e435b49a3847e0fc44d189db0a7b172c33885ab09aa2744281853c9347173430285cb13a219c491d84d492c7069c454808712c640ec229849d1362186c4f192930dce275c96689c492c747cc0d388a9010e25e421c89a312c610e453089a892c710e44b1896792ce1b842a349a39152268c50a4a63847e357a4d1c9a314c327b44e749a3934608fc8d992c51467134c70b4a159152258c96285050a8e1b9c4b049ed87e2329423482bb244d) (q (ReplayFast.packedGroup 6 0xda46c545d9896646241f685d909ad225644a8a8b031e0cc41d2436786ce362a545d0fd1129263623c8a8b17e12256203818f172a22dc524870117e20e447068c4a880f101c4c6883708821b5444a4ba18a0e2eb24c6c331131929e624d8454931b0dac65d496587da223612c85d68d4f0cc431292b88bbf43943c645d981da17622b8c11904c60d42203c33b111a43f4203441ba58a014c0da440792ce49c420385591a3e4ad490a9167083635e434a86890672153c24d889508a61b544c6802107c215c484d8177211a4b12203c967080e16d453c8bf2880f25942ef903f24e2101c96186a709662e846208a3d17122c4c17b92b520ed2e865dc832517412ee68618ba19636438456e46a79742302c6008a2b16e6128c31791dc8bbf40fc4b389ef0bbe16d45c78a43188e2c5c17b90768bbf27bc938840717ce2e3c5218c47177230fc6038b1705ee128c35384b30cb2195c2ef920a880f49343128406a5872e745e28be117d6438621f90e0a55f35e405b81d121ed35e61c78d7907154a2617b8654a28710542eb508d9be6175a81fc96721fa4ad45bd8a31207e308c17b8b0320ef0c946af83b7067e08dc0ee80ed0baa1b740d8503fa56a187c5f9d2b90baa0c8c957496593de259a203c9650836101c05e80bf07524a2220dc62512ca106c8464a798daa11024b3c88d156e259c938818f111a156468f8567150e2fcc53c4a898daa0f4a53cca870a0a163a4c6d21514f1259e54e888d92ce063c4468d1f0ace2634612855918962efc251859103ba06cc26180850a9e10e4233498d831e347c2b38967111a26342ac9271151214142c78bf383ba41cc0d84a89973a2fac251859115da07748a1498d92ce4ad4581888f064a263419e8337067208dc86b85d694f343dc05c89a6911b15644464a6f8936114a446d2b50c3e45d495c841508061a5419b833920ee114c2a74221852e18620c7c18f04422a3c544927114f214149584221831e088455b47ada0662962110c967031e49c411092c3150d08869388a7b09662a5c537843f207e159c95a888d14a21eb48198a950a0608825f8c61f112b4ae44b283370672435a0c7c967031e225460641a7834e430a47dc2710bf9225644a8bf31892140c2598bbf207e2fc42b388fb16392fce44a84b309ae03e4076918907da31242ec8323177e40fc2b38b1d12b2148c47dd0c30442310a44ad27117d9063e0c78bf3112a141467a903309aa135c1f680f911f61adc35086a315e216d429185d70bfa09ec21952c7a0662be244ad271178908f6284876c831f259c11e818f0a0a46241f68505256a47ac817488d8cd61a94351861715fa18b490747ad8b62217433b8297258d088695a86ad0bfa13dc84a8894831f307c5d284b3206a01fc0ca8377247614243d6888d16060c943528363067a0cfc1108041031d48e630f91a4931b2ea400f833f01da4b2495c44b98c3e176a11ec4b9047a49c45f38a2515da0c9481985030a1624b419e898d08c919c61b78182897349c45ce446983d20eda11ed271032a17041bb886f10da286c5e58b97087e2b8419286a5067e0cf411e8239031e19c425b84b90c3a18cc15d878307f611a20c7d03f0cee40d40e385b301ba063a232c43f08ca11a42c282bb247214fa0c7c18f25971d1436145d9a56a1d645d485d9003e4b2636e92c5836206d406680a8a5831adc33684d4a5734ad43ac85d4a56f096c2ed52658b7216dc932508da56a18942e985d5080e423493249678c4a259a926c5650c4a027c92652b58d2616e45d4528987160e3419b9288a56701940348292855349741c44235804a08d415480c8a5134a249324087810e11e2415c82b24c94ac68198a4ea54716c43178618a53b1a9435952978bfa17dc1398642a52701942185289817e0ab2941c1d1036149c62089230a4d349741c552659752497619b8339005d496610a81b297ef11545fb8500a4af06c40da80cd0429495662282f7148149461f08452a4971a6c36583370b721a5a918c4bb0ac648c2924c1ff07a1490628184eaa47740cc581521f8ac63c2625d8f08a43b181c32952158186076418f51f58c4a4a8a8f9c69b0c4a2fba1dac39103ba0ed26c2c325067e0edc07681dd03612ef61c5838f05d22ef2516cd85145947be0449288a3d708dc2eb51e18946022423351dd85ee195a8dcc5b50bad46ae92a8be6a2872d7c0d850ad8d9600bc19b921ca1530f8422b50898d4a2c5a820c5030f5d40ee11f8e229e1314ac2714ef3948636ee11f8d5f162d361611f8d5f15fd35963108d709ab3188c88a4d518d5a487258aca631629346e11f8e1699c309fc2fd4341847e0d025f8c32516392bde57b8a6314512eb60f4858e8833158404f841909052ea61c7908907151d1e07687ae86830d043a385ca96bf03b482d4aa18b7209242ea47af8f5e1ada539cb5f0112284a52bc6a319a5287e3518bb490d716e412685d48f8b1ab434b47c38d421ada3a3c3ed01da13a230dc49d0cc515a682d903301da140c272439b80aa13a20edca57143d021e0ed8be7010e0e6c2b486210e8e15a41cd81db0872186c31690dd17b1186e310861a8ad3021c2b4808708aa031c1cd80c508ae0ea401687c3055a0e243448ba88f871b84435439b873626fc1cd80870ad3115424e8aa08737021c0ed839b0ad22fb430f81db010e) (ReplayFast.packedGroup 6 0x28924fcc60f04660c8c5ce460f84660cc411a860f0a0a2a1a307d093150d112e198844b0c1d24be0fd8c4091f740cc41243418ac616b41a0444ba142158c19c83370d2a3b442a7857f188e269c08d80bf017200bc10a844b015206ca476c515252a3492472c6ad0d2e23662dd921a88cb188420584788467119411988d891c708fc87048d99462298c58145bd8b7a23ea232c4650466236454e85630a06328a46cc465046a08cc5e78a9d0a122a2c49d4465846a08cc91d4367823a4b0a119c8e3046a1194285823306ce236453190a11205238e11a84650a1608cc1b3856311c6428446f48e38a0608fc1a18e1701da4b2246cd0a111b1235681989fe88cb0d9c2b18233046a1d1c6c24233846a4a7446a850b0a0a119411988ed250911964f390a1119908ce2d6823511aa142c2818233253a0d9c2b190a10976138c59383ed11c611942e548d5846a4a748ca4233846a27e411983670ac6428425d88e5258e140c28584e311aa24bc1f68d1aa58f27e411992c70469239694e89f904660d9c85088e5046a411452749db8dd2276a958d2b11a3d27e611a836725a6428496d92dd13f2411446a52dd8976158c64752d386ce08d494e90a125a64b6e9588ed0a5a727a4472850b2415323e11f8c8ea59f08fc52452cd8ace163a647c343067a03b43398c8f09d14b261f684eaa56315fc6bc529d86ce04746f5c5631b0b14546924a15848e095c01743bd8b7617f21b3c235077a28541b38deb1b0a141493292b1166e4a7452e52b1a4ca1824958823f14c6489c57c8add163612cc8c4856525730fb404352b195222ad416386e906363d3c53b5265a06628121b3ca15077a08d46f5850506ce12cc1b290c106990d9e1b38931208a2be26f5c233077928561de8a25256237aa2a3c23717750ef611a836d2592285428283bd0a8e4994259924923120b1c1f68a770aca021c29fd2331569021e310808708f2159c21c853ea4cb28ac9328a90a1274654819926514090ef61de8a15944a37ac5769045151624b211ac36d031e285461c4233871e1d645d49095071e08cc016838b073e156468f84c30afa153c11a909308a531061b78d00942b0db4524836d2572268650a8ab68c1f156434a86890672345c2a7857d0afe269c05f80b90c1e26842298021258a02a40d9816d18814ae61b692b918494b266bc92151a3d4ae695f92b8a5870d941a652bf86624ac295cc36d0e020cc41c8875906620d440888959214a2e52958c7591775268e4d18a84a4cb08fc519d1b3146640ba926d1c3094d4926282902f2312171435c521fa06627e2905cb6525612c5658a8aaea3e71adc33585c89b770fc46dd51dda092195415b8bf2a35709e42fd4a6194c211e2872d03314a1438670b84d30685423618e8662a0ef0a1c1a85073980a489c5cf4d918c422fba679c4a319e5359692480c886db35941b6818f182d35961b68a311b220db46b28b031abe2a72779c0291751359611f8a9c980f298c57049a18ab2112c087925c8c1f0854234436da1fa0db228bc5171a49149619c8ba888cf01544d043a58aca35921b6c18f180e183c1b68b8317f62ebc61983a513de30da1d2c43f14721aac25183a505ee119c292808521360edc36b92ba9b0b3bcc558436d9b0a301c4f7836c93db10fc4f64dbb89b6489c076823706a136163078d911b0a36ec50c8a43087e1cec1f683f1243e28926ddd0731b762ac2839d073047e357c70b83ed15ba489c90f8deaa0e729dc21f873b13da0fb490f8a869b0b301c6c88a2b17cf2a4411f8d5f15f1201625185928c1f063c36585651aca183c61b860f031e15946c88b8314722a9c17b8d8516190e9651c83a51289183e36585651aca301c402836d9816291c1b68ab5047e357c58d436d86620db4307895717ce2faa81fc5210ad93c2607c83429b231aac290836b0ad920163558d91100932ee29286ab197537ae5438b73847e357c576480596e6301c6f588051e12237c4f98b27202a2892784c80516e60e944798e55847e357c4844deb94560e944984b738d562dcc6c8c52519770dcc2b64b73980e2dcc48b8cbb14da2c9c80a8b6a9977245c198860f16d62f9e5f3901a991f0fb42e54c478362495c06181d1063d301e34c8559180e1aac68f84c30afe15f42a78c0108a60cc419c802107c2269c9628f090172049c0548525036631060ac84fc980f156434c86ab1a3e130c2bf8c8f22ce112c600925d013e269c0878deb036530063658e551751043e087809f03692fce2d6861897e3007c014812697cf03b46c84b9d847e0cf2476d0a111d9263607c905a92cf08fc913496587e24422402c3310eb20dac29c46a787da45d2234c1b1080f06cc197c04f024d063e0c7840712cd063e353818f06621d64380838f05d214e434d832f1a3e48541d443bd8eb211a2197c5590d960e7c1de83bb222a43dc05d8805065e3b5244ad033107d1766822892888d341cc1a843a585ee11a20c7c5d9031e223c5f8418f8bb22254357818f0662308c4b283a516f5259651882f7257e1c022ecc5d90aca1034312898d0bb247cc44a86af031e0cc41d286ec8bb3225493891ab112a1abc0c783310bb2187c95c45d9a4e222542ec8bc50a0a4b1a2ecd271112a1abc0c783310ae217645ce887717d610fc93289650e75176628283310bb12ee68198adc9517))) (q (ReplayFast.packedGroup 6 0x21de43b88b70a0a223a516c563206200bc08584e49453157c69849e9966645e454349a98146422a4d3c11106a5268e7f28fd1075e3dca4d0c393121d258674a8f17029a3da2471c0e301ca1a5a40bc0bb018a08520fcc1f9253105b60da816d1be51fb60e981b082db06cc0b681b48e8f1b5c0d8466781ce13f22d2c097036514fe1ce8b3c89ab1d641a540b3831e157c043850309aa02ca0edc3710e7d043e087906a8167021c281818f0abe02cc3738d910b4e1a044d4410f991a112483a40b3810e140c0c789610cce14fc0598817148616b451289f3140a28ac3529280816714fc3338087031e076c0fe85030abe169490a8d79134e06c408786950d1202fc92e83ff016610ba0edc7471342076a3a3c7470a12238c479474795da1d1c5318a828e8f18243f6453f831e021c33383311de6140c29f859f242a15e4545813d0e8d268628489528e8f140c3a3850912124a6c4ab474795da1a9435a86050c122f7435691a3252d199e3338747134229224b0cd7b13d11d1e0c786e312c2021a333c331010e140c0c7853f0b3e48546bc453f831e0cc44d4411b86a20a1c21a4087831e021c08d8513031e157c26ac6eb2131046e04386670a7e063c2af8695134613943a384d50a7e021c4d1811b0ccd22ae27e8b6d09ed046e0c7855f0d2a138c272811b080223ec92e453f9346063c29f855f115514fe3338087134614fc0c7855f0e8e3492500c6a5163527d63028609155127a62af840b216e13ac25f89e90daa120c23c81a913e914fe33384d50a7d27d683a859e93d3157c2d3859d035241d423d48ab935234a2333c4d50cce268c043818f0abe12ec27183ed11562adc9678e16935307dc6bc46679346063c37186670d12426a333c18f0dc6199a4d1c0870a26063a46ac0b9016e0ea2455cb151481199e0c78d79242a07dc881460f83fa169a26ac0871c36063a1b6c20301310b1e60886b281330d94680408786da021c04c8331058e0c8c46a9242858f0b1c04c83310d02021c0c784d50dce36443078667205e08fc90f918920660fc44fa46678cce0fc4455918913d122ae4f6920a8c1f1b2c0c7855f0d021b9c36f8d911155135604c8331010e14fc5b2903324662802163c0990662021c26a89a28133183c04380991352063c373855f0d961a7c36f8d91145102663078087145a0264523921f058e28640c78a350132487c2af84b325724622523ca2d031e291c8c483ed11d9291e043860f145a02649058a35831e1b9c34f8d911b762ee2516ca2d010d13565b28a868133026426a8d78945b40cc5764a29a55e0e2a307c0870c1e28a45238b65156928a6919808693532ac45b28a428c1f021c30789a893ff28541a5460f8d6e1a8430749f9898a44fc1f549a9a4662faa4d1d03313ed205e40b818e876b14cc6944087810e0ed40c788170662157c4d189a915ee12cc26b80ed01f206c40fe8958935326844f848ab86620ce434a818f0abe345c2a785770aea269c22980b9004243dc5a992c4876b063c371868907691fb659b8a868a63146c6944087810e1fb4455818f102e14c2455c7ed17d9205e2b98d1e810f1fb41b680868897291411f8ab286db063c17bc6eb0406157c2f44087831e157c9588bed05ee2e3460284b323120fb426b80ed0eb20db41a8808724a90bde9588bed05ee063c31086e71b221b2c8d088170abe12cc225481794522a3c11f818f0a361d646c142f794924ac45f68817115612cc17b48ed8a3610b2455d2b113522a3a415c3ed0859205e60684b309ae03b43ac83508fdb14740c74531981a0b1c5df44d5831e157c0628577189a3b52225c62109aa0fb453040998c42063c3738099004a2ea204cc55f146a0e2c1c780990aea15dc6ec42f794922e540c7855f18960bdc26b80ed06d90ed6298909a86db0e2c1da81b0846b158c2724233897615a20c7c233031e305c11a86890d2a0db42b1844b0a063494271916b0236100492e43678b62186211ac367031e0db42b18235046612ec850844b0a1623fc2b488e88897063c119833704690d9e225836706d9183e34f875918020d4425890c0889708d4119818f06da158c25d90a108962a9c19b85690a1623fa225c36d023a158c8508c4686db08d4119818f066e14145ec43418a16249219bd033161908ce1a0823306620cdc5168a96866f0d041198339066e1a541b685630896140c27284e302360fb43078d1b102e27e2307c36d04661a542b1844b0a06139408d84e306820cc419b84011055112e225836d0ac608cc19188ec889708cc198834121ca08d21b6c44b06da0d0430783411461183e4718c0688970d04119833115390db611a923b068308cc19c83370d2a0db41a0860f0ac6112c28184e509c6044c08d88ab0a1610043f6925c915722ac4fc48d5867a08fc46a460f868208cc1988235089614140edc1db1501112e1a092ab04690d0611983230d2a08d4225860f0682424a307c44b046a183c2828b731449183e225823504660c8c5ce9264889708cc19c83370d121a5430789ff089608d4119833117ee07ec620853e97ef08d41198331251929e653c8bf6a1274284870444b846a08cc34a844b0ac642848498c8f21c3499428588dea1270cc419c83370d121a548ca89ff8ac6140c8b584e509c6046c4fcc401005d112e119844b046a183c4fc8a2b2492) (q (ReplayFast.packedGroup 6 0x142449b530d97ae2fa45efc60317bd4c2e34d869925ee03e44aa860312854c262848948a4db4c0433e86790cfe17dc2fe84fd09ee0bbc0eb849f24d94c1e0fd8670a60b08dc8bc4bd18d361a7498286070c122f42982c69b0d3a4c0e5ea860517b9260e36986d913054c0633c867f00ce13f297fc50321394bf634c869d0d3e4bf43018be901fa2aca97ec6990d3a1a7c5ef80fd155527564ea860313bd34ce36d86d30db234ca97dd06b0cbd34ce7a88d331a514be633c86d30db219fc05d906fa0de13da97bc6990d3e252c07c8aaa90ef010c43b52f59f563d141ac8fe8a5e70d944ed4c578d3a315a978c23f22014bbe153838ea5db0954975c6270ba94ba6068820ea0d7127c83552e7851a0a3c03d8374a5cb194417f477da0061df2971c609138d3b560238ed4a5c32d941f08090a5bf41442ad85132593015c27150e18c4e43827a4c49f25613b2e9648f491d954b7631285daa5b703942a552d38ac613a2967c6db03614b260ce8eca9fbf3f7c2f28f9c84db179413652c78d5a16f41de802e9027125c40952c38ac213aa95cc60922113b2e76b81971d953d260cd8f48a5630bc43214f6d9eda054c0a38f42a55f00a409052ab8a6e126c6f75217846217c2801d21705f13cae0df8f2a9f5f0f74247842887b7087415b83da9f2b1c2c38e4f8b9f1617947ca85c520053e2e7c585c51f5d4a7606881cf0429495e92b81cf03612ec60248bb0a53701240934c2b981e2f442828c2aa2a7178c8a987670e4a182a94cd29916f6245c0f2899ea5334a644e281e312754a660f481e711954a561f08a6ea407017c03083629f8f3f1c901528d8daa0b5a504c3632492017c5045169a2d201c2942c2ef0c7d4a062819032a4e7121c254526d819201e421a526580b2099281fc6ab207d336e2ad86e719b5495603d90e4a3e718248f9524986be0d8c0e48132a4871b242ac8d7088a3126c22848d78d2a1a2427d47b18f62235c28288d2a477288c517850711b91ec62858509143515ae2b58191221e1ec2919c0d100f6083a90fc4c709f9432e24590caa4371ba41e851718d9245c290ad07509ed459e02c8bb88bff188c2ff477f87161a045f78629063d1dae5a4877f0ed53c7e22e92129c3f125458f4dcf89122c7a669c48f07ba1082252c58703821292452c0351b9d04d60e5813490ef0f5c26983f6905b3e9c1ac8fe48f8701a42fd4217846e0a420bec6ab105a21dc10b888f0f8622dc28585050a06030405e802300361ab470f858102fa048469f87e282fb019c0328023003605f40948c79114a104488d889c90ef223c3e188b70a1621dc85087f68f871f0c8b388b690a708dc1474757892e086c3ab4849a2361fa241dc849094620ea422c8b10946219a417c41122e920b63558853105a20cc355884b064a145494a8d3e905b214c3568687018202f4416882f108e145470f85810aaa15a2417c8530d5a20b406080bd0a2a387c2c08c79082220bc2aa86870ad120be88d8844905b223c06080bd105e334c28c8e1f0b0231e4208911b1059334e41290450fb1214e35586a1111e214c4198d451051214e669888f10a63c7c350806700ca487c90a81812435487e350806700ca008c00d921b03f604a490a817ea43735143f152158d4235141b787e29e3f223c42986a12085214e66986ab0d12223c05a806700ca21cc90a921b0fe203e42838b9d10a63c7c702838aa4371aac425832500ce01940be81fb20f2201a90ac06700ca008c00d8129024e07ec1b7818099a71aac6698833109621cc291898d0fe1214e8b1885299a71a84669520b8a2a45aa8dbc14302823a2a6e5cdcb00e146b61928362a32b0cac1c9835ea313029c16e51558c3e451620890f0a207076445985ff075543e624491549c8b05047224b738ace2dca232c56108c93676313923c958307645604d318aa634c26bac55924e521ae313886a98f315546ba41e18eea07823bcc6eb1b3911f602f91ac88f711f436e847a8eaf17bc3bc9208800b051c8aa907b0eae00540028c78a1ef01fc87c4d1b9a36063a872c52308690c4e188825105290c0e18983030191438612a91a4a183174c55090d6a1330cd41a65093854a0e32845c4b309af03dc26b506b85ca38da4b7c96f0cbd3a6e78f8e9b02863d0a7e8c0c3018a190a79ac4910a76462a184c3091dff18ec3314ef3a4ba00bc08284c701d53b5606580a8881316dc20485d29d13080c6804e7d8ab2153a73ac5f50d2d38fe1018c7c9453187c34d85d50d1628a26ecd1bf0bf236ee31d82b29af702e49364d5180ae049a59ecb3d17292abe26283ea81d704dc075426384c62aba698c57319dd347e25d8d509a371b2c5144c8d856e0ec262ec6ad1c7d31368a68662988f07641c54c4182220852603c39314b9301677482bd1f21284601f8a1097ef0cc41a64bb987c200ba5cecb9d1e1639d40a38efe973b2e7473e814d1e692e760a081431d112dce2488c5c94cb29944f8429f8c260a7a5b2d14501212d4e178864695ef2bdc5244b3d96b20e4c58e4b1b8ab22c6a59bc4c701d52c6e2658d17162b29bc2a74aaf849e2a04084834c82f7319c0bd4a6594ca0a6c5574af798920a6c5ac4aa98baa1a4c2db85b906a22a5e084802e95030ccc19a802e94c301848db4a4785de09d23f6c7ed24ad289e0a98a26946b438c1a88333005d) (ReplayFast.packedGroup 6 0x9d46448ea686ef3d941bb82b299131f247318c87191239d476284970bba01fc0b186309ceb17cc73a51238382448a8efc5dd08463ae26e9c48d229d1d8617287608efb054c037447d88fa10821cbc43b0b4d08be75c8ebd091208bc756806103723a9c03f8397045e4d1c756426d86b217941368017157d0d7611882b2845f06e41178ea9026a074c7318ea71d8201fc759827906ba3aaa117c22f24e510ee36e8668845f08bc0dc81471d4a3acc0eb82791d4e3b04755807f06bb00dc75c849503d508be8ef80c31d660a0413c8e631d564844387912726763ad43be8ea5039e3aa41ae843b1d5e0ad4117477d9d660a043be8ec1262644746e98772a6774c4c88e81b903aa3a946e98132a6271c1c90892728efb07640e9877d1d5149ce3e48e62a3bf3c7c758477d9e3e030c7588e631d6a0ebc99b8eab0efa0ad415b8eaf045f08bc1564f1f84fa3aca75fc64d05fd04d609a87c985023aca09aceb923be3afc3e48ec108563adc78f8ead1d8603442f283d7092a10a43c9914b21be1e848ae8eaf05d604d47528219093a3af475d93491d6209be3289272826b3ab476185e523be3afc2158eb707ae1f24760849508521e4c86f915d1d5e1e4483d8f1f026a0d6475a81d1269d04d6137801302693c7e78f842b1d7e477e7618ebd23be3ae278fcec31d5a3b14989933b1e3d4c4e761864d26953c7e755931322a50f661ec8f1ea69f0bac06880651d7a4d3c06453598c9e474a9abc13f028e4d5609e8ea4a6a7177421351238916448a3b0c0650ec136ce040914e8f930194068842b03a63adc75c8ebd07ae12247618db3093e032417582ef1d5e1f24756535189de3afa9a7c49f093a3b0475d80830912018c669914b229e4d360e38ea6a68f17947614ad795ae10a26d9d1df1d7e10ac75b83d71d8a4ce43258eb1050a36ca8efc0d100ca1224031934d00220f7475d934f268e12749a885e51d5a0bbc06481b903a63b042c291df26954d462448426a69b4d349a7cec526724d2a9a6c48908424d1e068806509121e4c8a590df0f424d349a48eb1268e0e9a9a6d14b0f42122424f8ec10b0a0e9c9a5ceb126930a2475953478b0a3b040e980c905d60bbc7578ead043e4d162f2826aa6874ce47615341892e109a6d9c5e1262636cc56bcad70c1546d604091b4a67f10a499ec01724114cee1438eb28e071c0c3d2416382c63aca99cc64f0bc2122421387930e0618da99bc2791d65058e99b8ea902c63a9c0e28eb507762354702533783763a9a3b2c7650a01230645f88c10a0a232299ac05502452f1e284850b178d4bfe311831125fd4cce5a38b8922362cf25c4cb89169a0e4c5894b47961a2e0c1c98b46a5f3284c5028393141d268648489a1122d48ee31f82949d073dcc741814b1e5d3bee5b58b7b0a0a2e525b4ca4914621414512481592b225344a28815121129ae0a5815102a63bea4f3cccb25f238024adcb69133a03f453547b18f6248ea469cba3125922ee45d88d312be03e44ad48d381ea03dc4f348bb91a622ec07e88cca663159423c532f87ae36ca996c4890b1612b2995ce5f1c7217bc6d4532980b2107a8a3c0530d361a741f09146a4e711749394d999b32178c2f28e3c9b3336b42f08d98a387470c2544dbd9b7a11f48fbc01508412e8e8fb8ba312f12cce5768b3307262daa1a7ca15069d409e2d89026a64f12ec3e2532586360a521dac55f03fa0ed2339c67301da172c1f68d48a64715940d953218726396a98fc1e303414c7612c9238a637149c69450f1882243c436e881c8f5f03d43d74d438ab6149c6a152258a4e489298cc41110394c5e310865e9d1f3da40a38f3c9cd7050c78b4e699cd239967478e65056e39aa747c2b905763a3a98ac2810bf922b634488aca6273aac2e28eb69d2712ec28984fc9d1b06640f64e699cd23a3415e8e928aa3130c2a8456d8d5615b2988c251134d35c63118d708a33041c09b851902fd4c262058482a6030b6c06780a6a5ff094416b4329865203c419f4d2b8a4634aa936c6d30db219a26b2c60512912a7e4fa8a9f0c0e2a8a4c1c69d0d3e20fc3ed80f910490c0e1818d6492974c244c192ff09a64c0407c894b0a061a6c4a2926d22362532987c77719a5252e34c85030d36250c93690e912954c06281869b0d321a7c9808aa524da43a455553018d3e140c34d8509260223a2986c3111e9d4c2628189830d321a749368be11c4e2fb2980c69f0d3223c4936911b11d54be64c18e06a5ef1224827d04f19a5451e237841e9917334c22f8c8aa0df09d41454bd198221ad254dc45f0f3526d636986d9260219e433f906e9307140c980869b0d321a7c97f926d0682260c4da914725ed26d634d86990d3a4c324c1c9830da61b644b949838a064c049368341136a2a6c281898317a2031493686d30db225ba699c6790cfe074c0e784fa97a34c0497c80c8936b140c98086db0da634cc4da8bd119ae15e46314bd18db61b4c2d343418a061a6c1a0850917a234cc984893d2617181c4a04bd18a12141449a860512650d06281869b0d3a2f4469989270c0a0d045e349279792142c49352fd828a0d8a8a3d30b154a180c55949358a0a142449a4a9b8d361a6434e930d0d321a7c9859147153526d634d86990d3a1a7c894930925fa23244bbc9b501f225da984cbd10c12181498449378a0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf321bdcf411e3a050c74c43779d360ddc77e81511cf10dde0a581451ce50c5618a83cc86b701f415c90c885fb3db4741425f866a042412f42f38822139c348917485e31a143438d1085431ca4081426984ba047c1a8422f8c52063a0f7c6291351072e24581cd0e4d06361788dc8826b01942158a2c81d311bc85440098916117c29d81910e921d140f78719088a0024046403180623ecc15d8f8e80630af415c8f8c8027014c5dc400d88de4562001d35b000608bc75282f3026a398c00681471d663714754400f86620d42006c00d045e004c752400d801e3ab400681351cc6017487d8031007200dc0748eb6801f072c383800f0ece1e5409a8e631d72281c038400f801e072c38382a104d20bf40c68eb8854304d48988e62839704d4731822f1d4a017400687270027070c753400f800608bc75281351cc6017400783ad00261c1c38681cb0de23aa40de917f0e4e088e03f81a483970eec759400f800608bc75281351cc6003400781cb1d823ae440988b31d89004e09a92111cc5003e1178ea5026a2984731400d80fe3a9a001c1351cc601741178ea51d6a0724001914f230e44ac0068ead06b2064c0099138801b08bc7528eb5039204d4731805d00061c9c383800d1d6e003c018803701d33aac11382f3017202d409a8e6301d209d42ee8bb91d760a8475c400f845e3a9475a81c9026a398c02e80030e4e1c1c1ad40039d6a08bc75282f3016a03a40408083001e3abc75d80031d5608a48b38eb7001a1c1c8888193266e3ab2006c1352442398a001c00d045e3a9475a80031d5a0d648eb876320f644e2001c2f304463aa470181351cc602047578011000612ac0388707220a477a111c1351cc600341178ea5028e088a1adc13500e2398a151c5890add08be1ad82a3045e3ae21adceb906b63ab4117c22f0e0e4414888934704d6005c212422f826a398c074822f027a04fc908435b85e604d40748eb306b6035a179c2f31d710bf6074822f027e04bc9aa42f39d7a0bcc75681351cc612241bb42f385fa0bbc76282f31d7a4d0c75c42fd9d7a01a4179822f1d86032475c933906f50bce7588ec305460bcc2f28eb885e704d473182f300d23ab475982831d56086c01b8c5485e70a8c1798ec5026a398c75c849705f90bce09a8e63045e0b9475e80c9090a127424f8eb91d763b04903808322961e543888c85006e3aac13b8ead026a398c074822f1c92484475a935707520efc7544135a6963af41798ec3026a3a942f78eb90df312242f283a70f42452c8c38af4826b3b0c09a8ea9037a3ae424491ec8c6312743b045ef826a3aa42c4858b26a23b021edc4890f8d0dee762849d1d76127c76083dd0106018c242934d0f310dde9a382fc81d303a4753418da68e47a2074c18d1d6a0dec011822f01d200ac00e83ab24ba2cda0c6c3771d5a03a4752935b03190dee2f78ec506ee3ab40748ea51d720bc475a835906f60f6a2f7ceb9092e0ddc75685ef01d23a940e1807f00be465c8a090df0f2a4cfa2a2c2e104e90dde1bb854501d23a940e1807f1d721be47628eb305023b0c73185e10c611be61bb8029148d151675c8029092e291c76243db81d23a9403f81c301b21be21bbceb906ee0dee2448ebc86ef17740748ea5038601fc75c8eb3050218c473142f38f923ab2173c3b325c90a8e78f8eac83270d6413440e99d7203a40c98ec505de3ab41758eaf043e0a8c9a3826a854703a40c98ec505de3ab40308ea705e23ad41758eaf06f60bcc063807f01b200ac3af9187221e4d948a7419381d20b9c75882df05c23abc75681930ebe0a8c2ee915c854703a41738eb105c23ab475382e31d6a0b7c757837b01ce0e2476185e31699064e75380e905ce3ac41718eb505be3abc1bd82e11d5a087c17980c701b200ac8b0910f0546064c309936285cf3ae41bb8ead07b6398c02e8ea701d20bb475a82e71d5e0bcc05c807f01b208bc24b91970dfa449c0ca8545075a0ebc7548b5b1d65151675f8ec287b73a9c07483771d5a0bb475a82e71d5e0dec75a81351d520ebc1ed827b1d550dde98982f300c23a9c03f933a85e703a405c8ea70046071c0dd81c51d823aa475a8b35026a0bb47628e631d5a204c75c40e981d23ae20b1c53708b103a60748ec519123ab4753807f0bde125c0b18ea9037632643b84163826a204c73140e982c63d9475a80e90056321c5a986430bba3ae41798ebb26be1164641854522050bce6448ead1d4e123c8f481bb1d5204d417e8e6282c73ae46448ead02c63abc24280611d4e01fc1bb8ec5093e12747608ebb038e0bca214d14b19a50dde10f84851d4e48242f78767236a1e540e384291d820f7424d8eba82c7058c2428c891d5a0184753807f1806465c8a7874521be452c1bb8ec51d7217bc99e8429890a10a21bbc0d90052127c24e8ec106ee3aea7b2cea701ce0364014839126924d743a2934f093e12747b28ec0a69f4d743a28ea70722322475680e700524d842ee8eb9269e071406c802b06f646d49b2c193091e4d8e29b84591d754d8632393489ecb3aec7b2837b269d4d7e22c84530aae152a9aecea7038a3224756806100fe300c9adcebd09123ae29a7d2731d5d4d267628ea7038a3224756806100fe4c4c99dd14f22963ae42f787718ee210a2989c4971d7149ce1c582b299133ae407480e70052) (ReplayFast.packedGroup 6 0x2aea098c34d066a0d4c78e8bf701b63d5406e807f0676071486687b31dd600ec0cd876f1f6e35b47168fa501860bac030813d1ff604fc080872b0e4e125c7f740db81b60d4c12887b281b70d4c1288f1d02623d045fb80db1f9e38bc13b8fb71f4a184471486151fc51846142837a81b73c74775803b02623d041158bf706760bd439482291ada38b42f88fa50172030c7f183591eaa066c06d813f145e083c37583cc81b7036c4d286108e533bac78e833b1f6e1ca40cd8f54945f04fc8c6837a8e530ae478e803b1e82036c04587170e52461c080837b04f63e945178ff88f6708ac02887b3014904c678e8f411ee208ac5fb833b06a60d3434a868902623bac02887b304a20292098c1bd0282036c01d819d0202439c09887290e2e022c15a9161076104c60df80db0202439c39583af223a3f3c09882771f491ece0668f711e3a032c74c814d006a033c7e78bf706761ecc7a08f5501ba065c0dd810121ce06141d683af0e1a3f8c8b98dc91f491ece06680cb1ee23c743d98e988e5b41f43df422b869a0cd41a98bf71e3a0944115872d00ca111c13d8f411f4a3fe406d8a1507aa291c7db821f1fee3fb40218fc70bca3fba7fbc6890d2a10ac27e422b9fee1c1c1a982511e3a3dc48a18e9904563b542b281b0a28700d40a6806e9fef44441a98251069a0cd45fb872d00ca09ec7d28ff9142a291c7db8a2f843e4d147f7472d832a3c7419d8e99006a28bc7a0837b01b61cb2517c34d066a3c74517813f228528be78e833b006a06547aa80dd0e5b1cb4080422b80ca3bac03e834d066a0d4c11586930d121a540ca8bf71e3a0cec7aa81af036a111c2af85591e82017c0e18ff71ff2459c7f68fef145e14047fd81d323353fde0258065050a3f3c8b0802f028a3fdc21583eaa2c3036c01d8dfd1bfe04043958729223a1c5c04582b91f6e35b490b8fa502623f8a8a1c14d027a073c7b8460f8dba1b543075087a10e46646694cbf8dce1574334847f019e29a2656c627228621ac86b4a6988fe32fc23c47458e8a32b252fc5271dbe13ac68684c1024126de283908a831329a44b6818914bd1d568708a548e7b271428289b68c6718cc3aa824286bf0e4c19586a506be0d841d983b10d6a0514722873d224e0bec3038230a2bb0c446b04e6f829239ba8a1d1430ba545265d188d3136e03d45434dc58036008c0328dc4a2871e0413085da92ef25dc3a7512b931e03f45764dc5825205fa603c24504a600ba542c3d71b8925de89587be9257450c4cf412b897604aa478c8f112ee03dc07a8a8491e324ac46480fd11e12d066038a66967f2d043038b3e965b2cbc3038b2ca2870e4c4c75139864e420a561d16320b62b0a898cc210a0e2fa288ac57316dd440e78b8f6902823cf2876c28b070312ac16a417d82fa45aa1bfc6890d021a3c34a835c84630e041bf87bf21da457208ac6930d121a3c34a8231237e43cc2fc4107820e04540174e8d83763a3257ac6ad15e9129601c84a4a183125421350a78d3a4c9a3b7c1c50edd421e247918a9ddb14b4776504b8c524a2a81bc62922e11d8635687609fe70da49884bb182b62ec27e9c16125390ef635683bc9a9b14546a64c038352300a7dec4bb25bd3ece341868b0bfa18f268fc69d1a3d39f62618e7c8deb017c37a47798a521de226ac33109a901ce0a980728f7b00743de45e98aba17a2182c6270609025604a924e9f2b1ba44b94f8fa4760a4a7c6c0cd238d3e0e02a90a687830f0436f41cd839a412a4d8c61f0c7226c25b7c6e716dd3db621c933098af188c62b4f65831e2fbe3148bee9e3f1ba418d8d609ddb045420984e68ed31b843b44ee78b6a455c2fb82ef1d053b9620084e29d8b03b40d845eb8d5a12ec27b45358a6a0dcc2f54ec38c524452493c69d124d0c56374831498173ab4255838893c3302c0c489e09d833ef477682b91fa53af66218c4b0c5e3122747ce8f1d293aee2bf8d169d734bec3344eb78ac2138a75ac0d504293ace27e80e111553ac68a58b1e9d5f3d7c79c81471d213ab617682749d57078c8574d2b822234aa32cc4a30cb13aa624484a89d4f00fc1fb8f9501193a960318a2e9d370c2c90d4e83893e190a32ec65d036539e624f8b52800b12240024e73837a07b232ec5590abe3fca036c14700d9196e32e865b0dbd398e20692dc9c93007c01481228a7b02e429e48d98232042446c4e33869237ca701c0cd0155155e241855708b211ea6f3c6eb222937260ea82ed0741371603f821d25962d22252c4a523061df23a6c14f14161d344c94d7f80e212248b74c898366013c0d84c8798fe334a641c29b254521ee072887a869f0da42ad811709ca1a5425f84c1069d31561aa8b530711300e0668b65809e029a5adc6d70dba421a5a6d29904223dca59bc69f15022d9434b4af58a4613f2530c49d2291291e01682b0945f4cbc24b8704945b00fc0cc8de7032126a63708f82934f0da44d349758f02175a49ac6210dce40da493c6e71afd204e3118253254d1f268608aa10f02435c95b47c78dd2188c93a479995020d423b8c5d70d260d423b3c5b522851d8e3528af88ec316ec2fb475f8c520b723a4c51b09f11d16015802102411c6638c80f701f225d238cc9b301ea2a0a2f7ca45145e128c50b456f926a249a222c49b1c6500c60188ee71db60adc77244258daa)) (q (ReplayFast.packedGroup 6 0xdde2058411104a04bc186806900ca006c0128893104a04bc186801b016a02a405e8563063601a40338065023a0d4c1a681b71c7e22b41df888f02fa0dec41d8845104a01a4033884925e905f63f587f111463edc3ed40bd8fd605f405e87f082fb04bc0be882506361fac03280bd0fde0ddc11b82590fd22b2c8f94377825e05f41b287eb0046006c1a98bbb02461a2490540bd825e05f41b287eb00ca008c00d80bd0246145421a417d8ff2006c01187eb024202d4412812f061a02940be87f1100e20cc07a80030112219c5938873131a212a05ec0bd016a019c03283771002146c107417d8c6a1fac1e3837f02f90f1e31a87eb104a04bc18687d90fa61fe400d8023024202d405287e30ff6410481c8003109e223c04483c7078a17a43f046358fd618d440688290a1223ea406c01b0046048440646358036008c3f581210c6a2036828817c8c6b2094097801b00461fac090806700ca1fec8208377112e0f1431a47f98036008c3f58121104a04bc1868821101a1f543fc80f51162225c28d8515111e40e440848b18a06142469f881091471fac412812f06361fbc1b2806900ca182414882590fd122861eb875682fb14540be4897825e019c0328377078a2e72449c2650521212612c812f0636225c4248893112f181430488a0909304bc18d8259112d20964518824907f1ba46b04825916220fc4248824907f22c452b812f00ca4acc1b784350fb6140c28a876d107d295e42488b1914620cc09792b310960c941b787f100ca10d428a908310e5228e097806900ca0d9414948618dd6457a423cbad06a11fde83d90f88fa3051c0a08c4e8c6b29ac73788b084db1224210412f84da1fdc097916d0a0640cc423426d825e295c8b6412fa2da14543f5916d0fee18d43e887f110c202f405a806900ca04bc1368f55042a333c0a18e871d0217948db47d18a4245b231ac521114504be8b68521025e45b43f588610fe209b60f4826c825f45b4097826d8a36223a097d16d0a06164c05e87eb016a160c10a916d00d2019c032805b0a421fc43e8826d1ec23cb47408489109604bc31a426da2da14843f580bd016a160c10a886100ce09b4799884b06b20eca136d16d0a421f4405e87eb016a160c10a826d00ca008c24485e51e1e38cc6e28f5d1d1600dc0f54dc5a2da148442587eb0fe202f405a821500ce04bc79b4ccf80d2019c7968f330bca3cda5d6c69509d12e861288cce8fef21848b685030fd6479c8e785670fee146c5d6888e9163019c0328a6b1cee0514738489b8726323481448959162226c69688a29127181c449484980ca2b2c819475f81461d7a3f5c52322d90dfe2ad8527233e4c6442487ea84db09b43fb8dc51e022e8405e80b50a4622541bf821301da0444414905b107d3c0605e80b500ce0194296837f0302044c1094ba1a07e22dc13687f71742223c6e2c53322d92e865d08dc50a0a019c966922a9b8b141413688549743141413681dd10aa225603380650a4606023f2c7f10fca215681987da909f019c19d84cd00ca40e444787f71b8a0602136c06700ca008c00d813f04da213c266812706ee146c8bd484fa07e22dc136806700ca22544278fdc905b20b47a1484f817a213c05a813f00ce08540ee88611d261a246bc8854912b04fc03380650046006c09383770a062252136cfed1e023fbc136883f00ce019494082fc84db3c04032806704da218417e851b1742223a136c0651e02218403382fd0a36223c0f485031fde3cbc79f849500d23abc05f80bd07523a3c13686b89fdf3c04033806500d23abc81f8861017e02f47f7888f03d23cbc42583a906b23a3a7f7c06700ca3c0428d82fc9e0302f405a813f1eaa085242acf0110a93fb609f80bd016a019c0328fed042a0834293811d06ed3fb603380651fbb145417e4fd9823a4b4c7ebc695069937160fe8dc49f9f01a403282909f97156c2ce4fb780d2019c97a4f718c3e411a7aac0651e97146c21a4f418ab64c6a2d2c1ff0b493cee2828a9c9e570dbc85a437f80ca019c0bf42e985d20dfa794c26706c535f611b8e628a571044295909b0daa1b5c6be4ef98ac613aa77bc6850d0e14ac6884eeb8d361b2c9258f069d3346fc16a465f8db21b4c32f4dbd8c9619447ee437d98ea464c2ae837c8e0746fc16b4399891a0e6223ec089000500466de801108f918de6e48703091a193c31b41e1891a0782735c6231ea138be81884e89c53041c27344cb899638a257acaf5098a4912714c4c9005d2e4658c8b9107262d526ffc1bd14153726246864f095933be15c8ef89577169c0e9859c81af081c06b4a3b859a4b9a39bc14b0e6d28be51781c3037a07247a54a2f945e06ec0e28f30945f3cac79449a59cd63a52495c49d08a51e3e03f878e8f6724ac4cb474380be018479d47298afe33ba361c04d083d1b0624693588c2b3f2c77b82b91fb11846810864d1fad125e6218c4b0c0630e2115cbed0a0e3092098c3a324ba35e2080ca3b148a180c51b40db9e3a08ac5fb80db1eaa019c19d8353069a0cd40988fcf22ca38bc13b8eeb1f6e3e9401d819b043e018408083d51429040606e807f0d821b0c3a18185169204047f1813f231d04c61a98251069a0cd406d81311fc6075409e813f0d121a541a98f1d17ee3d5406e833b1bfa37fc3d992171dd63edc01d819b0572) (q (ReplayFast.packedGroup 6 0x3f433a925e9a17342c8dc4d1fa45e262a68ed02f14b9342e1f692c095171b9c7a7417b86d21a7c54581110d1e05ea678ca5311fe2b8c07c8abc825f1a7c128812f06d24bfc08a834a90ab21542cf4ceda4f20a3a471c8e3024533ae2b78607126d333e2088cce89c709642e942498bae09242714cd7846e175a667c5271dbe175c124c4bf0982092265fc9570a122faa649c0f920712ce64858b2f237a2ce249bc937179a142c4944aa9a57a274a124c25b049200ba472c0e51aa11dc68d286dd0daa3b9c2d145d78bae176c34888e48ba7175c3b885b70b72047a274caa90bad107600e841d1926102434d85d30d221a2c34284e89967042c9694cad8a2a13f2156c2ad05be48d2419c4110a5a20ca626d1c7019e3132651d02f150d325696b82d8906710242e986910b7220ca649c5db0baa10743c04c8f8b7e238a63ec55b0dce3d042938abb10aa201c7a086630a7a191a21bd0d31daa10da1c2c6e7150218841c28cbe98bf33d48474c2781da136a5d3cba7184d2496499850512490dfe311837f0cd1314e5b282dc93072a3436e851b0b3a2aec2bc8982989f14b484e4c0789863aea5dcc6e9084a19825cecf41173a336a203cd55024a156458d8406917744a411f88ba94d318e45344bad939e28e40448bae973b082c1df83610cc52cde28a84e6966b1a7434b86d109c92bd62098af5086d13ae2098437009213aa57ac04909cd2aa613d8430952f2a5c3314aa3a27610c254bd11924da39d24c1c6e70192324c331411f823e260a540c6e7262d29ae96484e4872f1b9c1d983b103ba0bd41cb480d8dce18845b7880d112d13a641084e894d318ec0644a57862239aa51ac55f06ee34a250ac6390bf527fe07b910693931004017483b907603224ccc49f05ca03224c1c10d005d044e03d81130a5a4c1a4bac237205d24d64e58bd5257a2a8a47dc8b1257d1f163fd87c491cb1b7427148d9898a1fc245bc20b2165221e1b7888691630cc41b28d8882f70cd40bd48a9a5e60264451c1d12172083a44ec5130255225e373855d0b4d22562b18ca282f7157c0fe8c7d235e24d476a817b24f9224e0519322911f1bac8dd48878dd6428a060c55d0181211e2af81fd03611d167a38ea1028e3dea294c74514dd0d3e294834e84bb0fb40769240849713a442384c1097e0974125802e861f0c0418780c890f72d9416a48738c9e4002433c0b920ad215605d80c50419213e2b181b4909714ec8434849816e4562422ce4906a120ee10585a68157033c055400d801a38ba41bc00d110d20ce0068e289053003457a4825801a3baa410c00d1f05206e0068c06820f00340834811801a32b2098c00d026120360068eb8900f00344e4434f801a0d3a400c00d12e91e660068798888b003422247fb801a21ea3fcc00d225d1fc600688e48fdf003446c47eb801a2cda3f4c00d1d35004e00680128fcb00348b3418d801a0632181c00d06051e0600687808fc7003478347e1801a4b1a154c00d05510d0600683408fb7003483547c9801a1f223ecc00d1de507e600681f88fab003468f47d3801a2aa23e8c00d1771098e00682628a7f003429f47c3801a2a0231ac00d146917a60068a1489af003492e44cb801a49a2202c00d21590f1e00690d6878b003487f43c1801a38da1dcc00d1c750dfe0068cea86f7003464a4377801a335a1b8c00d13310d860068b3486170034185424f801a093a064c00d019100be006802e846300348184087a35e021a0bec0f5251d04be19883691b1103063148f80817f142435c40bd94d202940109074816b142426b406d8c52028c16d406999e21ad2033c32b07261a948ca903306c21424118406586561a9433b405b801a27fa013c00d1152345c15384ca804b101475b4023980606a4090812501ca42da00dc00d02322a5a006c12f001a0dc40069059025d0036412802506ee1fac006916d0a06006c0978023024e0c6c06080bf0c861f0c02d402580360ddc09787eb0046003409383651f9d003609780bd104a0c3405a801b004a003405481ae801b009c012800d252604bc05e88251d9e1594902847723b1009e013802525260fb40978825061a0c6c3f588010fe21fbc3ea87d900ca40ec3f4406586ee1fac01288010fc64a4c05e8825025e0c3405a801b081a02a471f87e4804f0094006929306ee04bc05e88251d9e009c00d83651a3a200420f8565240a05f423b83c0804b04bc4128069078a00941a9834d115a45b4281805b916e21241634025825e02f4101888f00ce20941e2929306360194012840d086a140c1bf837b107640cc4224025825e20941e2830d00d2019400d802511250036412812f061a01a4032801b004a1a7c34d8265001a0f14148400d80361a7c412812f061a009434d826500d2019400683b90521003605a8825025e0c3494986db017a06dc006869b0d3e0fb418d87eb00ca016c03683c70fa21fc43f787d50fd240ec3ec43c79972353c1ac898280db006c34f8825025e0c34012869b04ca02f40ca83ad00d201946a08c5f1ad600dc036405b80ce019402d8d0b19da32cc6838c5319fe020c2478035029a06fc87d437f8fd621543f84377817a158c40e812f06ee0d9428a80bd104a0c3400d80b5081602a42b183c5036e1374208919f106e0dfc44e911b191e206a1bfc825025e0c3418d917d1129) (ReplayFast.packedGroup 6 0x210612b8673083e0a1c219483d86d234aa415c9a70fd20d4408c88258ff63aca3f4c695066a22aa3e7cb030a0a2bb20d0c189031e14640d047bb9606351457644998932476c91c83ed046e09649608ca28933084c24c476586960d4c08c87c28cdf1ab42de866f0bf609e43b08b8100360d4224cc6b7206619b424c8b0c8ce7006c3e1834c8cdf1d845c0801b069918de819866f1a390c7e21d831e8a3306240c78213125e0e5c1b282ad0c6e3c7c28c466f9176297231bc31b0dd2140c31b8a690cc518de0fa83d10c1707640ea84f88a3333d435b86a519e2126656e908f15d90e5e18d86e913b60f4c0e8830907550ab605c80b7017607fc1d587e884270624109839723ea40cc15643978a0610b421a86ad009a0ffc2de87c3003641dc1a642ad831e18845868aed16062b1c58b8a050a0a4b0414d83ed1eda329210cc3ff0861084e4df91f50312063c0d0c1a106120abc1d186af2066140c5b48efb08761ab492a84d10b7a0dd41328fb5191a3e420d0ca5d158e22ec8bc418983124c7410c83090342084c0c4899f12d2263c4ee86a50d6e140c8e88397132e0e4426a8e7f06d2182c1564219842606244c789c50d4a1adc39e850b0432232a109c2130342062424c8519058a1ac4281839724aa268469c8b330d5a3d2c7a090711d2514660c481a104260c2428c86e720662b1c5868b17140a0a6c5f9862d1305126610981a10312126428cc4d50a32182e1988cdb0aaf311c6bc44998342084c18485830bba0abc24c8503101a10dc5928b8314262e3c53985ad05360b0477086370c3112661098309055e06845928a13171e0a6c24c8527164610dc5398ee28933126428cc51b1e9610b4268880d0502061c3f044998a363ee2202c8cf11ed084e0c48213058b0cc435685bd1751084e0d0818904261014162821925320ecc1c989a1208a2d0a162c405042606840c485dd0c920b1410c84991342142c58144998766427c0f188fc880b084c0d085dd0c92101481985dd0876427c5e78067168510ee1c98b330a0a2d0a202c2c5063e427c581431f9666141458142c58d6e19bc8448851161a21345028ac716060a6c72d81e70b1e2fcc0e6c4990399084e0d08189030608645678213058908661b48218842726848228b7a83071abc56786a51df61ada0bfc07b022e14b40c1817f039e084a162cb25159e284c7308b8e834306840c442ad855a32c414cc3331089082e3568e128343026497981d106124afc1d54189831248e40d08a5d0c3e082c7a882851e95082e35291550d6e2a1c69c850511cd06860c4861f0f9248e411b91db080610540d08d5f0b6a45e44bd86ad098e20920d0c189247208dc8aa8d5f046e491c5764189858a25e42ab8299058a082c52e86a50d6e140c20286e71e82336c2ad8abb20a20c2427581dd01da0ea452f81a108021374537831f0a9e06245a08396880b27cc5588a9d0d4a1adc281869d208a29b447991d10d5a12ec27e8a671dda343c09b84010809086603d86ad097614647768d0f0b7a2722105c2c512f20b1414c855714ba0864352820b13d61adc28592551199086652e86a504161adc2818437153a0c6c34e904514ee022410c88f2858b10ec16289cf14c625a22d9c50b24aa230a21dc2c50532155c19285dd0c9210ec30587bb0f7240cc19f911d0a0603b407a80f101f60cf46ad85b3047228e22d9c325067a1a949018c33113e2ebc5fd86bf087e49242d991530c2d10ee5318a1907eb298c19286a520660cfc28180ed01ea03c407d833d1ab608ec2e186770962330c5218a2b07df10fc25b8a091f8e3292194c31b0dd20c94352833d0b8619dc258843b0ad10b165868a05053208fc8178343067a140c339421986de431c35684bb19423bb43e7420b9e82336c35684bb0af20c2410582190ec90a664158a8710560a644c089ad14c6257a14cc82b17b220ac2ab85dd0532298c5124299865227dc5688ae7108220f411f80891ad20b148178e1706860a5c14c82f50a060fd41f780f5086e372c7e388f900f6399c73682791cd120ae415887d12f123861b790c690fb20ac558855710fa23844aed0330a1223a2470c8e10aae20ac558922714ed238641588e10a122572474d25511d1257692a88f291cf495447348e1954e1714960487d949a294c4f283f125b227b421c8a4f24aa15244708a5101ee49ba415c82b0aae21f46af882b12d208fc4e7487d92fe26144c4896712b920ae07e887d0a0620ac76348bb940a08fc5864557964e155c543855715da357c2ab88bb15d9155e35789fb0aae1a9469c90330a06203492a88c09177495419288bb067d27ee2ab86a524c2495469c86b70a06141440688e68aaf27ec2ab896b130a2624519895c8aaf27ec2ab83ed1c6e2ac470b8a529c6f155c4fd89bf01fa1abc35692550b7a0dd409292651e21155e2ab9193086127ee71b89fb13ca25742e28f7e9c6f38dc4b5823f130938de71b85c5161938de7bf8a5c9c5f495447045578c42120c36b8f4f262e18e4218855700ea09fc01587e09c531ab48ab4dc592d61db445e4d6b864a430c25885689a9f10fc1f692d8989b188c188923d04aa313416e4c95992a0b5a6a0d033162134fe192932096af40cc5824aa997ba2aa460d49e193c22d5a694ca010d6d14a62ad84bd1da2153c2ba85289a1740bc11b8d0a8ceb)))) (q (q (ReplayFast.packedGroup 6 0x9e04c83110c461f1c04980950d5e009c29483e30a0610d413d83bd083e10b21f1c23712ea10ec558402781320c4433186390612188c33486d70d9a49b43e38093012a009c20e409b87c622aa013c09301320c4433186390612032431186690dae0254013809b03a6114c1f081b1086201ec203443b950e29dc9138aa6883b1154064841d048a4954356843b03aa076494187fb0a0110ee082838d0a9a0b340b6441d8d5e4b9c2fa85f30d5e4b9c138925506ea0a543f1802b098a0fac21588aa862f1a943518b0485534b9c0c1c4ab05ad026e2ac841d06223bfc0644095813a204a049c0990c46060c05c80b701760c5c1bf87c70cc61b5c1d48093012a026c16e82d9090608a4879812f87fe132a049c183017602e404c80b706fe0c5c33186470d9a49b43118079012610d428182a904a204bc14782f3053217cc19887c5001d0aa604c87c724aa1462049c0931025060e0c184d1018a031c04c86230f8e0ea41888a570cde4c3430d86630dae11e423f863907fe103c21d882b055110ee18892ff04a21e643e184ab051a0da472492728553026418886630c72031406387c707521abc33982a924aa10ea339c4ab1475060e04c87c70cde49540c144d1813219bc26841d78622188c0eb92fe8cdf43848258c4c89a302643e38a5724aa060c268850302fe10b418486ad07fe103c06485bd005e04ec90f44d181320c443e392550306198c98686d70da61b3452b82110c46134497f825106aa0bac14c82dd0bba032487980a103720cc40078123188e00ac072935f1cea11e4147842b25323e1c7b18f8516e63264860443b824a1abc1ba80990622295c1088623087614a638192e689a3495409280990f8e1abc1ba8a57042210ec92a812501321f1c35783750622295c108829525322d347818f5b085644a42e28f6a8307026452b818302fe32d20ebc4ab04a233b20c1c0990622188c29485030d5a060c64a81d70cfe1a3434884c51bb213443f141d78d5a49fc27e81d7106e198a2a6c845103514a604c83110c46153428c869f25fe094408a85288a9b026418886230a320cc4128852998a60d4228cc09914ae084435783110c460dd4092927b087708dc651929917463c0a20ec54f0a9a1a5462342f38e060a3a0fcc3110c460b7416c82451b75060e00f824523110416015801d099502660c1809905e6187c28c809905e6107434d861f1a36060c60886af0a52041439e87c9003a02a423086b716d21f3c0fc82371e3e0e8c1ba8efb087630141d8410581320bcc20e85290d36187c68d81830d5e1cf43e4892f003a04140548cb50f9e3bec21d83b303ba06ba294c2f3030633a2292c5030859107630f8563105e104420e869119661e0228cc6e70abe2a344b7849f18c5118612c87d2881323f42848ae0870b0f1c8ba42f383061cf4339809905e6158c337850316460e142048605186635ac5534409908228f21c2c11d0a310bce04c81830cde20ac1da840882ff15bc30287ba8133060c04c86e702fe358430f8a8d12de0bcc8a6849f018a0c6c106851b0b3d05fe04c818308c20e141a7817f18f90e1604c86e708c2336c7a081dd0a4e156c55d84eb03060e1439e867314be10042928c7d06362e743318837055214a425d905101da20cc42086050ad22a9a420cc2d14c62ab2419c969141e42bc51545258a4e4272230c18301320bcc65a840986f218141facbd90a1225121bccbe10a122532179c533213905fe5ce92f28133060c6088525164e026430f8411106605fc823821125321abc20884b9046e20bc34286910c3e10241ba8f6b0d6e140c21b82f318f2485476b80ed1ede11841a18a7682ff149404c817f0a0619ba0bfc41116b6092204cc1830a4a1cf404c8cb506f205fc42083b7983a142c4a64379830619cc04c8525164e30441fa8605175a30cc51c8b83182e273c55385b11ad6079c1928555076e068c6af8bfb056e0de442e43f5830619cc2928b27185a2ed44eb83f5155919ce5868605162502660c18673196a0264420c605182e142c4a24099830619cc2928cb510820264616417f86d205fa194cc0f0a1624f204cc099109e142c1948a94909f19cc19488ea908344842858afd0c0a2bea39ed14d211914960c1873d0cde20ac30f87c915421492415c82b0c0a20f65ec8505182d20ae5f0850518390b0e1618a7e8ff32bf42828ae48e7b1abc3fc866f0e7a1f3c5b48efb0876427c60f91d116851fe60c186e90cde0c6c339856f0c0a35843ddcbc7124919ce03d836f0311026604c836525e6074491981888cdf060c65a418986360a54149863f05de0bb45dc41838306062431bc56321420db228ccef922b2213a24cc11d1fb20d34249c41308021f0a1b6c6ad0a2a12ec18fceb31b0906de8ac81b684271d9412b82470ce5068660384c31aea3c320c1c1890306157c37381a10d36187c4d892391ac22a344b987f904ee42fc36f41a18312060c0d08503061228d431c8492834306240c186370426157c298851b0341084e184836d0d3e1b9c3108a811e9e46846c8863907461fe49708963217d060e0c48499030648e411b82590d62063c3dd81f993d2357c79d41a18d5a19bc2de86390c7620ac0fc8840830706241098499034220f40ee8519031e060c18f83b2907b140c35685bd105620f4420c841109b00ac422c4c51155) (q (ReplayFast.packedGroup 6 0x1ab404d86c281e3003450085250d6d03ae07880eb03ae104407d860704722a5452a904504d223aa11cc0eb21e2075e07880fb0c122a4c529904511d103c607580fb0c0e03c40eb8b27082208e421d8986847310446ce82690a3231e428187af206624020ebc0f101d603ec3048607001a1abc6078b0507c640cc82d8bab0a060ca407682691ab60fb45d3873a81e303c412980ea81e303ac59380fb0c1203c40eb85b31375075e07d860903ae2bec82d80f524aa24ca0ebc0f10a0603ac07d86090a16075c92a891b094617ac21a856718ea416c769859083af495447f40f181d603ec30492630f5e18248198c4f11fd03ae07d860701d6101c07d80eb0c12075c8fa80f083af03ec07581d7048a08e44b8424581d603ec2048a7b0a12239a11cd03314a2293440281e51c5d03c653e8b61152503ae07d86090c0e003435780eb01e208e435286b70a0633ac615840d1a1908e607880eb01f6181c3fc846481e303ac8fa81d681d703ec303800d03ae03c411c86a5064a091435b905b0a0633ac0768d0d07da09ac5e489af17321cec251843f08d62f0450e84c301d509ae2829079137909165ed89d1257a306211ccae5130e1fe43b680fd12020fec26d40f183ae03ec30390e1048a0c948198503086e10242308bcb10da26ac4378b97143602246af905b046e010411c80f101ea46e449183ed00f64b64235843d0ca21b141608dcb21be39b4732826b04fa399a230c6af0a12495483c88c08813438428184370d5e14142858e2924aa10d43d888c112320a0476642458f9e09121f7c4090a0a142c47c4245848a260492a8dc4848b09141f687af24aa48bc47c424589a2075e07d8609049620f481940fb81f6091420883ef001a2a6452c904503ad0fbe07d8245082210ec1f780fb048a10440068b010a9a140c2858d0d12090fbe07d824504a710448dc823709ca40ba122c00d04a60912075c86b25da0f1c34980ea84a7003431a800d0a5203ec00685b51c5213a41f690331a3e2ba20ebd02b1a1a23ba07dc00d01f6296454c904524aa23ba07dc1d704a62c9c07d423b9826181460d40fb8d5e00345d5861b09720c943529033097611843028c1b1876229c28585ad0ad2416c33b855501e203ec6af8bff04760fba230c00d09761abc5d584b9064a1a946148c13185e22642d890c30a1615a482d855501e203ec6af8bf9087e12dc30b861d0bc60874504425383ae2c9c12942698a5a3432129c1d704a6118400690330a060c943528a6320b6357c11b85c30cee12c42b486dd0da209a44e0850b24aa231a134c0ed0962139c2008af5001a1abc07a86ad04d210d427e8c7520c604dc76588db24ce0dd2230c00d160211fc285846088ff00344c587af08c349544824253801a2c244e5832520ca49544a041d7801a075c122ca831532141423f41d7801a075c1228253001a40cc574898b08c2171491742f3a4aa0bca122c00d03ae09148198635a4aa24da122cae915b2091462f461b93a618144e545198876261c57e8ad513fa2c3c28c8af08beb04b427e45f38c0e2d5a2a6c00d0a5348fc6a04519887e4782272c5030b6a12ec68844d192ea46e223fc00d0f59119623286070c1240cc23f8d7d160911960068d4108ca40cc30282371cc62c221fdc3ed1a1d006600c870b07f512e65848605162111fe6af898715ca1fe433a446588ca4a844d944659abe11865808ae90a0a19d221dd033064a140c66b833c880f0b0c65a43e3a066140c1f14209841219c21f1cb5f23390d56186888684a700340eb89370c0a094c55489f484a71ab412942f39366262c4c688c68553003469442698faa00bc13888ac84a7343c2de83ff081e00bc09b882884972bec5718a53257a2612122c0270a0a2c020ebc935182504163438691252d026679e814b1d29009e574860915c5003604c8027001a04142b1811d0496104c20082510c69041604c8027020a003418892ff03ae0f8c23241f98a2a3522049c4110971003608280270132188c35783110f8e19a433182a90dae094c122823101260dd400681f90056042c9698135250a0a4a0fcc0990c460c4435781050f8e0aa401386690dae206c083c401103900368a686d7001a2c9c64a835521e603143c4802b099504160138b2701320c44013869d0c46198c08281f9020e094497f82f3022a2e8463a410781320c4408286230cd21b5c3e380270d5e041c2944105804e18dc04c8311004e188c082825125fe0cc413490e305ba0a9c0178c75080210c2082c0990622188c33486d70f8e009c3578105020f094c122823101260db2006c2310126048401784010019024e296809309c9041693d8c4f06e9024e2968ee5020d009e04c8093004e04140f7831121b20f8e331861b06a904160138093013234bc1ff87c701461594188875f0cc6206c08281f8804f026420380270126188c52b809508c20f8a20ec6051711101e04c8407004e024c04a92ff061246fc15980290fc1101e04c8093004e094497f80950d3e1b2c198800f054e0dfe3f787c482db3f8c7f08fe71ea60024774410580560074082833902620e3c0e882cd0365009e04c80930c461abc1888095080e009c05c80b70176025c03c837f0f8e0b7416c86d70752091415984cb086a00ac0b644078622188c87082550f8e0aa2013c09914ae009c1f1c82b1969) (ReplayFast.packedGroup 6 0x23da124c0fb254a18b4356811b001a009c09b823301360fbc2c6856703421adc3358617087e293c6858ade84670fbc47e8a510eda2b8209bc00d02360fbc013860701f604ac57e890104b2075c7318bbb15aa33cc566412b81d603ea08dc0fb023649c404d411b825603ee92a80270c1200343038b0501e30cdc032c8ff0a12142c571825b15f5003692a80f101f6026c2b18065001a18dc11940fb826e03c403280270c0e182425d851520660ca4356811b01f504de0788137069e428404d423384662a7a09bc02701e201942ad86070c120db461640f1a4aa40cc03280270c120fd2033c7e906ca2eec1a68257104901960328067228a1b74208824880cb4954819806500ce03c43528e2904ce04dc12790451259093e53d8923064a4bf482d41378a0a142449d40f180ce03ae0eb8259234a0d4436780f10b6a1a6c71482710f89019e032813701d6019c208856304934a041244067849e01ec00680270c0e019409b80eb2066140c16183251abe416c11b80ed260e019c5b1826b04a62f6a135c2b510d64bb46ce835f0b6e10543ec8b2c84a7181c006818f143a34fc5964067804e00343038065026e03ac3528505099e2ddc33b80670b522cfc975818e849f00340328ceb206504de00680650d4a094c0958ceb0d6d01960c38065004e181c1278533013607f4556905b01da47ec09b860f0f91093e667826a80cb0194127825903ae0d44084857110020f1c12982a904d7009c30383792065019612781d704b2094c34d903304d616d407891a50d9e0192135c0270c0e0de2127c4111a863b7c2e9810d097e093a013d255004d094e12c81d706d20d2a013c00d004e094c179836305e60b3c01382530ac600341b6826b04750bce013927104a50b3e1298027001a0b3c17983638c6e12e2179c00d04a60b3c0138e1b0ac641441b680ed20b62a7a167c02704a6149c2b1841104910b062dd8aae84a700345f5800d04a6255a154c2711c51075e3498333066a0f1c44641a7859e369a013c027013600340958a01034e075a129c5090551075e00681d70d6d069e0068027013604ac65f903282571044271406585321f141a84027804e003403280ad04b600340d3406584a60194160800d04d20d8c013852701362c9c828812b01da10041799135263e0e4438089e086c72dfc3028b8685e715cc2a4885508a50b06013825304b7156c1b64253804e003412d8b01120a12e40f2850b04a5096e00686a504b608ec821826884b7009c04d80fb09761454356811b8fd23acc08d40fb8976145412d4065804e026c07d800d00ca069e46389c10a16069a032c09b004e019407dc52706ca41447de812b021a100407d4065801a019411d84b904d74114134cd651281019604d8365004e019428184bb04b71ab475987e906990196006802700ca40cc58081e504a7163c2b382458a2a17aa11cc3650d3e094418688b11b12045416b4065801a40cc4824027804e026c00683650552140c0eb82390a122f8c5ea86050b5a2f7447d86ad165e1fa4032834d09623aca11cc00d12ad069e006929e804f0aa4013800d1402069c00681d7013608e42848a2117c62f548e88605165e0b145ee42398136003446d894f12824744302890b058a2522013c00d004e28040d3809b04a20a6415481d717d6140c28489410c0a252403386ad1216003c75987fb0092015c92941d795d2142448241a7801a244c69c8b66804f003449b8027253e0034819890513fe069a013c0270bb22f320d3d043160103ee3e1805a8137026c07d81a70c0e2ab20d3c09b001a2ad207dc0eb01f6061e2da869b1e96146c3568e2911da16f413d83c7234a131c36786670d2d03ee04d80eb01f618240d3818714f9069e4ae8a5281f703ac0c3809b001a280454192551a7223ba056c61b0c0e4b8a04dc0fb015a1824303809b01d6149c2ad84eb001a1abc6678a5f2452271c58283ed0816416c2b48bab096212f45fa8ba710e240d20c3c55b24aa0db2056c0fb01d6026c0068ccf015a12e207dc0eb0136156c1b68c4f013502b6192800d199e28042ad85690962357c33b85c3186d026e04d80ad0c0e2f84303823d01f6240493088c481f7181c07589b913ae0fb47bf40ad815a00340c3800d015a280404d80fb0d6e14244a481a7129d03ee00680ad140234e448240ad801a280404d80ad01f649844ec89d3034f0c940d386b681f700345f540ad81d626e41f6800d15d23dfc4c5409b813603ec3589255015a075c45f8981064a416c71481451e51075e358850301d6142445e83250d5a38a447685bd04ce0f1c1b184c70be902b692a812501f6026c87091f501e202b40eb823920b6495407a88d2847323e456889f701ea11f20ebc0fd0a12000c82d840481f7026c87091f501e202b492a80fb2066342c4c040fb824a1ebc07d9033080a000a07dc7af01fa40cc47c40f184b61d9a04dc0f10c12495489480fb01e2182492a912901d60034281842d1e961ab404d83ff009a01e42de802f098e49fc2bc857b252e032413985fb256240f455e40fb99f20034819802681e3003417980eb001a03c407d83ff081e495415485031e961ab403c85bd005e131c93f84fd0af215cc2bd80e7019209cc2fd8f2725620e2459c832720f2061e57489290e32416a07dc8ed01d503c607880eb24aa026e0c38f4b0a36))) (q (ReplayFast.packedGroup 6 0x3af48098ea3203a101480c45b39d3a3dd40a38f4485ab0b5428c85f31871146630184db8c12310a16acd2905a902d605a8c38896f02d416a4269804e0a14134843485ab277c5f48c0912aa26dc6104269804e0c1c13b836504a2096416a85e90f7a03941ca824704ae12dc290850309b508ee13490b10475136e14280ed046e136c1f6843089b70e5c65a8496872f0b1c26d85cd17ad0e5635685fb1d06140216ac027050a095c0158123080210cc013825700561454091402786ca14e41a58333004e0c6c979828d072e3ab2013c51906ca0d4c1a58539072a0a34013875f05aa1c0a013c365051a0d2c19980270a490b5636a82d4872b0d941a58689217a075c28c869f06a61a3c19985eb066a14e4230850308560a346b685f504ea3ab406182ef07960a742d983950c0e00c41638ebd0bde408a2fac6890d2a178e13985e28a330d941a585eb0d12146417a90bd03ae118428185f50c0f003424b45eb86ca4c941b2829506ca0c1c1a583350bd616422fac2c71d7a195462545eb860e1a2434a85e381362e022ecc5d30caa2f4475e45d3984624dc5f5850712a9170e05a8ebd0caa2fac7088c088b6f0b1c75e90008b670f2c212911f0905057e0af85008b230d2c148833304e916361b2829482bf057c27b4571a0fe0fec1e545259d5a149413a456b807235fa2b4c4a1213204f22a6c0df0e6d152653c802b08ad151e62e88d9005d14c68548091221642ec96b452d8daa44b421245298526133c7c78ead0dd61492226c44d01910ba68b291b085ab10941e98c0305d20b52292c4d1079512de3e184b689cf3f5c273451984fe22b2282c68707d513ae7d3814b1e7113a627485e30bca3fc2274cfa10bc23eb2127c94f049e251a272c02b0042048a271cb2b06a5134605c80c3041d0d7605380b906b9133e1498ead079913061e988a3079912f637588b6826f04dc8128fdb0c9e407a25cc69307d512de08f834c896318a4889447f92b230940f289e288d70a6c51143fb818e45da1dac34b069a015482f434f8d5a1fa427e834b069a131c99a424f9a5a24fa125cbdb1a5a2f4a124cebd08d5045608a8352840f12f425c83e10a9d01663af90d91a5e07bc114805907c21f942658d7524b5043e88386b2817b093c12480bd040e003408786b5140230445678a05254a18b4944410f840e00348708bd0817b12dc0878207076a0924006824b017a34c435a8c110ec6281456e898f1a9e476a125c207021e1b9c8ae4207840e019600686b500ca3042103c249040e003423f86b914ba2bb4269928e840f043c25b834f049200340878a5d24024a3a08bc2372201043e1038117021e092400686b90d6a1a8c8fa87f8840f045c12484b7001a08cc1fd824a822f2c9c087c249001a081c08784b70962045c6a644b1801a12dc124810f2142133c26084b1251e2944526896b23de2792267c00d0492043c6a680ed0d6a4a3c35187548983292c94784b181da3532087c10f0492003435a86b90d46130400682490d72140c08784b7022e12c46a444c180ca1fe2125c66515c5043e12484b7001a043c260824b07f70fec88444c18492003452e847f09764a3c1f680ed166d043e124800d021e081e3e786b8821f428425b40bd8c42147c2ae8897222a2dbc10380bd021d12e625e8b151da112de11984b70492240c284850b15ce2bfc2ad825b26322c3c88d8b06896f092448482490466142457682330a160924281800d096e333c20881a10d6a1a8c57e44b78466142c1248503001a12dc12d8bd0896f2bec88486b507da1a8c0d08afc89630fb423fd109161911f669787d103dd11ae31e8ffe88cb1b9c39e851b0a622aec10644618d121fa2224c61f0ae21f4a12fc25f10210d8e1b19291246e2dd221ec6a523590a8e24582a288771374472438780562c6a174c38705d1103e019872e826b013409a44098ac24c22203c1c70ad5101601c8c8687df07045c942a383820a8a004c1c700110f8e2448b2086f30544452426384c61d921b1c99b118607a44dd435f92fa079456443378dce356208ac0571655009e458830d06ca3624128869f004e0452194c623124d0bce139830105150b6e16e82f305b501b6036875f05e70c0415942cf80ae107a161c3770361045614a811518ea433a075c6ad09761454455406581d60192154c2311dbd09ae83f820f01a22a5c1494267823e17a41a942538b521a4c2a385c8816b1acc33686a512122bb405a898e80cf1ab42de806681e34c542184065a4aa0194124824f001a23b41f6910901e1093e00690890d690196032823da4aa08f2124c00d20d108f6006823320d20fba11cc449252d016e1b28695098212fc02d4065a4aa0192118c4130802047c118922480cb003403286b88467003435c40658a0601941f681a18d5a12ec7598d4880cb00340c3866b0d4a171c0324187801a1ad209bcdbd0c2104ae2b185151b0a2074535810b0802046e26b92ef005d03ee139809b9fa23a0c78640278c5208e2006d255004e181c07d800d0136333c08d812b15ca295411e89008257026c0c380fa8237003404d802701f6181c667812b15ca24042848cb48137009c303800d023604dc04d8ae515fa29546498900813704dc04d80fb004e003408d91f504660fbc127858d0ace1ab40d0824915e6240c57390151561093e5688a4d1926) (q (ReplayFast.packedGroup 6 0xe8c28d846d069e02f42328b3d0dba01d41428f5080cf0434033825900160e8c02d851b08da0d3c99980bd0c7a0b5203ac0991fc9019e033810d06961a4c08a888d09c601d41a9805b0a360aa41a7881480cf043402d84e300ea0a641a9800b0a360aa41a782fd0a7a414c837405ba07e0f4c128805b06621d6202dc3d304a2002c135806707a6094400583a304b20434123821101ee0ab4142827b01863fa402d835f02fe08aa02dc00b0746016c108810d07a6094412c806701ee091c12b82ad050a030c8c9842b0cc63f8c087834d01da048c27287fb01b228bc05e85bf02da1fac276935f01b505b624f849d01b7154423d823b02d9030e156827b24461ef45b68397018606e415580db1f6a3e747f48fe71fbe122c8da42ad9d1e0ed41a3896080cf0f4c128800b04d6043415683d30016016c08685030d5a0dc403c827b115a17f450a8309076a1a4405e8501019215fc033437187a6094400583a3021a095c108841d069a1f0c10c80bd224a2cf472e89e280b70f4c12884d500b50d8e0f281e316f1099e301895480b7002c1e9825104d60f4c00583a304b204341088371050a09ec02d826708da03dc7f4835f19d608aa1afc82d13460d7c7bd40f7967a2ccc28480f684cf0e8c28180f71fd20d8c24b8c110c0a18248218c1a821f0d1c88140f78f662cf41338b3301ee043a156c46d069d016e1e9827b050a002c1d18259046e084435685fd0b5202f41568c4b167a172494c805a86e3002c1d183d304b20944108844d06e20e5c2d982671d1d11b623083b4889b0f4c0058211021a1ab420e834d066b1a5419a85e3115910761d18347076a0c8474743d3821a0e6608a839909c50d8e1d1821106c50e6603a843086c70d8c7b44267968e107459e410d873214541e9834d021a091c133840108590f4e1a3849309cd0eae49c81e712290e661a5851508c10e5e3de813c86e3030c1188f8e86cb2f9472d8b308667073c2b44321817a2cf2174cb3d05ab3af47f542ad874608441b18c37168e016c7be42a980160ed43e0834704620a52135c0bd049f2434483832b049702f44d088dd121a396c4a8423b8496390c11d424b96522e7c7558b5c847739447774231818602dc1904137a3c60e2a02dcf670ca23de2005d25506ca002c37584bd00b60c6c4ed8f510cc61b741b08c6280b70d94005805b004e0d32033cc0d055a2fb202dc06704b20944123836500161a7c02d88610abe006c142826b089a379a02dc06704a24afc0058067048e016c12c836504621cfc3758285079a0f4c0e8827b04ae048c015825105d208dc25e869f0be20fec1d5818d23520aa41f6842b083e1d7423685fb1eee08ec0068137049e3ff44ab92b907e904de0068f5713c204dc2848fbb04950aa6476800a847708ec5244231886a146c005405b8ab608c402d906c80cf002c1b2869f177614e434a868f0d121a4c19982a904d6238c03a858d0d3e2eec349800b0d2a0ccc1b2853905521a24347826b11c601d41838066855b422c4f1406786ca146c033859084d71bac68c88610406157c8d381d90b45009e28d846080170d940058bf7004e0c6c68089db04d622a2013c365004e0964005834d066a118434486930d2a0ab485e85030c0e18f42db42ad8bfa03ec907411d98922efc5f692271871002e1b2800b13b634040e8831b004e09441a38257048e1fec08e818f04d70ab41fd818d0cc5047610784d104d601e47c741078c5e30b2005c00b023a0b541b283711b1a041c1348248820f002c08e802704b20b540838cb486e3009c16a825906e2148411b8c39092e4124624437185aa140c65a42d5804e002c1b88109048e095c139c7fb0fc21ab407d8760816b02d4524400b804e094495f800a84d308ac4ac4253a2622552083c7bb223615ba05ac9e308fe445c5df400b804e095c12387fb00160d1c076825904a208dc1b284c10daa1b5c372810702460ed405a834f04a6153c96d8529232609cc3038a7104d109ce0158a6e84d30e5c13485cd187109a649b8e230f75094e29284c10dca15c41d6852904a6160427c4253a326030c0dc8e2d0c8a208c303874304a61ec42ec8615073233bc7e64253826e12da11dcebd1d8102d6005836509821b940138259048e1b5c0838347076a095c09186cd046e1a7c281826925b6159c27688e304e602d424b80ad047647cc2f940b584b2094c05a427380160d9426086e5004e091c36b810704ae048c34f825104b20d1c1da826925b6159c36684ed11c616a43fd854f0ae20b54281802b046e114c241829304e60eac1e5843103ba0fb42c785cb182d120e36b86d5232610ac24142698ff615c426086d70dca0b5428186cd01da16042788079041e14041e586ad132209a2278c529238a151a16ac0c3016e1ca416a863f0d5a14041ab81d907950b5628180ed072a1914134c2d5096e3fe443985c2820f0d94086810704cd002e013825104d2063c005444d843218aa005c027050a002c21a42c7980e113473e400b804e0964134827706e20d94005903f077a181a005c02704d20dc412b8365050a0d1c12c82510d3e002c16383fb0432069c202862b1b49101636b83c903650b1e281802706ca40fc13b83bd06320c1c142825904a21a7c06484ff03ea0b1c2d986b918963af446e894323ba2542163c00b0a0613c43cb913f058e) (ReplayFast.packedGroup 6 0xb204cc33101ee17ea016c33105322ea200dc02706d6002c05e8c4b001602f400d802706d6026459e80c70c7a3af46dc802d04b2398c34f862704be3674976886b082a1a4434282db06ba08e2063c01b0016009c1b5809921c200b204cc00b017a009c1b5801b066203ec04c825f018e3af46218c49149216c46d78e0c818f006c12c825f021d026600580bd004e0dac6248099188616c475e8619052e031a084c2a7018d03ee00580bd004e0dac5ca4099804e006c870833104b246e400783690822043200dc00b004e0dac05e8c4b0036002c05e802706d63af407d83a3167a18f40b680990c06403207dc00b004e0dac00d80c7052e02f475e8c4917e630e2063c331071d030e0f191f8803703ec12886ad0b7a031c1a8801b0185031e356802706d20cd2061c0fb04a2030c063851b0a2a009c1b484e5021209f414091bf1d32110c027841f08610426013836b00161bb435685bd04a20da42fe85fb0d223f4463790f30f8214041ca919b060240dc43d40c78d5a16f40138369018e213423083510222047c91140c381f60944005802706d20cc400781370186155c8e240c38186483a07dc00b004e0dac016802701f60d143ac401b804e0da408c810904e6006a07dc00b004e0dac07d802c82231ab4759843300ae1fea07dc0fb021f0cc407b800f021204643f040fb8662009c1b4800f021a145407d410d9c922ea2082c10502a6052473d41059d0a052c79840fb804e0da4198800f026e031a07bd095071d031e82a84f92346483c24f810481873f446bc407587562322036c52f0f09016e55d820d0b4d00b605e8a49017a31245ac8b9523a22c72013c69f00b600b42af806d004e0cdc26a4027805a01b428d880d005a01b402d855f0dce146c2ce8573004e096470d873f001602f4128823700ea0d3408780ed17da41cc259842d07da136203ac25704a2157c1a392c4804f016c016806d069605ec013406d80ea14e412c802d0e7e002c03680bd0c7a3af4303900080eb00b439f806d0c7a002c05e83a305d101b602d806d0696362c1a6824704ae0424139821280db00b402d806d004e00b2036c111108d00b6016833100b636240c7406797b203dc3048bde80cb031c8e5402d80b6084c033802d04a20c4497f91bf051900b60338065207e00b2032c4031ee100b600583a300ca019c01682b1023a1d8405e908d187201b41f683e107fe456403a8c430b56171c2e585e1200a3f0477886130576290203ac3a300e901b602d800b00ca019c05e849918720e8c08e802d05621d841ea806d0432198c142827f01f63e2c621406d874630e45ac8bed00da0fc41158fbe80db2d7456d8a1723a22eda033c00b00ca019c02d802d00da047406180bd074640fc086411d801602f481f8b3c821b3af4523807481b72f942358b3080db094403640c380ca1d82033c05b01b6043481f802b005a0f1c24c800b017a019c6c482511fe6030c2158460821b036c1f28065241d036e06d8065023a40fc086411d8b7614142fb410d801602f475e8b3d005a0e8c0868d89056201d2086c6950971036e81f80da81f740348038f970eae3ec206dc3e107d2002c05e806507462cf444680db1d7a181c80640db87d2483a033cb3d021a019a032c05b00ca036c07d8621023a4cc207dc0db0c7a03ec02d8065023b0ffc10940fb80b60b0410940db80ca016c06d80fb074a1a0c85540fb80b6002c0328213017a00b487980db25fe2cf41d18af71f69036e02d800b04261274321863d18de3f4417780fb023a1aa406d411d80161bb47d991a081f715942399011188206d2032d03f00c9026e5a18b7b07262c0a032c065213a148c032c065013611846c4409b8016016c032889502aa047476a80fb048e0a1405e82b1167a09a41d1809b1faa3bd415c8fc281f7019407d411d80ca10d207dc05b06a60d2c08486950d1222aa04dc3a325f240248058ef508be2862032c15500b6084c016802b00ca362412886950d121a4c1f5842b01860bcc189809a80cb002c0aa805b01f61264262806508560fac7b88693023a0d2a032c05b0932002c032802d0186096408e4065804200ac281800b07460554048805b0d3e16ec05e8b3d0932131455787f107da10ac191824b00ca075c1a389a51e7a0ccc09e8849035d075e613835281f718f401583bd098a1ab407d415580b6055410983e11a1a148c0aac15500b6084c01690f325fe093c6c441558d3e44cc02d821302aa0d2c12c83e11fb2002c0eb811d846e02f408e41d787ce0f8411d86ab0d9215220aac6890fd2055402d82130a061a241f0800b03ae1484127843100f23b5413582a90ab2301c92c42a99fb2466c0e981af01da32d45df8bed1c9630e2135c3e706120b1c2a4424f893a44cc31e8689252d055628186890646016c10983e107ce0084015800b0a0204b4199813d016e02a40d780ed0a4210c403581551342256476c890884771aac4fc4239a6020b5a115c0bd15ed05b605e8c38822b41a4586410f968e02f4033410d817a31245f6860712ca2efa07bd30317d1036e2dd823881870a542a28290813302f46214067968a2c2c618832b00cd016e92a805a80eb2bdc7e24067968a396c51b406586ca288a02dc05b066214e46c4875880b7016c39f8065004e3622032c067001601941274067821a016c03383990016))))) (q (q (q (ReplayFast.packedGroup 6 0xccc7d383e30f421e7c8a58715140e0d560658edd01a20d547af435381a23d7c0658edd1f4a118c1af83e286673e947d083531dba0ccc0698f9b06b23e7c2318fab0ca20d7c7544369a296373a1b2c4a706bf41346e7435988560cce1a98edd1f4a3e8424480d5017602e474883591ebe0f047cd835f06650d8e7cd8f89068e47547e4435f88b603541a98edd1f4a0d7622f8fa308c64a547cf43599d220d3c7d24355865602321a9cfa501aa3e840658e91019a3d7c1a7c4ef000a3ce21a5d1051b9d0aa624682a886673e947d588810ca2378206ac3331f4a3ea42c48f5f01a2035414943339f523e841a58edd069e3d7c068835306663e8a1a9c0d11d2200cc7d2848b0f363e9405d845b08c649447cf434f80fa018c7d2848b0382448c8a7834f1d22034c7cd83518ca23eaa1a7c06b03ba02dc8c08b4b061304fc184434da2964d021a5c0cf01960a4a1a3ce910f9a3e221a2d18111010cde7d283a71f550cd60a88f1286673a440198fa509162a6a195c1991e990c4e65b8f98861713bc75743099ebe3a44757814d0f823c4a180cce519c61b7a17ec44503dd0bce21c873a8227044c1d942e99c1644dc6d0411383ba044a16ad129023a23c2163cb3d023a2d1a044c00b213a1b9c2ce855f1f9604945b782c701121b742cf8f51063a0c6c17a820d039e074421a806b04fe0a2439f88f11e323c547898f211e463c5c77e8495043617941ac8abe858f0b1c1428434858f1b9c2ce86dd1ea105c60b882c589be3542119c23315490b0e00f92ae85831abc088837485632b0432e42ad855a09fc14284e91f263eac3ab9000855b3a7c2f08e9c8553192c2544261a05a1ad2126c261049a00ba14cc0e10f2e2082145c60307f109ce0c782ae84d7063c20b42658452002c1324269847e002c52d425f8d5a3aca116c4f309ea08b212ec48708ba129a12cd0c923a60ad422d8ed484af4474882849523ee1dca082c1050e89094602e80631d2d093e014801d04c9092e7d084951f51091e24d85808157464c0559125052908f61329265073508ee18680a884672acc3018aaa84572efc1f88bec84070fb411b805a83431b5c1e7417d80aa09920aac2d7237e0a2a04fc565013e493a08ec0bd02230034088411781c211a2089cec522c5044608886b9022e01a42b1811306da446c1db4117a0d21f3a088c2f700d30034005811d022e01a4088411d823a0442034c56100d1052e13b90da822f003408b8088821b043416d40698d7201a412e928e8113022405e40bf8b56091a044c00d0112026408a4089801a08cc0a58089174a142c92a8920811305541198503017e052c044830d11c206841b6824508261b742aa9081014e499a044c22b029608cc005808911c20bd4055817d20d22814101898e82fb2ad432c8a9c8113140c005817d0a1602244794155829608cc05f800b047629dc5d2850b1242093c0aa423b847a0dbc11d824a849f01ec25d8eed061a0dbc14590ed0956029c16b86d51e55092e12590691626366c11f8a048497092c115800b156a2ab4251800b243a18bc558424b8296389c60e4247847e172211ec14b0466002c0be850b1c4e25320bec9c5153a05f449d423b861a0a541468c75070108ae3e3814b046608ec115831b174a142c490823d218d08ee0a5823304560c6c281823b0a1608f4863808991be232c11f8089086e3b6a11ec36f25e2237a11dd2f1146108ae18d800b153a142c47088f284330dbc18690c6817f495405f421386de0c6c86340bf801a02fa103c31b0cc6336c7a88e790849052e006814b0ef22f4412d814b8132045404c80bf02960d54978928f144a03f44b4414b86aa002c553814b13e502fe05f800b22924a3a05fc00b11e602fc5434203847e022476d41f98aaa081a036c37300d9009625f802483af3bdc295412b897604aa0d7c4bb1959069e00592e6809f157c1614023809e008a0bdc1bb145904d6200813482ab4bc450c414b8d6a4bc48e440d780ee035a08fc30b0a7e0f32086c04f0219026604c9271047a026405e8203023e003435a86a10ee2304209bc30d2219047e514809982320264006811da0d244ac947411980160034088d1c90d69026611985030131043e24f8d34821b08e45b280b9056504260448a2281f72ca421f8b3a81ef187c7a840c796ba2e3421f8b7080a301440d340b58f020e1204cc4110bad02561f681f880b7172c70b85ab1879009e5eb85071829006e01787fb01c213ea007c3d70ad5002e005802706d6003c05e801b01f6016c14b92ff15ed021e05e8b9480b72d648148b1c805b0d8c04c81e91385003e007801b06220254198800b1af20e2c0628b530cc5003e198801b001e00b412c8448805b006c007818f0dce157c34f809506621b2c013836b001605b40438503005a315424f859c805b006c007869f0d96063c005802706d605b4043850310ca10d2007c0950016003c1988c55018a35e2007c01b211a009c1b4836b001600b4593805b016a03b4007405b8dce149c2ad805a816b02f405a402d804e006c016800f801e0a0c331402d804e0da41a4802c813324541b1899c812b0cc4365801b0d3e02641628251012a04241bf800e8133006c005809904a20c443118109001e0b740278331177a1ab43fd85570a01026600d83310d96009c1b480990c760e3c6589097214e) (q (ReplayFast.packedGroup 6 0x3e84031848901363ce40a28f13087604d4090812500521d6c2088f4d047a070c227413580723d7c0258f9f08563e9c0a28f131f421224031813f1f5619440058edd1b2636540ca8f4d03860d6c7cc8229026a35540bd86c308b6419c0a0417b835617442e792ed0dbe09ac2cb92a881ef085449b85e704a5026e0258f9f0526000409f8f9b1f56194414680391ebe10ac7d3804d0016364c6ca81cf01363c4c0bd85cf25da104407b8199042a179c41f85d2833310342af92c481ef04fc10780f70e3105ee01c8f5f039e000409f8fa109123e6c7d5865102f6083c1068583075a0e9c3d2912705fd05ee6ca8d93027e00e47af804b1f3e002c149828d0136065476e804b1f3e3e6c000813f05263eac3288fa109123c4c01d814108b60a3401c8f5f0856322c7d183e126521d6c6924141a386023204dc04d085603845d98127255208b409a404b9dba012c04d82f51d220174231803f00723d7c09f80d324421e6c38491810b061c545088741032a47340dc8db3042e0afa04dc04b1d223e6c76e834508c61c5c3d087411f921e2c15a82b91f120c4c7d6404b9dba026c0258f891f5617147d08463007e0f5c0a983f881373b742318fab01363eb415487a122964cbc7d0409b80723d7c7d5809b01a63b741428f891e9a01ac23187db1f5205043c3921307b20f547268fa28283118c38b87a11422129c0cd858502ad034e246848b1f5a1f6c7d4409b9f56002c76e8f9b051a3d34328846300723d7c09f8001013609bc3c584af09523e8c7d68583090a122c0c68fa91f3a111426882eb032a1dbc7cc409b88c600fc3d0879f0f0e1c54508808f032a066c15a82b91e263e640928265099a17041fe403980723a4404d8f3902923e9c2158fa11f3e3e941eb84891f563d3406f81411dba066423180d31422053c0bd823b0b121c745fe8f9b0e3609ba0a0c09b1e72050478980391d2201240a48fa708563e7c7d28fa107ae3d3406f807f091206f402f801902e208ee04d8f3900723a440a48fa708563e7c7d28fa107ae3eac1428f892426054e1a5878280333eac000845b01520ad40a98285059200647c48f9907e20fcc10e863280330a141648f891f3201142e2821d003105c603f81539f563e6c3288258829f118c753409b80723a4404d8f13029e3e9c2158f9f1e9a13bc7d28fa10496018c0dd807f0e0a373a04dc13f01c22db409f80391d220004024800b01c24a6c090856303ba3ea40a9842b081610ec7d2859f0b1213dc8f186891f3a0e2c04d83cb047606ca0a9c0e1027e00e4748804900160484918929a8197002c092403980d607740a98fa70616092c7d0814d1e263abc070813f00160b147cf803918fe2c7a05cc07d05560ad48ad808a801f002c0934001816e02e40008edd01960c240008edd01963a4402e800f1f523e9424592110e0e1e3c7a640bb80ba070424587b51b6500060078fa901723d7c7d28589091601f41ae84a70f3e1e7438a80bb011a00041f740bb81720cac7af40b9801e3ea47a681c7016e02e405d837b1dba01f40688e911f4a003c7d4848b006607aa069c463249a2842067d10500ef373c7d0400f801e3e8403b8f9f01963b7401f8fa508c6373c3c6871506a9003e03b8f9f1f4a3a440078fa080ef3e9406a80768163484474840779f4a033c03b8fa709de3e8479c80b101a63a44094d0f920f6035a069c0b11f4203447af81bd002102c605880d301a205c47af40d3827e02c405b80b91d220c2c0a18f1301c6015c26f8123024e07fc19883a080ef140c03b8e9101a6054c27581511ebe128478940778a0602c4344869509fa02c4344869501ce01dc45540d3819e02c47d28e9101a63d7c2c582991e72039c6338fa100ae43e437886f30a1e133409481bb1e9904a65058195001604a214cc0d720f61c3490840d3817602dc05c837b1dba2d2c383911d01a6081679c80d78f7e3d32069c0b101ce2db410288d4819f3e740678edd01a63d7c06880d7038a3d3206bce91006601f40f540d39f3a02c40ee81bf05323a4406983cb01ae3e9c2778fa11e7200440b8c1411e26002c071817081af0a6474880d31f360ebc0df80cf1dba3e9405b858b01ae04fc0a781491e261f0479c40d780fa43bc42d80d70fb90a660df80cf1dba01f47d2805d006607c47d390c50ef9033e7d280cb019e03347488f9b1ebe0ebc0df81f100e63e9a0f8c34f1f4102c67d280b101ab12247d040b186c63b741998fa706a63a440668f5f02a63e942c580cf1f3602c41a88b7c816302c47cf83631dba03347af83531d2203547d28d931b2a00d401b8f131f123e840028f3909ea13cc14c40b186663e9c1a98e9106c63b740668f5f02a63e942c580cf1f3647f438687110de21c6c19b80b103e20eb41d788d51f390d8e1998fa71f4a0d8c7cf836b241a3e821b5c35d0176035405c836b1ebe0f047cd835306fe3a421b1c35d0176035405c836b1ebe0f047cd83531d220d8c1bfcf59056a0af415c8f8919623e621b8c4871f450d8e1ae80bb01aa02e41b58f5f07820d4c74883331f4e364c6ca84eb02a23c4c07084f509e61e5c410836286bb03547d2845b06b90dae1a98e9100660ccc7d38fa50b161df40a983598e1a1bc47468f4c86a73e840658edd06663e9c06a8fa506a63e7c1ac845b08be0d7e94a8fa286b33e9424480d11ebe) (ReplayFast.packedGroup 6 0x35e01e800507da05c479c80091d2247f4383911d01ad048e1f68005007a048c79c8171885e056e070804902b6003a091c1231d2204d603d81bd000a3e9c7d2803d0012002c0928195141625dc7a64123825a3e940028fa70b16077401e800900d647f40c0870d0de239cc0ca80ca800b148c002409b832a039201fce9100121ed2002cfa5007a002401f80051f3e026c7488fa100164a6c0708f4d1e7203663968dce8137026c06c40e58002116c2318b651db9026e00480051f3e47f438686f11ebe06547a681bb03da16240f88fa8800b3d7c0028f390016026a002cfa10856001474840d9807a032a01fcfa5007a0024000803f1f3e015c2158e911f4203941ab812320c23ea406c8f390fee1dca072cfa51d223e84004819503523b747a6803316961c1c384818b0e2a02346fc845b1f460f8489d8263058a026c06c8f390386095c0c892ab1f5100fe01e80e51d223e847d5800b07ae1224092819503523b7401f846314220504060871707b61e1c14540e5801200048fe8707223a037c10781cf0409037e004819503522e2c76e403d8a2a427428a8b27085a104426e8fab1f4e3e9426680090ada00f47d0843500162ec427c905501be03941af403d821614542b68b27085a100420880571f563e9c7d284cd00121f847d080df01ca3e8c2298fab093a003401e8ebd1f5903960048cd308be1e4476e86f31806143c2c58f5e81bf246c48f8605123903061eb878d22961bbc3d092131f120a147cd86511d510106020930b128501063028266807b3eac3c285fb09d200346214039a1ee3ce2004cfa500723d7c09f8001001200f402080c11d2231d48c9855d0eba0c3410840c1808200f400480391ebe04fc00080c1041e16642ae8fa716ca0cd2060c041007a002401c8f5f027e36540e881cf01823ce41088143053a31647894041807a3e84244800900723d7c020858301be04fc000803d00723d7c02080c1041a1bac1d68d951b26002406982b522260b4c1688f9b20060d1a060c03d001204fc0608c7523261cfc593904b00160b540928f12818300e47af81cf1e7200f4004813f1b2a3a4427581430b363c4c601911f0182144c09240df9c06200c22d8053094e3e7c75887a081a731d42589192808300f47d08063001200e47af813f0002083c10881b903a60eb47a68fa900fe01048c98b4f056a432c7cd40419f4200e47af8001027e00f410781cf1e723d3403f81d1037241fc10884d10912018c0048d951d22050c7898c03223e316422d83151f361b047d6914f0c8a452c9a9403d9f42122400480391ebe06a47898f4d007a3a440a18151006a3ce47d3804100cb071c2778fa880833a4403f81ea807b002401c8f5f03523c4c7a680dd035a06547d084891b2636540238041007a3ce40a28fa708563e7c7d580650b0616542cd8fa90dbe373c203914b0a761e847d183a708e636ac7cd4065827e3e840318001001200e47af81a91e26010401e8f39028a3e9c2158f9f07ae011c7a681c300fe122406e801900863eac0ca821503a23e746e7878d221e1bbc35f8db71692484c1fc85af065a0892020c009008e00e47af81a91e263d3406e81ad032a3e840318d931b2a012c62883bf07920a1418683071b563e747c4877f08ee01041578f9f150a3e62025cfab1ebe0eb47d0848900c63e6c328804b1f5a13a475f877b0e4a0136006860c80973e6c7a6807f0ca2012c1e18f9d038a0962025cf4d079a2b047d481c702e100f601c8f5f1fa6146c00480391ebe3f4c39f8583039e002c0d48f131e9a3e842448fa71a623eac216802b0f22452c37987a1074e3e6c01e80f90a122a3c0258ce109d2310a025c7db0c623ea429d8fa2807b160c00e850c80573e8466984271f462984274401d801a3eaa004cedd00723d7c0048f4d03a63ea47d0802b003a3ce401e8fa300963e7c74884eb02863c4c26f805701be07447ce804d01a6031402f807d027e364c6ca8fab00ca03940ca81ab03ea1bf432d823124ee3e62072c12309ca03949af402b80723d7c00481d31f523d34062801d1e7201340258f9f1dba04fc21582851f4e002c7c481451f423c4c21d802b024a102c7688def1f4600f622f884a805700f406281951a2e322c9168fa28013007479c804d1dba00e47af80091f4e13ac7488fab026a00ac7ce41359f42034c02f807d039204d47d487db1f5a13a41a68dd2826b3e8403e858500ca18c47d180b988be413a032cfad09d2192c0e6400980963e7c026801d1e72017c76e80391ebe04fc0008d931b2a10ac74881431e26015c0158f9d00ca083475a8195035616542cd8f4d0dbe3ea406f848b00121bf47d18f9907c20b7c16584cb055d019609f80391ebe012c7cf804d003a3ce42158e9102863c4c01584df00ca34640654065809a00e47af83c9003a3ce46c98001027e012c7cf842b1d22050c789802b1f3a072402f8edd1b2a083c0ca8da51e9a037c0328fa909161bf47cc82df059609ca032c07d00023e8424486fd1f320b7c2228fa322b637e2015c2e3077e0ea200ecedd00723d7c02680d31f42018c01c8f5f039e04fc3e08f1300763d340cd813d01b200ac00e802900ca3e740e286fd1f320b7c26580b880cb0efc03283b881370384162404d9f36012c7cf8edd00fa00e47af813f0002002c149842b009a3e9c7d5828d0ca2))) (q (ReplayFast.packedGroup 6 0x3e8c0028f13001200047d2802b0b163b741b08fad00323a4401a800f0efa2df47cf87070e22193c02991850e363e6c02b80a90592014415a8f991f12087414f401980223e8c7d48fa500263e9c7d083dd00d600041b08fad00320ab47d58faf0c96452c3d0932c803300ac76e8fa91f4a3e84031804700020d847d680111f46020c7cd842903c1004e7d48fa100223e8c0028f1309de334c0098f38802f0004328864b1f3626647d64013a0fa3912008cfa5007a3e7c00480130e0e47f40088e90802700f40678f9e802300e476e803d1f3e00440028f130012011c7d08fab00c60f5c6e7848901823d3403f80dd01b200640328f38802300e476e8435008e3e9c0028f1300023e8400880a708b611bc7d2803b1f3d004600b8fa91f4e3e840028f131e9a037401c8edd0012065400880131f3d005e0028f1300723b747d380090042116c2378f9f0136008401c8edd002e028c0028f131f4e11bc7cf84d3008611cc22d8f4d01ba002403b8f89014a264c39a870b1f5617141fe40a5800a3c4c0cb8f5f03a6001478981971ebe3e247d38f9f09a64b0c0008fab0bb631ac2e2800d17ad01de01080391dba005c05180051e2611cc2388f4d0002364c6ca916500ee065c7af81d300f6444a03bcf9b00723b740108fa51f56194400b80a3000a3c4c7d3846f1f3e134c961800100ee26cc7af8e6b0f8e219c2224017800a3c4c7d380391dba00842378f9f09a6010c7d2845b1e9a03740048001016202940ca899300ee1cac3998735030a46140c591270e161c341fe83f723fa170400b8e9101720a141328f9b1f323eac3b582e68173001401c8edd004211bc7cf80011e263d3406e845b016202940ca80091f4e264c02184d30e6a1c2c1fe8f890b8a3eaa058c0051e263e9c004804701373a448fe87090dde21dc7d0402181360084537409b807a3e7c24d80051e263d3406e80391dba3e9c0048001014e06544c9872b031601dc7af8455070e14dc0c881c306f23ce42238e9080ef00147898fa71e9a03740dd874d1f4900f601c80131db900ee0a9887680730014789801503363d32015c0051e26067400a4025a61e01ba00ac0051e26005406e8f4c802b009421a8fa5005600947d38077000a3c4c01d80090136116c00a81030e6a1c7c94a8fa90b0a143a00acfa5002a009403b802b07c23e84244809b08b600e47d5803d0c9624ac7d6403d9f4a3e8424480251f4e002401e4039899a3e9c00480010b06162c2c284a31ebe3ea40e980f71e9a058401c409b9f4a3e8424480251f4e01dc0028f130076000404681410e2e1c748a5871b094e0f8c2c28f5f1f52109c2228fab0ca213a41728f9a80ef0014789803b1f4a3e8c6458fa0804b3e940028f1300760024012842b00573e947cf8fa114220da438b40159f4a0014789803b001200ac7d380771f3e134c508814f0e2e005415040779f4a19240158fa109120014789803b0282117c7d1845b1f4a3e9c7d0848907c219240048fab14de3ea42c2803d895a1e84398800d0a2100ae3248fa5000a3c4c01d802b1f4200f42158f9e807b1224231814080573e940028f1300760024012ce9117163e7c5c2845f007a3e8a009c01308de00048e3800523e20004029846f07c2107c8e39159004a03a43138d75049a1e042ea402588de4a52009cfa100a611bc00091c722b20f840028f13001210ac28a8e911f4a3eac20f8035091221ac03780130e0e4414012802b1e7213bc6ba403d8012000403e842b1f423a441288fa51f562d2c2448707220a109c2748025093a3ce42778fa900ee00f47af40778b12048a01ec18d03963e72012c0090251004670f85df1325003e8fe8a3f04b900167d08fa5001e3e7c00880050b0612240728364801f3e9401e8435004a004400740259f4200f42448011000a160c000807707c200947d191c701723b7203bc4cd1f4200f47d38489000a160c004850f0f521cc488287a119a63e8c042857300ed0216954859e80ef114422d84a6807b001429380110a66032a008c00500223b74004803d1f3e3e940d48f5f1e9a06ec2c1819503da1d3c8a58076807b004476e81a91ebe3d340dd8195000a160c00481ed0e9e46040588fa51f4212240088edd03523d7c7a681bb000a160c004819503da1d3c398842b1f4e00f479c815b099a143a02bc45b08de0dc4253401180123e9402b8f5f1e9a3e8424484a11e72070c0084057800a02142af92ba807b06f473981330e95003e03d80ca800b00f47d280051f4e026c7cf805701be162c7af80d501c2056400740d59e723e9406a800921ee3d3206fcfa501be128479c80d51f4204d40e18f4c826b00147d3800902661ea400ec01d0a21037e01e8f5f01be056c09a8f388267441488e8421002a04ca06fcfa51ebe026c7cf8e9101be05a40918edc82d300240008b6508b611bc7d184871571037e06f8f5e824700241ac8b4a81bf065474880051f4e3e947a681bb144d035e2b384f8813700147d38fa5007a002406b8fa90b0a122c06f8f5f01363ce40ad8e9123fa129438881950e360394253409b8916161415180090dee1c8c3d18753094e026c73940df9e9a3e9406f8f39001203647d040df807a00040ac81cf02b6083c06f8e9081af0fb40028fa5007a00240918f5f03a605c479c80d702d24ba40ca81a91dba3d3450887130f7d) (q (ReplayFast.packedGroup 6 0x94005805300b61da4418405b80a600941b98091014e016c444884300da26a48558a63179e140c342922f0d4e221202dcca7014d009604880a7004a329c3f340258122002c02d80a9004a2a72054c0a703c601fc03e80a581ea067a048c51d00a5021602d805700fe01f43ff80a9104d020e042807f0106220c00280a4810b021404840a9998a2162042c0a700ae218c65388910676014c40f80af0109029e02d880a8123002c41c40858aa62f0a029c08500ae217c02d880900fe01f40d281a3194e03b40f1888b0fe64354029408580b6202402b885f00fe01f443f8ca7111606940768d0920a221d2029c875198a014a02dc8b900ae147402d406f81f22f3a02dc05b031e215c03f808101220e0a02dc06f00b60212048c86310ae0e4c428406f80b601bc04881ef0152091c05340a983de1594117807f00fa020405b80c51d92224c0da83c503e6116438084091aa9029e03780910aca224c0da8d7909424702048c6cb00b602443708c572559016e02d8cfd0106020444f8ca5115d016e44886c90ab235c402d406f903e01bc370862318ae490c95640a5993a21e2048c8b5112232a44344085910601fc04180810a86341442b406f9122028c02dc869195222d202bd0fd1171014e0058834805b3364663864f19cd00ae18d813f005a34044ed839f00563c7c3e38663031e083c974914d05260a541389265086100ae39f813f005a12f4744802b13b60e7c18d86e90f8e19a454586630dba02ac029812505aa3c8c78e811f001a18e424e810f03123c6c2158e0f15b6416c53a40538dd20c6c33486dd0cc6276c1cf839d040e149c31c8056805b0c6c331802d06361ba431d852d0cd100b60c4831b0dd234043348663084a01e41fd818c804b329c3fe401780de2a72002c005189e0db436b844101d6005c07380ad082604ec28a84bb04be356c122825b0c6e10042c0907f004a019405e802d018100960568b27000a18dc1228c4f04b6145425d825f1ab642048e380eb002e04ec2c0907f23360db436b86dd24ce46ac6cb4005810a36140058c4f015a104c029812101c602c40028025022210441f68b270d3a016c1c785ff052e024202dc2c301da310c02d8237021a188c8749287001e458c5aa4085810a1b740028053015a104c593823909560c346764085815a02c400280250222080a029c053000a029c00280ad001602c40128111188612ec28a823501da0fb48748603025602a2012c0b1015a104461c80ad08220c5c0c34005816202b4208816d00a6001419490510162313c03280ad0a2a2c9c2668583017a092475e863d1886143439887a1004a42a47fa90011ff6180c24384ac804b15cc0424005815a002c0588c4f00ca104c2008515164e12ec05e80b9000a08d408580ed2152046c1d18b3d014a2adc7f083270049001605880bd017202b462780650826100428a8211005a3dcc06384e11e060014016821109ae01945de8f2f028a2562063cc4f00ca002c05e80ad082610045938d850242038c06080c51bde3dbc00284cb0f6e031a002c3a3000903060988d79000902e60568b2703f102c6627851509761aac22086d7063d02b628a842c81532b0c55a409198923af45f940538a2a2c9c36586c90da220748548091074602a485082190d9242a404886cb00a6182c8d340a98a2a1b2c59386c90da22074854809107460fec34184bb0d1e1a2c59a825f16a604da053c6e918ad029619f8ab680eb10ac90f402d805a01d2050cccb199a1b7a04dc6ad109902260738c5c80ef0034130406fa2c62d0a033c0410016003c07c806701ea03b40378deb015901be6f589d513990106020894909b624f2032c00b06e9018e28b86d70bd9015e375883a80a71b242984027978e009a028cec707da47ac1a1404ba1ba194c22e85c6807f4b5404c403d8dc2457201dc8dd13e203e4511401d803a280a01cc0f5138500be2ae8ec2805700ac28d808880571b9c6b085790af6201a012c0fb16a1008636f8681071100761348b0a80330b7494680a1054e00ba00bc6ad01d6145490f40159632180c5854013854a0e741c640118aca028c0da400f953e08ca004cdb5006e1eaa002cb3d1ed100060088fa31f42334c3c886f30002160c0048005003a3e9a002c51b000300447d18fa119a61e54388800f00263d7c0ca80151dba06b47d280d5000a3c4c00480011b823a448a88fd3002e116c054830d0095005e0098f5f01aa00447d18fa119a6452c3d0878d227a3d347d281cf091e3cd42548fa9002e3eaa007c0d51f42004c7af80111f4600147898009001e418c74880350049003e7d280131ebe03540e78fa100223e8c0008d931b2a160c007816100323b7422f92f6803331d4069847506f9003e7d280111f463e842478e9100263d7c0088fa3000a3c4c0048035001e01bc7cf87110e36129c22d845f1f1a3b72009cfa100563b740098fa50b1207040088fa3001200041ee80211f3e00647d3826d0f22452c37887a10072282a010c0111f460f740098fa50b12124422e84a70f42452c136401980563b740098fa50b1207040048001085600fc3a787a1007207b2009c0111f46004c2438fa48027004c0318fa0802700647ce80131f4e00147898021037e00447d180830e4e1d2c0048a0b1f4900e60ca8057238d00860cb8f4c8033004c7d38fa90022) (ReplayFast.packedGroup 6 0x19f46f491e50081013600f817302ba05ac6f18cf71bfe351a01bc015003e377c63280071b1e003c34e869f024a007c6ef8dcd02e605740b58de319ee351c87581bd076201ca00ac01f0d361a6434e869f198e005402682d5003e377c632800f002a013464d8cc700121c3437887090e2a018c034894b006e378c06a8dcc809b1b6c0da4015803e331c6ef8c65009a0052031c6990d3e1a7400f8ddf18ca001c6c7800f1296378c6e6816706de33dc4ad90eb0761013600f8c6500121c1c88e894b003e37346f1816702ee33dc7228d46806f1a6c34e869f156a2f5407e89ca802b007c663800f0d361a6434e869f05aa007c0048707223a460402e801519ee1efc6904015832a007c6e68cc70316348496780dd019a073c7028dd1038a029c5a480a51bca36c441b8dec801f002438487150e0e017400f813f1b9a003c6638151029a050c6f18d4719ee00540668e051ba2029c2778de4802b007c66386db0d361a6434e869f036a0b52007c13f003e1a6c34e869f1aaa04940ca800f193600cc508808d1baa116c167400f827e1a7434f8125003e0cbc0d480e11a8e051c67b4009803e1a6c34e869f244237543e6888100e248446b98c9b006a04fc6638dcd00fe355409280a3059d001e003801f0012377c06f800f056e12ac6df400f803e001c0048e4f009a09e436c818300c500260038037001212ac34d86990d3e00c4007800d1886022c6af80148117003434f869b0d32003c00f823f186a1944325863d1bd900c600f8de91b0e0adc6e34009800e12ac00f80070db200dc16b8063001200c2031c69b0d3200340804009803e37a46c380090c7a397a026c037003e0a5201bc279044e001c00f86810da61a649428ead1816133c05e809500c500c6018827918d100c60038c81001a1a6434d801f18ca31ec3288c350d3e1b6462d81830895001e0268c81003e001c02685dd0db2393c71c84311c0e09e40474009806e1a6434f864f156a1a6c34e916900e208fc3888c3517aa1c6c50092191b91001e00f809104e2022c02685dd0d361a7c7278e39173610c4244862d24ca001c6c3803700e21c1c38491050d8e3ebc7239147212a371c018800921ba090a048c04d1901023e16e8d87228e00dc0388e470eee481a045c04d003e37a203ec1c901210136026801f00fa09e46e6404d8116007c03e8c650bba35cc3e6870f0dfe0132045c01f00fa31946ef85dd0d321a7436c8dd7086210d42448503016e09e40038d730f9a00dc3838709190a441438a86c71bb6108c8a383df19360b7484a808304860904047808b0c12497c08440d5803e05cc0bb8167198e351c67b8d3b033a128c73940b7803e373403ec5dd01aa01f432686511ca638c421880df006e1f3464287091c821c5424e914719563f2422d925080fb177406a82710d3e007c34d80e3052a01f439c87250eea1c4417d807111020ad401a80b681c71a6402687390e4a1dd438882ff24220eb409f806481bf360413c8dfc81ab31ec32885dd159634a463d8651003e1a6c34c86d90d3e183461a87b9220a31a413c8c5b01aa112c16e8c73228e3ebc63b40d98b8a34f206acc5b0b8a31c2041c01f0106326c64882b7192d008e0b5802281a7007c6ea8dd71ae622846c740cf803e0a3a065cd992655005634d86990029031e33e91e4818b179462140c199aa179466040958d323af2031cb3d1c39013e3ca8094803f018c13e801f009e31a413b8d77006e17746fb8dfb1bf9018e33e91e5003d013e00f867d0cf209fc2fe401da0b6007200fc04f003e018c34c863d1d7a397a031c699003e1a6c303404f803e003431e8e5f009e30fc34d811d020e30a2027c69b009e18bc08e8c36809f1a6c08e8c32803f013c144801f1822381c03d83410d6d007e00f804f05121a646218001018e381a027c01f0d32013c18d80c11886018c06287cb0002031e2f28df68183030400680c59b0e0a0c70340c18636013c00f8063846e1f2c148404f86360c7429189b5027206e432f869b0cf21a0434c867f0a4642144598c47058e349c6368e150a9a33fa00fc27f086a148c13e831b04fe0b8436d869b0d021b4c34c869d0db21a7c6348275003e00a409380a105aa013c67d814300c60e8c4d08df0809f1b6c09e9257018a013a042c21d0109012e2d6804a81730c9c19f917901da08dc6418c43234a46e436e86250835021637d8084807300e454e40b78a8205f400140af8b262a7201ec7c721c200f4182831104aa12ac0d340ad8d2a35e2012c02504b102ae01290908153009475240a7804a072a052c0251ba502560129140812300948a74085804a1b1201fc085000a28ac01f8c0d010a075c5fd800b17cd021601f8c0d010a2f140058a91131a2be201fc091023a2fec01f8af88123002c5484085997624c2041c08305760af46d840839ade0ae46b940818da60f443e5407f9c660d24233407d8bba0132036c0410ba605fc01386031885018e255838e80b700942f2848923210046076801080af03b404a405395d62fca012c025030e00943528850804b009402b80530fbe002c413807d014e03d411140538016009404280a700a601fc03e8373034a03b403140258106009402d800b101d016e0538083004a016c653881880b70094053808300fe01f402d87d703c6029202dc53500a5009603e80811992)))) (q (q (ReplayFast.packedGroup 6 0x3e0038e391c56361c14088a11b51000e00186790cfe13f2001c51b000500262f08c42800700045cd800723fe007c36c86d30cc20024215800303ba03440e98215001e344c7278e391c56381c02f84891b9e0eec8a5807d1c31003e34c800700d61a6c01b400380022e6c00f86d90da6198400386db0d361a6434e869f0006019c00a800f1c4a33446ea8d031aa638843278489024a017c0de80250365005600080071ca634547048d671c7a12240de828123da36b2007c007003e003c6e68281050e034a007c6990d360104033864d002a003c68385e10152077c60d4015800e35746ab8d4b09120f5c2f0828701b22b5a007c05f0c9a001c36d869d0d3e06f40548e3119aa123401281b30249000e0008e5f1a26393c71c8e2b1ac6123402f8dcf037a013a000c00700020a1c0038015003e1b4c36c8669085600040bc8003001e1b6c34d867d0cf21a6434e869f01e2019c6f48d87003600ec0188641057a11e476a8cae8037001c00a801f0da61b6433480030d361a6400081790cfa10ac33c80f100ce0a046d48e391c560f5c021800f1c9e361c34e869f11e20b5c6978641009a11747234015801e000400380150502006a00ac94b0007003c000800700060a0400a801b9b46395c33e86790d3238d42fe80c4802b000c000801b000e1a740ad8281085600547158d871c9e36a46898d371c72011410d83d709121bd200ac00100060054003801b0d3e1a74092815b23fe016c010401b800e0004140800f0db619f433c86d30d321b641808cdd085603c40608c42802b001c0bc8014800700240138003000e1b6c34f869d00f2000494d8029024a06cc6aa80490db2007c16e85030cf21a6400d8d3306c220dc04187cb111e1ec2001c6d9003e009c16e8009001e000400386db0d3619f436986990d3a0c0400187b105023d448f28100804f1a64007800912b20004003801f0d3619f434e86d9050200cc01a805d008e32f42e280271ea2479431e4047800e011c28180010cf21a7434f8d55024a008c94d80290042006a02ec0070a06000436d86d30d3a1b6434f83010046056c6b181491a2500ce00386db0cf21b4c34e86d90d3e00cc180929b02b601d201ac0070a06000434e869f19a2008c0ad8d530292340a019c00700020a04281800f003e1b6c34d867d0cf21b4c34c869d0db21a7c33485fd00da310c2d380230181000e00f8cbd198e0af4001400f8002001c00781dd02ea00cc34e800700d61a6c34f82c1006a2f644a28aa701f2055a02dc0070856001c0ba81dd00d6007c34d867d0cf21b4c34c86d90cd203c401bc06702ae010201ac5030db61a6c34e869f05821f2c69a87ba80670004003800f02ea1a7434d869f00660b041fa4033803e1b640008007001e0a1c06881d3106e0b5c0ba869b0d3e00cc6f18d831b860adc1608a3880671b640008007001e03440e9849f02ea1a6c33e86990b2a032410a82ef1f2a1ae48f28606801f003c0008007003e01e41b0807b010100860008007003e0ac4040400f8002001c36d86d30d3a1b6400791ff050e0a040ad8cbd198232e466f8cd919aa0c040e0805a802b05bc66e400f801e1b6c762400f800200840078007003e1b6c36986d90d3e00540bc866923fe04b40198cc71972337c66c8cd50602162437c8651153a10f458040338d361a6434e869f05a90086003869d0d3e05bc09240158cf219fc27b400f8db61b4c2d14001800e007c6e680011c0e003c2158dfd1bee37d43288dcf0f26452c89387a11d52116c2318c9f1daa0ad417d400f800e01ec7008e07000e007c34d86990d3a1a7c33f89e72536038482a926d00d9002603d80068003381c00f8dcd1bfa00242c180070d361a64328800f085637dc6fa86f9000209ec6bb85c5001a30d2007c01f1b9a37f43288009000e1b6c33d86d30d321b642d38abb0b3a034441b8361079a37c4010800d1721001e0038009803e49b2003d0e500c6007c01b8009000e0054007828f0d361a6411b80330ca2358c0a6895922022512019c69b0cfa1a6472791e500cd003e00a806100c600dc00480070d361a7434f800f006633646aa812500fe224c55140338db61a6c369869d0db21a7c328864f1ac60c046d48e5f024a37cc03f81b301c20b3404b8d131b8e1d440a380bb1c320d8472c401580c200dc00480070d321a7434f80151b3e00d466c8125006606540d48d81081e32aa01ac035002a1a6c34c80671c9d00d600380c680671a6c34e869f024a01fc0ca81a9056a00cc6554015800e19f48f2800900c6193c3288061003e00dc003828f0db61b4c34e86d90d3e36a472f805d0e0e22040388caf006a0054180405d80ba019472c848b0f1e34da032d1110db61b4c36c81d315de127c70c8069060200d4038870f224e074c34d86990d3a1a7c03282d5075a07fc17c8837056a371c127821f16da064c6894069803e1a6c36986990d3a1b6434f812500fe06a416c82eb06060192031c0630d321a6c58c811d1611018e00f800710a61a7c6af8ab4806700cc3d34061803e001c1494037806e10c2026c21b00c21a7c53b8699009a256450f86b4809b03e407780aa806f003c11b83ed18f6002434d8699190219440068c451c2e30d200ac1a90249003e00380ce8013007c6ef8c6500121c343788007001e005401b81951b9a013434c801f0d36) (q (ReplayFast.packedGroup 6 0xac012806a807b018400387c7001d00ae00380610056007a01cc061000e00ac1098088800f001c028801500d6010c935805c800f001c001800e800f021c190805d00d6001c0894015802a003a01ac00d047e018a00bd1630016005a012c23722f200f41a14015801600540028050802b000c019804301fa0332007c06b006a0014007818f0076007400a86250dba1b540128089131a0142012c0050a3e07f4028805f0b42159c6ee80a6801f003c03580050676005e0658050801f033403540058a2a003c0028d4d105e024c17885b900aa06bc07080b4800b02c40068005001600cc0228062801f003c28a84bb002e495412f40178a2a005c208842c802f002c0588005001a003c07680650106003428c8063017e00ca007c0b1000a14546a68d49001a0fb4005800f010616ac2e5928700f9003e28a909d0976145482a86ad046a02c4002800b1a4a02646a6800d0da235241f69051164e0224075802501ce16a401d800f0b9601a403e843f0e7600e400b404b83a60302022c23f0686015c56940318062020a01ec04501fa011a003c0a1000e00f40258ddd0075012e2b18050807b159402f40078ace157c05086dd002a158c2b2805f00b6021c02884b30016001c006908f0b0e0c841d940078abe016c2b18051014200cc36e8015000e40540448091046e148c3e48d230ba900de05e8a6f014200fa018c03b00e60d9a00ac01d002a08dc00192b50ba9005600580150065007e4978088803b004c00f800d0062017c0058033003a2c9c02840318016007c0068033047e2b4c1f683f1113a014200fc00300c5007600e80030165007611f8d5f00da0fc456940159abe00d2009c18f0007004c01e800d002a000c1c6870107160a5c1538339007616b4025855f0c52028c44981b503fa417423e84191aa1000e009801d003e000c2cb8892803f1b2c009801f05ee00740ec8f49002a35e41d486890d260bb4300803b010601cc813805e803b001400982f7006e07f4018801d1af21a2419c8f0c8097405c02f40378026157c0d88c890062007417b8d790d120cc419c815f024d00c60ea874900250076009855f0d2a0e3c153801d03ee4a0c64487fa803b1a5400982f71af10056009855f018a004c17b855f003a06cc01881f70402005405680ba8063157c1c6838b054a1a541bb80b9007d0076009855f013a025c00e80b9006202dc01b40318026157c17b809d003a025c0ec801501a204c200ec031007e029408d401580260bdc01e80150d96007c00680b914de3d240ec803b07d203246bc82ed0d12018402f86010a3201cc02540158026002c040401380a6004c02f805b007a003403080150142025400280bb00fe0bca00ac01300c2016c01d805f087e00f4006805f0e76001403f4013803a005437685650146007444980130b4a10141e182fd00b100f60468d9d007a1774039803b0b6221ac1e38221011d005600a86e100a5020600a80a30aca06d444981fd0b2e00fc21d8d2e80f302040208079053603e45a180d38a0e403a032c06523662ad2068c0a50175033e11b800b1d8e0fb48dc800d07e201a2066d05b00690136024833e8083019c0209139009900b60ed800b006600d4016905a819700cc07e8042805b002c17b920101da076c0168076818f45e402340c5812a00fa060c5370b0102f629b8456807f152c01f40bb8a9e00fa05cc575007d02de2bb803e815715f401f40a98afe00fa053c573007d0296264803e8143156401f40998aaa00fa04ac4c3007d00ae005802a80d7002c0194049864e0c94024406980d208fc035405380a6188c96882370016014c1c7832301230cf4019408f86720e3a029c311052e00ec01e805300190066314881b061e0062046d0e1010500360068c38800f0034003408b801a02e201cc00d007102260068958810700346214081801a299203fc00d045501f6006844a80f3003406d4077801a23c2039c00d1d7901c600685ee80db003456d406b801a285a034c00d14e9019e0068a2280cb00345224063801a2922030c00d1895017e0068bbe80bb00345ac405b801a3092028c00d17d9013e0068b28809b00345064049801a2b12023c00d166101160068994808700344f14041801a27c201dc00d189100de84980c8806b003458e4009801a0c6c5f6800b00663af400485b500a2003418d8ebd0c5a16d40058033061a0c6407680fd01f2278c4ac81fb029646948dc86dd0c4a06da004c00d001600cc5f6800901da03f407c89e3005e2562004c00d061a0022019c00d156d00c66ba803e801b00c408e800c8063026411b8077023100be03d8523260d00b603d8533041100a682d88fe804f226c8bc400d801a0452000c001191d00960008088804300042a3401f800246ba00ec0011ec9006e0008ec2802b00045f7400f80023002004c01d0685001e55b832716b1000e0178001800e00045cd80030a061b6c33c86d30d321a7436c867f00f613f44a5815b19ce335418083410011000e000801f0da61b6433080030002001c34d867d0cf21a6434e800f1cae01ec0ad8e0119ba0a042fc8066801f001c00a8287001d005600080071736059436d869b0da61a6434e86d91c0e019c0ad80a0801f001c2158001002a003c72f40158002001c5cd842b02ca007c34d86990d3a019c140815b019600b465e872119a1) (ReplayFast.packedGroup 5 0x4fc026801f0dae016406b858e801b0e2c02788d6800f004c00640018026001400e800b153a00040328507006e003c01d813f006a0494003400f80162a740328507156a002c1c8805d001a2a7405784a314ee18a404f812f1a5d003654e81e9005d0006002800d000204fc00e800b153a00dc007901b150d003e00c8038801b001409f8001002e00740058a9d024a003c283803b000f01347854001809a002c023801d00ce00dc002800b027e007c36a86cd001a01840028043001604fc082805f2536001c00080751b390036002800b17e2003400a84a100960b6c159804905b1012e00c838b0096235a023c01d00162a74023804d1e49011e002850700b6011a033c005153a04fc09280351e0a00ee0f481e5007501960028a86807f013412f805920a900de005801d006e27cc0178a5d156247440618a6712f2004c0c7403780162ad400ec00520b6004c57680d316050066002801f0dae025401f80ab0152013c05d801d1aaa0ce400c8036807f025400f86d7007d018e002800e804700046a840158046005202fc28100290116022801480a709f400a404985060052023c3b30079009600a8047004a007a023c0410092011c92a805100be011c01a86d700a5012e028804a80c31b5c08b874680bf010c27e84f900960252029c4a100b1005e029801680bb2d04017405b83d2141c01e400d801a35ea02cc00d24ad015e00689a080ab00345994053801a2352028c00d102d013e00687ec800727bc001404d8a42000a024d09b0005011e3718002808b1aec00140438d56000a020c6a9000500f60068b6a807700344b64039801a0e8a01ac00d042100ce00689108063003448b402f801a29b2016c00d11e900ae00688d0804b1af4001401f8882000a00ec00d1af1005e0068c60802b40fc00140138a3a000a007c0031976002c543914920b62bb2006d0fd000500260378a9c800f000c290820a800700140358003002a0172001c0170012000c02e93050012001c001830d001a0dbc0fd807b15120552006c08922720142004c00705ee004c19d800d0c92007400782371cc600ec0048089008201e40458031008e03e40674009803a003c11b803b1cc600343248013000e0dbc0fd807b052a0bd418c80090cae01c400f83271cb60e440d090f4803f2d0c251804e801f004c003800f0049007600e8035003e00960448f09018d007e00e8007001f0124868802e801b001c03087c700560094009806b001e019c0239179047e3c7c006400f80d6003c0308025000e03e400f40258016001c012802d001f002c0198061000e1f1c007804c805b0dbc03b402b805a001a012c03d0072))) (q (ReplayFast.packedGroup 3 0x18a405180130d96006c02281b3036a00940288d55004600640b18480801b000400588f311be39544a240098026002c00088f3000e00244a28921000a24b41f8800d250e2532006c909001a298c46f400d808216f4026809b003e1b5c36686d5007e1a4434a84c723ca008440d8053013a0b72004c00112ad001e000800b000e001403188f301fa0494014806301fa3dfc0098035248e416c2e2802d11fa079c78740079196000600580050002001c07c813f229200241c8805500260004076813f009a007c36b8059001900260028007000203e401e8013214a0022003c005000e019409f80012292004c54e850701da) (q (ReplayFast.packedGroup 2 0xfb44a689531d8e4a8c86180ff01e612d40428d5e801b23cc484800511be24b40139261121e063c4654009800200c2003c001001623cc0068033000e00ac11f8d5f0059001e000800d0012001c00588f3005a004482d400d801a00240038001001623cc007890f00ae0ba2007c005001a001c00485650016) (ReplayFast.packedGroup 1 0xc92a80130002255c00280010016001c004800d056a1fd449688f30b8224246ce90e1064a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38458 : (runProg 6 (evenMask 217) (s38458,get4 s38458 0) p38458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h46 h54 h58 h61 h63 h64 h69 h77 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s38458 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4082,(R (R Z7768 u28 28) u116 116),(R u1 Z3 1)⟩,⟨Z799,(R Z5219 u91 91),Z799,Z799⟩,⟨(R u100 Z1740 100),(R (R Z5831 u63 63) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2665 u99 99),(R Z6554 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4646 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5378 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1975,(R Z6022 u116 116),Z1975,Z1975⟩,⟨(R u121 Z2953 121),Z6780,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z461,(R Z4808 u91 91),Z461,Z461⟩,⟨(R u84 Z1209 84),(R Z5491 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6200,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3326,(R Z7059 u77 77),Z3326,Z3326⟩⟩,⟨⟨Z597,(R Z4956 u91 91),Z597,Z597⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5641,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2451 u127 127),(R Z6382 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3613,Z7464,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4246,(R Z7845 u104 104),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z5274,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5850,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u126 Z2812 126),(R Z6602 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z292,Z4698,Z292,Z292⟩,⟨(R Z1047 u23 23),(R Z5404 u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6064 u28 28),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3018,Z6852,Z3018,Z3018⟩⟩,⟨⟨Z487,(R (R Z4858 u63 63) u127 127),Z487,Z487⟩,⟨Z1232,(R Z5517 u117 117),Z1232,Z1232⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z6250 u77 77),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3384,(R Z7134 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5005,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1600 u91 91),(R (R Z5731 u63 63) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2503,(R Z6432 u104 104),Z2503,Z2503⟩,⟨Z3691,(R (R Z7590 u28 28) u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4331 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),(R Z5308 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1885,(R (R Z5867 u63 63) u127 127),Z1885,Z1885⟩,⟨(R Z2874 u117 117),(R Z6654 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4744,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5427 u91 91) u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),Z6118,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u116 116),Z6898,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z547,Z4891,Z547,Z547⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5569,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6298,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3443,(R (R Z7252 u28 28) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),Z5039,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1641,Z5763,Z1641,Z1641⟩,⟨Z2560,(R Z6476 u104 104),Z2560,Z2560⟩,⟨Z3800,(R Z7653 u99 99),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4466 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z5334,Z909,Z909⟩,⟨Z1931,Z5980,Z1931,Z1931⟩,⟨(R Z2926 u116 116),(R Z6712 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4784 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R Z5466 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,Z6160,Z2180,Z2180⟩,⟨(R u126 Z3301 126),(R Z6977 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z577,Z4930,Z577,Z577⟩,⟨(R (R Z1364 u28 28) u155 155),Z5611,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2391 126),Z6340,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z7416 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z768,(R (R Z5055 u63 63) u127 127),Z768,Z768⟩,⟨(R u65 Z1692 65),(R (R Z5782 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R Z6516 u104 104),Z2619,Z2619⟩,⟨Z4006,(R Z7735 u28 28),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4115,Z7783,(R u1 Z7 1)⟩,⟨Z803,Z5224,Z803,Z803⟩,⟨Z1746,Z5835,Z1746,Z1746⟩,⟨Z2677,(R Z6566 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z267,Z4663,Z267,Z267⟩,⟨(R u84 Z1013 84),Z5390,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),Z6032,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6789,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z472,(R (R (R Z4812 u63 63) u91 91) u127 127),Z472,Z472⟩,⟨(R u84 Z1215 84),(R Z5496 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2258,(R Z6208 u99 99),Z2258,Z2258⟩,⟨Z3352,(R Z7077 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z609,(R (R Z4962 u91 91) u117 117),Z609,Z609⟩,⟨(R Z1495 u94 94),(R (R Z5646 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2463,(R Z6396 u116 116),Z2463,Z2463⟩,⟨Z3641,(R Z7491 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4274,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z5290,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),Z5854,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2818 126),Z6620,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4711 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1060,Z5409,Z1060,Z1060⟩,⟨(R (R Z2053 u8 8) u36 36),Z6080,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u121 Z3046 121),Z6886,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z491,Z4865,Z491,Z491⟩,⟨(R u57 Z1245 57),Z5540,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2281,(R Z6260 u77 77),Z2281,Z2281⟩,⟨Z3390,(R Z7173 u77 77),Z3390,Z3390⟩⟩,⟨⟨Z689,(R (R Z5011 u63 63) u127 127),Z689,Z689⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5739 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2507,(R Z6442 u116 116),Z2507,Z2507⟩,⟨Z3725,(R Z7594 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4358 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z894 84),(R (R Z5312 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1898,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1898,Z1898⟩,⟨Z2878,(R Z6668 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4749,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1105,(R Z5436 u91 91),Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z6128,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6920 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z553,Z4895,Z553,Z553⟩,⟨Z1328,(R Z5577 u117 117),Z1328,Z1328⟩,⟨Z2342,Z6308,Z2342,Z2342⟩,⟨Z3449,(R (R Z7297 u28 28) u77 77),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z722 7),(R Z5043 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,Z5769,Z1652,Z1652⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6488 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3824,Z7675,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4551 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z938 u20 20) u23 23),Z5344,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5990 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6719,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4793,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z5470 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z6168,Z2187,Z2187⟩,⟨(R u126 Z3305 126),(R Z6992 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z583,(R (R Z4936 u63 63) u127 127),Z583,Z583⟩,⟨(R u84 Z1434 84),Z5615,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2403,Z6348,Z2403,Z2403⟩,⟨Z3517,(R Z7444 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z777,Z5200,Z777,Z777⟩,⟨(R u65 Z1704 65),Z5786,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,(R Z6526 u116 116),Z2626,Z2626⟩,⟨Z4026,(R (R Z7739 u28 28) u116 116),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4214,Z7812,(R u1 Z14 1)⟩,⟨Z807,(R Z5243 u117 117),Z807,Z807⟩,⟨(R u100 Z1752 100),(R Z5839 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2732,Z6580,Z2732,Z2732⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4671 u63 63) u127 127),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5396 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6046,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z478,Z4832,Z478,Z478⟩,⟨(R u84 Z1221 84),(R Z5500 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6224,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3359,(R Z7085 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z621,Z4968,Z621,Z621⟩,⟨Z1553,Z5650,Z1553,Z1553⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6408,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3647,(R Z7522 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z4303,Z35,Z35⟩,⟨(R u65 Z854 65),(R (R Z5297 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R Z5858 u117 117),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,⟨Z2828,(R (R Z6634 u99 99) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z315 7),Z4722,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5414 u63 63) u117 117) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨Z3079,Z6890,Z3079,Z3079⟩⟩,⟨⟨Z514,(R (R Z4882 u63 63) u127 127),Z514,Z514⟩,⟨(R u121 Z1268 121),Z5549,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2285 100),(R (R Z6276 u77 77) u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3417,Z7193,Z3417,Z3417⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R Z5017 u117 117),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5744,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),Z6450,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3752,(R Z7603 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4367 u63 63) u91 91) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),(R Z5320 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1919 u69 69),Z5960,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2897,(R (R Z6684 u104 104) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z365 71),Z4771,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1118,(R Z5454 u91 91),Z1118,Z1118⟩,⟨Z2145,Z6138,Z2145,Z2145⟩,⟨(R u126 Z3198 126),(R Z6926 u77 77),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z561,(R Z4899 u117 117),Z561,Z561⟩,⟨(R Z1339 u94 94),(R Z5582 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2347 u77 77),Z6316,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3472,(R Z7337 u77 77),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z739 71),(R Z5047 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1656 u94 94),Z5774,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2605,Z6498,Z2605,Z2605⟩,⟨Z3967,(R Z7693 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z4575 u117 117),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u84 Z947 84),Z5367,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1959,Z5998,Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6733,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z446,Z4797,Z446,Z446⟩,⟨(R u71 Z1175 71),(R Z5483 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2225 107),Z6180,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3318,(R Z7002 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z587,Z4946,Z587,Z587⟩,⟨(R u84 Z1438 84),Z5630,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6356,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3545,(R (R Z7448 u28 28) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z783 u8 8),Z5206,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1729,(R Z5819 u117 117),Z1729,Z1729⟩,⟨(R Z2635 u179 179),(R Z6534 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4042,(R (R Z7753 u28 28) u99 99),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4227,(R (R Z7832 u99 99) u116 116),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5267 u63 63) u127 127),Z811,Z811⟩,⟨Z1756,(R Z5843 u117 117),Z1756,Z1756⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6594 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z288,Z4683,Z288,Z288⟩,⟨Z1030,Z5400,Z1030,Z1030⟩,⟨(R u7 Z1997 7),Z6056,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6843 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z483,Z4849,Z483,Z483⟩,⟨(R u84 Z1225 84),(R Z5506 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2272 107),(R Z6236 u77 77),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3376,(R (R Z7130 u28 28) u99 99),Z3376,Z3376⟩⟩,⟨⟨Z654,Z4983,Z654,Z654⟩,⟨(R (R Z1578 u23 23) u63 63),Z5712,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2493,(R Z6422 u99 99),Z2493,Z2493⟩,⟨Z3666,(R Z7568 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4311 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,(R (R Z5302 u63 63) u127 127),Z869,Z869⟩,⟨Z1871,(R (R Z5862 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2857,(R (R Z6646 u99 99) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4731 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,(R Z5420 u91 91),Z1079,Z1079⟩,⟨(R u57 Z2102 57),Z6110,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6894 u99 99),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z526 107),Z4887,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1280 121),Z5563,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2308,(R (R Z6288 u77 77) u116 116),Z2308,Z2308⟩,⟨Z3425,(R Z7217 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z5032 u117 117),Z705,Z705⟩,⟨Z1637,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z6464,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3793,(R Z7648 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4431,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),(R Z5324 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5972,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z6702 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z387,(R Z4780 u117 117),Z387,Z387⟩,⟨(R Z1126 u94 94),(R Z5461 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6150 u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3204 126),Z6937,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z573,(R (R Z4903 u63 63) u127 127),Z573,Z573⟩,⟨Z1358,(R (R Z5586 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2384 126),(R Z6324 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3491,(R Z7362 u77 77),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z751 71),(R Z5051 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R (R Z5778 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z6508 u99 99),Z2611,Z2611⟩,⟨Z3986,(R (R Z7725 u104 104) u116 116),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4587 u63 63) u127 127),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z998 84),Z5374,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1971 u104 104),Z6008,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2949 121),(R Z6754 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z456,(R Z4803 u91 91),Z456,Z456⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z5487 u63 63) u91 91) u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6192,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3322,(R Z7036 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z592,(R (R Z4951 u63 63) u127 127),Z592,Z592⟩,⟨Z1459,Z5636,Z1459,Z1459⟩,⟨(R u107 Z2432 107),(R Z6364 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3550,(R Z7456 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z795,(R Z5214 u91 91),Z795,Z795⟩,⟨(R Z1735 u36 36),Z5825,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2661 u116 116),(R (R Z6544 u28 28) u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4054,(R (R (R Z7761 u28 28) u104 104) u116 116),Z4054,Z4054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4091,(R Z7769 u99 99),(R u1 Z4 1)⟩,⟨Z800,(R Z5220 u91 91),Z800,Z800⟩,⟨(R u100 Z1741 100),(R Z5832 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2667,(R Z6556 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4647 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),Z5379,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1976 u104 104),(R Z6024 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2954 121),(R Z6783 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z462,(R (R Z4809 u91 91) u117 117),Z462,Z462⟩,⟨Z1210,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1210,Z1210⟩,⟨Z2242,Z6202,Z2242,Z2242⟩,⟨Z3327,(R Z7072 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z598,(R Z4959 u91 91),Z598,Z598⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5642 u63 63) u127 127),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2454,Z6386,Z2454,Z2454⟩,⟨Z3632,Z7465,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4251 u63 63) u127 127),(R (R Z7848 u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),Z5275,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1788 u36 36),(R (R Z5851 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2813 126),(R Z6604 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z293,Z4702,Z293,Z293⟩,⟨(R Z1049 u23 23),Z5405,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2044,Z6068,Z2044,Z2044⟩,⟨(R u57 Z3020 57),(R Z6883 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z488,Z4861,Z488,Z488⟩,⟨Z1235,Z5518,Z1235,Z1235⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z6252 u77 77),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3385,(R (R Z7135 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5006,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5734 u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2504 u104 104),Z6434,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3692,(R Z7591 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4343 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1888,(R (R Z5868 u63 63) u127 127),Z1888,Z1888⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6656 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4745,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5428 u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6120,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3120,(R Z6899 u116 116),Z3120,Z3120⟩⟩,⟨⟨Z548,Z4892,Z548,Z548⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5571 u63 63) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6300,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3445,(R Z7253 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),Z5040,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R Z5764 u117 117),Z1642,Z1642⟩,⟨Z2564,Z6478,Z2564,Z2564⟩,⟨Z3820,Z7656,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4467 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z910,(R Z5336 u117 117),Z910,Z910⟩,⟨Z1937,Z5984,Z1937,Z1937⟩,⟨(R (R Z2927 u104 104) u116 116),Z6713,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4788,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R Z5467 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,(R Z6162 u116 116),Z2183,Z2183⟩,⟨(R u126 Z3302 126),Z6978,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z578,Z4931,Z578,Z578⟩,⟨(R (R Z1365 u28 28) u155 155),Z5612,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u126 Z2393 126),(R Z6342 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,Z7419,Z3503,Z3503⟩⟩,⟨⟨Z770,(R (R Z5056 u63 63) u127 127),Z770,Z770⟩,⟨(R u65 Z1694 65),(R Z5783 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z6518,Z2620,Z2620⟩,⟨Z4010,(R (R Z7736 u28 28) u104 104),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4119 u63 63) u127 127),(R Z7787 u104 104),(R u1 Z11 1)⟩,⟨Z804,Z5227,Z804,Z804⟩,⟨(R u100 Z1749 100),(R (R Z5836 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6568 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R Z268 u8 8),Z4667,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1017 84),Z5391,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),Z6036,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),(R Z6791 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z473,Z4823,Z473,Z473⟩,⟨Z1217,(R Z5497 u91 91),Z1217,Z1217⟩,⟨Z2261,Z6210,Z2261,Z2261⟩,⟨Z3353,Z7078,Z3353,Z3353⟩⟩,⟨⟨Z615,(R Z4963 u91 91),Z615,Z615⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z5647 u117 117),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2472,Z6400,Z2472,Z2472⟩,⟨Z3642,Z7492,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4286,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R (R Z5291 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1859 100),Z5855,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2821 u117 117),(R Z6622 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4714 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1070 u69 69),Z5410,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2054 u8 8),(R Z6082 u104 104),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6887,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z492,Z4866,Z492,Z492⟩,⟨(R u57 Z1248 57),(R (R Z5541 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2282 100),(R Z6264 u77 77),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3412,(R Z7179 u77 77),Z3412,Z3412⟩⟩,⟨⟨Z691,Z5014,Z691,Z691⟩,⟨(R (R Z1605 u91 91) u127 127),Z5740,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6444 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3727,(R (R Z7595 u28 28) u116 116),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4362 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z895,(R Z5314 u91 91),Z895,Z895⟩,⟨Z1902,(R (R Z5872 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2884,Z6672,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4750 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1106,(R Z5437 u91 91),Z1106,Z1106⟩,⟨(R u121 Z2128 121),(R Z6130 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6922 u28 28) u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z555,Z4896,Z555,Z555⟩,⟨(R Z1336 u94 94),Z5578,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2344 u77 77),(R Z6310 u28 28),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3469,(R Z7298 u77 77),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),Z5044,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1653 u94 94),(R Z5770 u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6492,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3854,(R (R Z7680 u104 104) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4559,Z141,Z141⟩,⟨(R (R Z940 u20 20) u23 23),Z5350,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5992 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2939 57),Z6720,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z436 u77 77),Z4794,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u71 Z1171 71),(R Z5471 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,(R Z6172 u77 77),Z2188,Z2188⟩,⟨(R u126 Z3306 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z584,(R Z4937 u91 91),Z584,Z584⟩,⟨(R u84 Z1435 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2423 u43 43),Z6350,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3519,(R Z7445 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z779 u8 8),Z5201,(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R Z1706 u99 99),(R (R Z5787 u63 63) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2630,(R Z6528 u116 116),Z2630,Z2630⟩,⟨Z4030,(R Z7740 u28 28),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4215,(R Z7817 u116 116),(R u1 Z15 1)⟩,⟨Z808,(R (R Z5246 u63 63) u127 127),Z808,Z808⟩,⟨(R u100 Z1753 100),Z5840,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2735,(R Z6584 u104 104),Z2735,Z2735⟩⟩,⟨⟨Z285,Z4674,Z285,Z285⟩,⟨(R (R u84 Z1021 84) u116 116),Z5397,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6048,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6818,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z479,Z4835,Z479,Z479⟩,⟨Z1222,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1222,Z1222⟩,⟨(R u107 Z2269 107),(R Z6226 u116 116),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z625,Z4971,Z625,Z625⟩,⟨Z1554,(R (R Z5651 u63 63) u127 127),Z1554,Z1554⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6410 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3649,(R (R Z7529 u28 28) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z5298,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨Z2831,(R (R Z6636 u99 99) u104 104),Z2831,Z2831⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R Z4725 u63 63) u127 127),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5415,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u57 Z2089 57),Z6102,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6891 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z515 u43 43),Z4883,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1270 121),(R (R Z5550 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2286 100),(R Z6280 u77 77),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3418,(R Z7195 u99 99),Z3418,Z3418⟩⟩,⟨⟨(R (R Z702 u77 77) u94 94),Z5018,(R (R Z702 u77 77) u94 94),(R (R Z702 u77 77) u94 94)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5745,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2524 57),Z6452,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3754,(R Z7641 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4414,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R Z5321 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5962,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z6686 u104 104),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z366 71),Z4774,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1121,(R Z5458 u91 91),Z1121,Z1121⟩,⟨Z2151,Z6140,Z2151,Z2151⟩,⟨(R u126 Z3200 126),(R (R Z6927 u77 77) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z564,(R (R (R Z4900 u63 63) u117 117) u127 127),Z564,Z564⟩,⟨(R Z1340 u94 94),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2377 126),Z6318,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3475,(R (R Z7353 u28 28) u77 77),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z740 71),Z5048,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1658 u94 94),(R Z5775 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2607 u116 116),Z6500,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3974,(R Z7696 u28 28),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z4582,(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R Z5369 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1960,(R Z6002 u99 99),Z1960,Z1960⟩,⟨(R u57 Z2946 57),(R Z6738 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z450,(R (R Z4798 u63 63) u127 127),Z450,Z450⟩,⟨Z1177,(R (R Z5484 u91 91) u117 117),Z1177,Z1177⟩,⟨(R u107 Z2228 107),Z6184,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3319,Z7003,Z3319,Z3319⟩⟩,⟨⟨Z588,(R Z4948 u117 117),Z588,Z588⟩,⟨(R u84 Z1440 84),(R (R Z5631 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2428 107),Z6358,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3546,(R Z7449 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z785,(R (R Z5207 u63 63) u127 127),Z785,Z785⟩,⟨Z1730,(R (R Z5822 u63 63) u127 127),Z1730,Z1730⟩,⟨Z2652,(R Z6536 u28 28),Z2652,Z2652⟩,⟨Z4043,(R (R Z7757 u28 28) u116 116),Z4043,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4234,(R Z7834 u104 104),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z5270,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5844,Z1757,Z1757⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6596 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z289,Z4686,Z289,Z289⟩,⟨Z1032,Z5401,Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z6058,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6844 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z484,Z4853,Z484,Z484⟩,⟨(R u84 Z1226 84),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z6240 u77 77),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3378,(R Z7131 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z657,Z4985,Z657,Z657⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z5713 u117 117),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2499,(R Z6424 u99 99),Z2499,Z2499⟩,⟨Z3670,(R Z7578 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4326 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,Z5305,Z873,Z873⟩,⟨Z1876,(R Z5863 u117 117),Z1876,Z1876⟩,⟨Z2858,(R (R Z6648 u99 99) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z322 71),Z4734,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R Z5423 u91 91),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6112,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3104,Z6895,Z3104,Z3104⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4888 u63 63) u127 127),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1288,Z5564,Z1288,Z1288⟩,⟨Z2310,(R Z6292 u77 77),Z2310,Z2310⟩,⟨Z3427,(R Z7225 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),Z5036,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,Z5750,Z1638,Z1638⟩,⟨(R u121 Z2547 121),(R Z6468 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3794,(R (R Z7650 u28 28) u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z88,Z4441,Z88,Z88⟩,⟨(R u84 Z906 84),(R Z5325 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨Z2908,(R Z6704 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),Z4781,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1127 u94 94),(R Z5462 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6152 u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3205 126),(R Z6957 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z574,Z4921,Z574,Z574⟩,⟨Z1359,Z5601,Z1359,Z1359⟩,⟨(R u126 Z2386 126),Z6328,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3495,(R Z7401 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z754 u77 77),(R Z5052 u117 117),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u1 Z1668 1),(R Z5779 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2612 u116 116),Z6510,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z3990 u91 91),(R Z7728 u116 116),(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4634 u117 117),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z999 84),Z5375,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1972 u104 104),(R Z6010 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2950 121),Z6755,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z457,(R Z4805 u91 91),Z457,Z457⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5488 u91 91),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u107 Z2238 107),(R Z6194 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3323,Z7038,Z3323,Z3323⟩⟩,⟨⟨Z593,(R Z4952 u91 91),Z593,Z593⟩,⟨Z1461,(R (R Z5637 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u107 Z2434 107),Z6368,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3551,Z7457,Z3551,Z3551⟩⟩,⟨⟨Z796,(R Z5216 u91 91),Z796,Z796⟩,⟨(R Z1736 u36 36),(R (R Z5827 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6548 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z4058,(R (R Z7762 u28 28) u104 104),Z4058,Z4058⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4107 u117 117),(R Z7776 u99 99),(R u1 Z5 1)⟩,⟨Z801,(R (R (R Z5221 u63 63) u91 91) u127 127),Z801,Z801⟩,⟨Z1743,(R Z5833 u117 117),Z1743,Z1743⟩,⟨Z2668,(R Z6560 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z247,Z4651,Z247,Z247⟩,⟨(R u84 Z1008 84),Z5380,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,Z6028,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6784,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z467,(R Z4810 u91 91),Z467,Z467⟩,⟨Z1212,(R Z5494 u91 91),Z1212,Z1212⟩,⟨Z2254,Z6204,Z2254,Z2254⟩,⟨Z3328,Z7073,Z3328,Z3328⟩⟩,⟨⟨Z605,(R Z4960 u91 91),Z605,Z605⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5643 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2459,Z6392,Z2459,Z2459⟩,⟨Z3633,(R Z7470 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4254 u91 91),(R Z7851 u116 116),(R u65 Z26 65)⟩,⟨(R Z833 u145 145),(R (R Z5276 u63 63) u127 127),(R Z833 u145 145),(R Z833 u145 145)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z5852 u63 63) u127 127),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u126 Z2815 126),(R Z6610 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4706 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1051,Z5406,Z1051,Z1051⟩,⟨(R Z2051 u36 36),Z6072,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u57 Z3022 57),Z6884,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z489,Z4862,Z489,Z489⟩,⟨(R u57 Z1239 57),(R (R Z5520 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2278 107),(R (R Z6256 u28 28) u77 77),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3386,Z7141,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5007,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5737 u63 63) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2505 u104 104),Z6436,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3694,(R (R Z7592 u28 28) u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4346 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z5310,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1893,(R Z5869 u117 117),Z1893,Z1893⟩,⟨(R Z2876 u127 127),Z6664,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4746,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5429 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6124,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3121 u116 116),Z6900,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z550,(R (R Z4893 u63 63) u127 127),Z550,Z550⟩,⟨Z1316,Z5575,Z1316,Z1316⟩,⟨Z2323,Z6304,Z2323,Z2323⟩,⟨Z3446,(R (R Z7255 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5041 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,(R (R Z5767 u63 63) u127 127),Z1649,Z1649⟩,⟨Z2576,Z6484,Z2576,Z2576⟩,⟨Z3822,Z7659,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z5338,Z915,Z915⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5986,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2928 u104 104),Z6717,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z422 65),Z4791,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R Z5468 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,(R Z6164 u116 116),Z2185,Z2185⟩,⟨(R u126 Z3303 126),(R Z6980 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z581,(R Z4933 u117 117),Z581,Z581⟩,⟨(R u84 Z1431 84),(R Z5613 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2394 126),(R Z6344 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3505,Z7428,Z3505,Z3505⟩⟩,⟨⟨Z771,(R Z5193 u91 91),Z771,Z771⟩,⟨(R u65 Z1695 65),(R Z5784 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z6522,Z2623,Z2623⟩,⟨Z4022,(R Z7737 u28 28),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4190,(R Z7796 u116 116),(R u1 Z12 1)⟩,⟨Z805,Z5233,Z805,Z805⟩,⟨(R u100 Z1750 100),(R (R Z5837 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6572,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4669 u63 63) u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5393 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6040 u77 77),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6794,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z476,Z4824,Z476,Z476⟩,⟨(R u84 Z1219 84),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6212,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3355,Z7079,Z3355,Z3355⟩⟩,⟨⟨Z618,(R Z4964 u91 91),Z618,Z618⟩,⟨(R (R Z1497 u77 77) u94 94),(R Z5648 u117 117),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6404,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3644,(R Z7510 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4290,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5294 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R Z5856 u63 63) u127 127),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨Z2825,Z6628,Z2825,Z2825⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5411 u63 63) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R Z2055 u8 8) u36 36),Z6092,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6888,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z493,(R (R Z4867 u63 63) u127 127),Z493,Z493⟩,⟨(R u57 Z1253 57),Z5546,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u100 Z2283 100),(R (R Z6268 u77 77) u99 99),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3413,Z7189,Z3413,Z3413⟩⟩,⟨⟨Z693,Z5015,Z693,Z693⟩,⟨Z1606,Z5741,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z6446,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3729,(R Z7596 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4365 u63 63) u91 91) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R Z5316 u91 91),Z897,Z897⟩,⟨Z1908,Z5956,Z1908,Z1908⟩,⟨Z2885,(R Z6680 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z362 71),Z4768,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,(R Z5438 u91 91),Z1108,Z1108⟩,⟨Z2136,(R Z6132 u28 28),Z2136,Z2136⟩,⟨(R u126 Z3195 126),(R Z6923 u77 77),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z557,(R (R Z4897 u63 63) u127 127),Z557,Z557⟩,⟨(R Z1337 u94 94),(R (R Z5580 u63 63) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2345 u77 77),(R Z6312 u28 28),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3470,(R (R Z7322 u28 28) u77 77),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),Z5045,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u94 94),Z5771,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6494 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3866,(R Z7687 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4561,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z5351 u63 63) u127 127),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1956,Z5994,Z1956,Z1956⟩,⟨(R u57 Z2940 57),(R Z6721 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R Z4795 u117 117),Z440,Z440⟩,⟨(R u71 Z1172 71),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2221 107),Z6174,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3315 u127 127),(R Z7000 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z585,Z4939,Z585,Z585⟩,⟨Z1436,Z5625,Z1436,Z1436⟩,⟨(R Z2425 u63 63),Z6352,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3521,(R (R Z7446 u28 28) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R Z780 u8 8),Z5202,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1712,(R (R Z5788 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2631,Z6530,Z2631,Z2631⟩,⟨(R Z4034 u117 117),(R (R Z7743 u28 28) u104 104),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4223,(R (R Z7818 u99 99) u104 104),(R u1 Z16 1)⟩,⟨Z809,(R Z5264 u117 117),Z809,Z809⟩,⟨(R u100 Z1754 100),Z5841,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2738,Z6586,Z2738,Z2738⟩⟩,⟨⟨Z286,(R Z4679 u117 117),Z286,Z286⟩,⟨(R (R u84 Z1022 84) u116 116),Z5398,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),Z6052,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z6839 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z481,Z4836,Z481,Z481⟩,⟨Z1223,(R (R Z5504 u91 91) u117 117),Z1223,Z1223⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6230,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3373,(R Z7118 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z652,Z4977,Z652,Z652⟩,⟨(R Z1574 u23 23),(R (R Z5652 u63 63) u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2487,(R Z6412 u28 28),Z2487,Z2487⟩,⟨Z3651,(R Z7532 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4307,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R Z5299 u117 117),Z859,Z859⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),Z5860,(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,⟨(R (R Z2849 u23 23) u63 63),(R Z6638 u99 99),(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4727 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,(R (R Z5416 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2091 57),Z6104,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6892,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z519 u43 43),Z4884,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1271 121),Z5559,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2287,(R Z6284 u77 77),Z2287,Z2287⟩,⟨Z3420,Z7198,Z3420,Z3420⟩⟩,⟨⟨(R (R Z703 u77 77) u94 94),Z5019,(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z5746 u63 63) u127 127),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R Z6456 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,(R Z7643 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4418 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),(R Z5322 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5964,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6688 u104 104),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z368 71),Z4776,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),(R Z5459 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6142 u99 99),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3201 126),(R Z6931 u77 77),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4901,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨Z1352,Z5584,Z1352,Z1352⟩,⟨(R u126 Z2380 126),Z6320,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,(R (R (R Z7357 u28 28) u77 77) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z748 71),Z5049,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5776,Z1659,Z1659⟩,⟨(R Z2608 u116 116),Z6502,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3982,Z7701,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4583,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z969 u91 91),Z5371,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1968,(R Z6004 u99 99),Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z6744,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z452,(R Z4800 u91 91),Z452,Z452⟩,⟨Z1182,(R Z5485 u91 91),Z1182,Z1182⟩,⟨(R u107 Z2234 107),Z6188,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3320,Z7005,Z3320,Z3320⟩⟩,⟨⟨Z589,Z4949,Z589,Z589⟩,⟨(R Z1443 u91 91),Z5632,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2429,Z6360,Z2429,Z2429⟩,⟨Z3547,(R (R Z7451 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z787,(R Z5211 u91 91),Z787,Z787⟩,⟨Z1731,Z5823,Z1731,Z1731⟩,⟨Z2657,(R Z6538 u28 28),Z2657,Z2657⟩,⟨(R (R Z4045 u63 63) u127 127),(R Z7758 u28 28),(R (R Z4045 u63 63) u127 127),(R (R Z4045 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4239 u117 117),(R Z7842 u116 116),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z5272,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R (R Z5846 u63 63) u127 127),Z1758,Z1758⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6598,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z290,(R (R Z4690 u63 63) u127 127),Z290,Z290⟩,⟨(R Z1044 u23 23),(R (R Z5402 u63 63) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2019 71),Z6060,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6846 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z485,Z4854,Z485,Z485⟩,⟨(R u84 Z1227 84),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2274 107),(R Z6244 u77 77),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3380,(R (R Z7132 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z663,Z4989,Z663,Z663⟩,⟨Z1581,(R (R Z5716 u63 63) u127 127),Z1581,Z1581⟩,⟨(R Z2501 u104 104),Z6428,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3689,(R Z7588 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4329 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z881,(R (R Z5306 u63 63) u127 127),Z881,Z881⟩,⟨Z1877,(R Z5864 u117 117),Z1877,Z1877⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6650 u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4736 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,(R Z5425 u91 91),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6114,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3116,(R Z6896 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R Z540 u91 91),Z4889,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5565 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2313,Z6294,Z2313,Z2313⟩,⟨Z3428,(R Z7248 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),Z5037,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1639,(R (R Z5751 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u121 Z2548 121),Z6472,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3795,(R Z7651 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,(R (R (R Z5326 u63 63) u91 91) u127 127),Z907,Z907⟩,⟨Z1925,Z5976,Z1925,Z1925⟩,⟨Z2913,Z6708,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z392 1),Z4782,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1128 u94 94),(R (R (R Z5463 u63 63) u91 91) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,Z6154,Z2171,Z2171⟩,⟨(R u126 Z3207 126),(R Z6961 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z575,(R Z4922 u91 91),Z575,Z575⟩,⟨Z1360,Z5606,Z1360,Z1360⟩,⟨(R u126 Z2388 126),(R Z6330 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3498,(R Z7409 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z758,(R (R (R Z5053 u63 63) u117 117) u127 127),Z758,Z758⟩,⟨(R u1 Z1672 1),Z5780,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6512,Z2613,Z2613⟩,⟨Z3997,Z7729,Z3997,Z3997⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4635 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),Z5376,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1973 u104 104),(R Z6012 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2951 121),Z6760,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z459,(R Z4806 u91 91),Z459,Z459⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5489 u91 91),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6196 u28 28),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3324,(R Z7043 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z594,(R Z4953 u91 91),Z594,Z594⟩,⟨Z1464,(R Z5639 u117 117),Z1464,Z1464⟩,⟨(R u107 Z2438 107),(R Z6376 u99 99),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3609,(R Z7459 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z797,(R Z5217 u91 91),Z797,Z797⟩,⟨(R Z1738 u36 36),(R Z5828 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z6550 u28 28) u104 104),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z4059,(R (R Z7764 u28 28) u116 116),Z4059,Z4059⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4114,(R (R Z7780 u99 99) u116 116),(R u1 Z6 1)⟩,⟨Z802,Z5222,Z802,Z802⟩,⟨Z1744,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1744,Z1744⟩,⟨Z2671,(R (R Z6562 u28 28) u116 116),Z2671,Z2671⟩⟩,⟨⟨Z265,(R Z4659 u117 117),Z265,Z265⟩,⟨(R u84 Z1010 84),(R (R Z5381 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1981 7),Z6030,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z6786 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z470,(R Z4811 u91 91),Z470,Z470⟩,⟨(R u84 Z1213 84),(R (R Z5495 u91 91) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2255,(R Z6206 u99 99),Z2255,Z2255⟩,⟨Z3351,(R Z7075 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z606,(R Z4961 u91 91),Z606,Z606⟩,⟨Z1484,Z5644,Z1484,Z1484⟩,⟨Z2461,(R Z6394 u116 116),Z2461,Z2461⟩,⟨Z3635,Z7483,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4263,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z5288 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5853 u117 117),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u126 Z2816 126),(R Z6612 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4707 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1054,(R (R Z5407 u63 63) u127 127),Z1054,Z1054⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z6076 u99 99),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u57 Z3033 57),(R Z6885 u77 77),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z490,Z4863,Z490,Z490⟩,⟨(R u57 Z1242 57),Z5534,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2279 100),(R Z6258 u77 77),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3388,(R Z7164 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5008 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1603 u127 127),Z5738,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2506 u104 104),Z6440,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3696,(R Z7593 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4350 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),(R (R Z5311 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1897,Z1897⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6666 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4748,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,(R (R (R Z5430 u63 63) u91 91) u127 127),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6126,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3123 u116 116),(R Z6919 u77 77),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z551,(R Z4894 u117 117),Z551,Z551⟩,⟨Z1322,(R (R Z5576 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2326,Z6306,Z2326,Z2326⟩,⟨Z3447,Z7261,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),Z5042,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,Z5768,Z1650,Z1650⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6486 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3823,(R Z7673 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4546,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R (R Z5339 u63 63) u127 127),Z917,Z917⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5988,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6718,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4792,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R (R Z5469 u91 91) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,Z6166,Z2186,Z2186⟩,⟨(R u126 Z3304 126),(R Z6990 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z582,Z4935,Z582,Z582⟩,⟨Z1432,Z5614,Z1432,Z1432⟩,⟨Z2401,Z6346,Z2401,Z2401⟩,⟨Z3506,Z7435,Z3506,Z3506⟩⟩,⟨⟨Z774,Z5198,Z774,Z774⟩,⟨(R u65 Z1703 65),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,Z6524,Z2625,Z2625⟩,⟨Z4023,(R Z7738 u28 28),Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4191,(R Z7809 u104 104),(R u1 Z13 1)⟩,⟨Z806,(R (R Z5234 u63 63) u127 127),Z806,Z806⟩,⟨(R u100 Z1751 100),Z5838,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2731,(R Z6576 u99 99),Z2731,Z2731⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4670 u63 63) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5395,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6044,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z6795,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z477,(R (R Z4825 u63 63) u127 127),Z477,Z477⟩,⟨(R u84 Z1220 84),(R (R Z5499 u91 91) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6216 u104 104),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3357,(R Z7080 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z620,(R (R (R Z4965 u63 63) u91 91) u127 127),Z620,Z620⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6406,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3645,(R Z7520 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4294,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z849 65),Z5296,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),(R Z5857 u117 117),(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨Z2826,(R Z6632 u99 99),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5413 u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z6094 u116 116),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z3071,Z6889,Z3071,Z3071⟩⟩,⟨⟨Z499,(R Z4879 u117 117),Z499,Z499⟩,⟨(R u57 Z1254 57),Z5548,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2284,(R Z6272 u77 77),Z2284,Z2284⟩,⟨Z3415,(R Z7192 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z699 u77 77) u94 94),Z5016,(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨Z1614,(R (R Z5742 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u57 Z2516 57),Z6448,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3732,Z7597,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4366 u63 63) u91 91) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z899,(R Z5319 u91 91),Z899,Z899⟩,⟨(R Z1918 u117 117),Z5958,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2888,(R (R Z6682 u104 104) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),(R Z4769 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1114,Z1114⟩,⟨Z2140,Z6136,Z2140,Z2140⟩,⟨(R u126 Z3197 126),(R (R Z6925 u77 77) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z559,(R Z4898 u117 117),Z559,Z559⟩,⟨Z1338,(R Z5581 u117 117),Z1338,Z1338⟩,⟨(R Z2346 u77 77),Z6314,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3471,(R (R Z7336 u77 77) u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5046 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1655 u94 94),(R (R Z5773 u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2596,(R Z6496 u28 28),Z2596,Z2596⟩,⟨Z3868,(R (R Z7692 u28 28) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4563,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z943 u23 23),Z5366,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1957,Z5996,Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z6731,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z443,Z4796,Z443,Z443⟩,⟨(R u71 Z1174 71),(R Z5482 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2222 107),Z6176,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3317,Z7001,Z3317,Z3317⟩⟩,⟨⟨Z586,Z4945,Z586,Z586⟩,⟨(R u84 Z1437 84),(R Z5628 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6354,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3524,(R Z7447 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z782 u8 8),(R Z5204 u117 117),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1718,Z5817,Z1718,Z1718⟩,⟨Z2632,Z6532,Z2632,Z2632⟩,⟨Z4038,(R (R (R Z7749 u28 28) u99 99) u104 104),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4226,(R Z7820 u99 99),(R u1 Z17 1)⟩,⟨Z810,Z5266,Z810,Z810⟩,⟨Z1755,(R (R Z5842 u63 63) u127 127),Z1755,Z1755⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6592,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z287,Z4682,Z287,Z287⟩,⟨Z1023,(R Z5399 u117 117),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6054,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),(R (R Z6841 u28 28) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z482,(R (R Z4837 u63 63) u127 127),Z482,Z482⟩,⟨Z1224,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1224,Z1224⟩,⟨(R u107 Z2271 107),Z6232,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3375,(R Z7128 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z653,(R (R Z4978 u63 63) u127 127),Z653,Z653⟩,⟨(R (R Z1577 u23 23) u63 63),Z5710,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2490,Z6416,Z2490,Z2490⟩,⟨Z3663,(R Z7537 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4310 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z5301,Z864,Z864⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z5861 u63 63) u127 127),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R Z2850 u23 23) u63 63),(R Z6644 u99 99),(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4730 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,(R (R Z5417 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u57 Z2100 57),(R Z6108 u77 77),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6893,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u107 Z523 107),Z4886,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1279 121),(R Z5562 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R (R Z6286 u77 77) u116 116),Z2295,Z2295⟩,⟨Z3422,(R Z7200 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5020 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5748 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z6460,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3757,(R (R Z7647 u28 28) u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4419 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),(R (R Z5323 u91 91) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5968 u77 77),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z6694 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z386 u104 104),Z4777,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1124 u94 94),(R (R Z5460 u91 91) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6148,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3202 126),(R Z6936 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R Z4902 u63 63) u127 127),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1353,(R (R Z5585 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u126 Z2382 126),(R Z6322 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,(R (R (R Z7360 u28 28) u77 77) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5050 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2610 u116 116),(R Z6506 u99 99),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3983,(R Z7723 u104 104),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4586 u63 63) u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z997 84),(R (R Z5372 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1969,Z6006,Z1969,Z1969⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6749,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z453,(R Z4802 u91 91),Z453,Z453⟩,⟨Z1197,(R Z5486 u91 91),Z1197,Z1197⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6190,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3321,(R (R Z7029 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z591,Z4950,Z591,Z591⟩,⟨Z1447,Z5633,Z1447,Z1447⟩,⟨Z2431,(R Z6362 u28 28),Z2431,Z2431⟩,⟨Z3548,Z7453,Z3548,Z3548⟩⟩,⟨⟨Z788,(R Z5212 u91 91),Z788,Z788⟩,⟨(R Z1734 u36 36),(R Z5824 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z6542 u28 28) u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨(R (R Z4046 u63 63) u127 127),(R (R Z7759 u28 28) u104 104),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4243,(R (R Z7844 u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z5273 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1763,Z1763⟩,⟨(R u126 Z2809 126),Z6600,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z291,(R (R Z4691 u63 63) u127 127),Z291,Z291⟩,⟨(R Z1046 u23 23),Z5403,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u71 Z2023 71),(R Z6062 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z486,Z4857,Z486,Z486⟩,⟨Z1228,Z5513,Z1228,Z1228⟩,⟨(R u107 Z2275 107),(R Z6248 u77 77),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3382,(R Z7133 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R (R Z4990 u63 63) u127 127),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1582,Z5730,Z1582,Z1582⟩,⟨(R Z2502 u104 104),(R Z6430 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3690,(R Z7589 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4330 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,(R Z5307 u117 117),Z882,Z882⟩,⟨Z1879,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1879,Z1879⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6652 u99 99),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4741,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5426 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),Z6116,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3118 u116 116),Z6897,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z546,(R Z4890 u117 117),Z546,Z546⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5567,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6296,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3441,(R (R Z7250 u28 28) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),(R Z5038 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R (R Z5752 u63 63) u127 127),Z1640,Z1640⟩,⟨(R Z2556 u117 117),(R Z6474 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3799,Z7652,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4463,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,Z5327,Z908,Z908⟩,⟨Z1928,Z5978,Z1928,Z1928⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z6710 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4783 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R Z5465 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z6158,Z2177,Z2177⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6976,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z576,Z4927,Z576,Z576⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5607 u63 63) u127 127),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2390 126),(R Z6332 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,(R Z7413 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z765,Z5054,Z765,Z765⟩,⟨(R u1 Z1674 1),Z5781,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2614,(R Z6514 u104 104),Z2614,Z2614⟩,⟨Z3999,(R (R Z7734 u28 28) u99 99),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4643,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),Z5377,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1974 u104 104),Z6020,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2952 121),(R Z6767 u77 77),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z460,(R Z4807 u91 91),Z460,Z460⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R Z5490 u91 91) u117 117),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6198,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3325,Z7049,Z3325,Z3325⟩⟩,⟨⟨Z596,(R Z4955 u91 91),Z596,Z596⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5640,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2440 107),Z6380,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3610,(R Z7463 u104 104),Z3610,Z3610⟩⟩,⟨⟨Z798,(R (R Z5218 u91 91) u117 117),Z798,Z798⟩,⟨(R u100 Z1739 100),Z5829,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z6552 u28 28) u104 104),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z4071,(R Z7765 u28 28),Z4071,Z4071⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38458 ok38458)
