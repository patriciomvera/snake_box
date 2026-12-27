import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s14827 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 134700107087892) (lf 1106053) (lf 1106053)) (lf 1062970472097415308) (lf 3473755) (lf 1008922876306948140)) (node (node (lf 12282159251) (lf 84671522717704) (lf 12282159251) (lf 12282159251)) (lf 16711950553) (lf 9060728884) (lf 116556688949300)) (node (node (lf 126455045701766) (lf 7969786163542802956324) (lf 126455045701766) (lf 126455045701766)) (lf 16712081609) (lf 1080949679992504348) (lf 1035947767908483130)) (node (lf 368669) (lf 7986798647) (lf 3892740136) (lf 9150566961834990714964))) (node (node (node (lf 13221601413) (lf 16845979802) (lf 13221601413) (lf 13221601413)) (lf 14698602707) (lf 3482023) (lf 1035927976698888244)) (node (node (lf 86871888846994) (lf 972878683709308936) (lf 86871888846994) (lf 86871888846994)) (lf 15101304989) (lf 16107044922) (lf 125352782102580)) (node (node (lf 1062946280693907596) (lf 13557383238) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 62129856929895) (lf 85769020981276) (lf 7896107289032050409536)) (node (lf 14161584323) (lf 2056429) (lf 900825483422728232) (lf 981902374967394390))) (node (node (node (lf 774704907479523460) (lf 138003608846430) (lf 774704907479523460) (lf 774704907479523460)) (lf 9003002017000365523092) (lf 3408255) (lf 918839882200645684)) (node (node (lf 14966841503) (lf 130853293359214) (lf 14966841503) (lf 14966841503)) (lf 15101313244) (lf 85765799608348) (lf 9150539923744552026166)) (node (lf 3691421747) (lf 974931) (lf 8486403079600620503068) (lf 954868682575216704)) (node (lf 125908377182341) (lf 3293449) (lf 123156845461548) (lf 1080990369439416422))) (node (node (node (lf 10403111059) (lf 882782501905924104) (lf 10403111059) (lf 10403111059)) (lf 1777753) (lf 15435874344) (lf 1026930672914726964)) (node (node (lf 55528357437477) (lf 972859988790263830) (lf 55528357437477) (lf 55528357437477)) (lf 15369789637) (lf 8043555121041219354652) (lf 1080969471201902650)) (node (lf 105015642742935) (lf 1859795) (lf 8486484144393913319452) (lf 1008923977697640520)) (node (lf 14564270277) (lf 3309873) (lf 1080958476085575724) (lf 1130500272620437512)))) (node (node (node (node (lf 1204359) (lf 1130500273559961622) (lf 1204359) (lf 1204359)) (lf 130856783569098) (lf 3457381) (lf 1026943871886327852)) (node (node (lf 7896026205551422750854) (lf 7969732104954111623176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 190221820584018) (lf 1035927978913873974) (lf 1117010363385823284)) (node (node (lf 26940786663433) (lf 8191327236412815376420) (lf 26940786663433) (lf 26940786663433)) (lf 199018987479138) (lf 7379517370382741323804) (lf 15033253946)) (node (lf 69823216705591) (lf 16577781975) (lf 15032811560) (lf 123159530422356))) (node (node (node (lf 1122439) (lf 16845979680) (lf 1122439) (lf 1122439)) (lf 1531272257522516036) (lf 3252619) (lf 109955995090996)) (node (node (lf 119857371898002) (lf 7969876220142187741192) (lf 119857371898002) (lf 119857371898002)) (lf 1826911) (lf 1032250) (lf 1117024657037197364)) (node (node (lf 62125695672361) (lf 111062486138928) (lf 62125695672361) (lf 62125695672361)) (lf 1648379043718709350) (lf 7527136358968959959068) (lf 900825487046672448)) (node (lf 1613893) (lf 1720444884563640414) (lf 1117009263874179112) (lf 1035945569153761366))) (node (node (node (lf 1187975) (lf 138002266718256) (lf 1187975) (lf 1187975)) (lf 52232641372183) (lf 16644104312) (lf 123158187737140)) (node (node (lf 19327877153) (lf 118759604977752) (lf 19327877153) (lf 19327877153)) (lf 6913040483) (lf 954848888546983964) (lf 123157517156406)) (node (lf 12282388627) (lf 1666396739890462770) (lf 7822338307344378200092) (lf 1008926176184057920)) (node (lf 8412670170696942895236) (lf 3227925) (lf 1116987273641361452) (lf 136354475212906))) (node (node (node (lf 151738242007061) (lf 666607516339306504) (lf 151738242007061) (lf 151738242007061)) (lf 66526426865737) (lf 9060171828) (lf 963882476215304244)) (node (node (lf 125905692565667) (lf 107762474860612) (lf 125905692565667) (lf 125905692565667)) (lf 1892455) (lf 819740897712701468) (lf 123158993141818)) (node (lf 16711688377) (lf 2040053) (lf 123155772162076) (lf 1080987069293920328)) (node (lf 119860593524939) (lf 3350935) (lf 7896071249239915102252) (lf 134699301781512)))) (node (node (node (node (lf 1597587) (lf 138002266505238) (lf 1597587) (lf 1597587)) (lf 1728595) (lf 3457383) (lf 1035922480751755308)) (node (node (lf 14564139145) (lf 882798994580340744) (lf 14564139145) (lf 14564139145)) (lf 9224371956933029675162) (lf 105562176487482) (lf 1117012562409111604)) (node (node (lf 1400994) (lf 792724798580326438) (lf 1400994) (lf 1400994)) (lf 199018987479138) (lf 8486322014807327686684) (lf 125351439925306)) (node (lf 12819284126) (lf 206716307161176) (lf 131948911951912) (lf 1035944470984310868))) (node (node (node (lf 17717329929) (lf 138000119152678) (lf 17717329929) (lf 17717329929)) (lf 1531272257522401300) (lf 3449251) (lf 119852807700532)) (node (node (lf 86321998758028) (lf 8781623031379431981064) (lf 86321998758028) (lf 86321998758028)) (lf 123710025162911) (lf 13691076684) (lf 954863182198292534)) (node (node (lf 1369155863667154988) (lf 1071975470918910040) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 16040902862) (lf 8486367050803601473564) (lf 8412634137495366893632)) (node (lf 55531042086981) (lf 3318163) (lf 819749693805723692) (lf 1035951074228093018))) (node (node (node (lf 1695879) (lf 138001460543550) (lf 1695879) (lf 1695879)) (lf 122609976631447) (lf 963856091224653852) (lf 1080969471201902644)) (node (node (lf 11476983971) (lf 101165002440724) (lf 11476983971) (lf 11476983971)) (lf 15369789635) (lf 85770363011100) (lf 918839882200645690)) (node (lf 1387137825643986964) (lf 2007219) (lf 8486421093999130017820) (lf 1026943873228505152)) (node (lf 1468229559387750471) (lf 3277079) (lf 864785690750566444) (lf 137998105640968))) (node (node (node (lf 10537312389) (lf 675614713043927048) (lf 10537312389) (lf 10537312389)) (lf 15101272279) (lf 109960223064116) (lf 1035940071326974004)) (node (node (lf 125355399856260) (lf 11409080352) (lf 125355399856260) (lf 125355399856260)) (lf 15504007335) (lf 918820090991247388) (lf 1035944469373550650)) (node (lf 483381) (lf 8523817079) (lf 1116978477951549468) (lf 1008922878454431820)) (node (lf 22280773700) (lf 3342673) (lf 9150449846254446313516) (lf 137998776762390)))) (node (node (node (node (lf 10000343173) (lf 16845832346) (lf 10000343173) (lf 10000343173)) (lf 14430150867) (lf 3244399) (lf 864791188308672564)) (node (node (lf 118759605059720) (lf 7969786148149640167432) (lf 118759605059720) (lf 118759605059720)) (lf 14832853197) (lf 1835066) (lf 131956428636212)) (node (node (lf 95119232770189) (lf 111061815050278) (lf 95119232770189) (lf 95119232770189)) (lf 15906676941) (lf 954848888547131420) (lf 136347495776314)) (node (lf 12953567416) (lf 16712130777) (lf 15032860712) (lf 8486484176279750525014))) (node (node (node (lf 95118293082253) (lf 138000521838640) (lf 95118293082253) (lf 95118293082253)) (lf 121510330671253) (lf 3219847) (lf 7114014772)) (node (node (lf 10671579287) (lf 130852219617390) (lf 10671579287) (lf 10671579287)) (lf 1008928926440472734) (lf 126458870685798) (lf 8486367065097252634678)) (node (node (lf 132504104607889) (lf 972888583340490820) (lf 132504104607889) (lf 132504104607889)) (lf 16175194289) (lf 7527172387765978988572) (lf 1008922877649125440)) (node (lf 125907840344261) (lf 3178761) (lf 918828887084269612) (lf 123159933075546))) (node (node (node (lf 11879456909) (lf 138003206455384) (lf 11879456909) (lf 11879456909)) (lf 9076798002144061571222) (lf 9060122664) (lf 954873077803057204)) (node (node (lf 15235113123) (lf 999880487445512212) (lf 15235113123) (lf 15235113123)) (lf 1876069) (lf 7084324429206577840156) (lf 123158187737146)) (node (lf 65424633159703) (lf 2023603) (lf 8486457122796149047324) (lf 8855473088855513284672)) (node (lf 4899528713) (lf 3178789) (lf 123156845510700) (lf 1130485978969063432))) (node (node (node (lf 954848892909928580) (lf 7231799291609604079624) (lf 954848892909928580) (lf 954848892909928580)) (lf 15101272277) (lf 15435874356) (lf 123159530078260)) (node (node (lf 161631833489447) (lf 747687702794911780) (lf 161631833489447) (lf 161631833489447)) (lf 15504023753) (lf 123155771719708) (lf 123159664312378)) (node (lf 532525) (lf 8523800679) (lf 954857684640038952) (lf 981896877409255500)) (node (lf 121509793800333) (lf 3490133) (lf 1008916279237083180) (lf 16442818630))))) (node (node (node (node (node (lf 1204357) (lf 137998775877654) (lf 1204357) (lf 1204357)) (lf 14966972619) (lf 3318163) (lf 954857687458938924)) (node (node (lf 12282224791) (lf 882780298318970888) (lf 12282224791) (lf 12282224791)) (lf 16711885001) (lf 1032244) (lf 123159664312372)) (node (node (lf 1035927981061849222) (lf 855774093852000292) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 136355549855972) (lf 1116978477548339228) (lf 119855223881786)) (node (lf 1564735) (lf 16712130791) (lf 105557411659816) (lf 123159530258516))) (node (node (node (lf 11074183301) (lf 138004682457198) (lf 11074183301) (lf 11074183301)) (lf 14430134419) (lf 3359091) (lf 1080963973643681844)) (node (node (lf 981871590655615122) (lf 999900281473581064) (lf 981871590655615122) (lf 981871590655615122)) (lf 14832804045) (lf 136348502523962) (lf 1080990361923141684)) (node (node (lf 1062944631225090188) (lf 101166881488944) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 69826572574827) (lf 1080949679992553500) (lf 1008916280579260480)) (node (lf 15235326147) (lf 2056413) (lf 918839882200645672) (lf 1080987070233444438))) (node (node (node (lf 918820095555379332) (lf 138004682588270) (lf 918820095555379332) (lf 918820095555379332)) (lf 9003002018649834291348) (lf 3441023) (lf 954868679756480564)) (node (node (lf 999903581552459926) (lf 96766419058736) (lf 999903581552459926) (lf 999903581552459926)) (lf 15101313240) (lf 864776894657396764) (lf 963870384271835190)) (node (lf 3959857203) (lf 974899) (lf 900805694495195164) (lf 1008923977160769600)) (node (lf 8412670172896167502018) (lf 3326217) (lf 1026915279751774252) (lf 1117019166458445926))) (node (node (node (lf 14161240211) (lf 76974941323272) (lf 14161240211) (lf 14161240211)) (lf 48934106603593) (lf 16643981352) (lf 1080973869248479284)) (node (node (lf 55528894308389) (lf 93469495476260) (lf 55528894308389) (lf 55528894308389)) (lf 15906676933) (lf 1008900885000323100) (lf 105561572507706)) (node (lf 9076626847213796245654) (lf 1859763) (lf 9150566931048665137180) (lf 1008926176720928840)) (node (lf 13490495625) (lf 3391797) (lf 94566456180780) (lf 134702523547656)))) (node (node (node (node (lf 1335431) (lf 1130507970141470742) (lf 1335431) (lf 1335431)) (lf 7583932489) (lf 3506533) (lf 1117015864433901612)) (node (node (lf 10134659209) (lf 828753600028393480) (lf 10134659209) (lf 10134659209)) (lf 23220412498) (lf 100064618692662) (lf 117656200593460)) (node (node (lf 26940786647049) (lf 8781623046772594769956) (lf 26940786647049) (lf 26940786647049)) (lf 199018987479138) (lf 7527091322972686172188) (lf 131956428636218)) (node (lf 105565935550622) (lf 16577781943) (lf 125351036878888) (lf 1035944469642133588))) (node (node (node (lf 1237127) (lf 138000119136292) (lf 1237127) (lf 1237127)) (lf 1531272257522515988) (lf 3375481) (lf 112155286782004)) (node (node (lf 1286173) (lf 111059801784328) (lf 1286173) (lf 1286173)) (lf 69825364451415) (lf 900825487650652224) (lf 131949851967540)) (node (node (lf 62126769446957) (lf 107764488126532) (lf 62126769446957) (lf 62126769446957)) (lf 16108085478) (lf 7822284264148849655836) (lf 7822338327135587500096)) (node (lf 46734412161093) (lf 1720444884563640382) (lf 123159664312360) (lf 1035945570495938646))) (node (node (node (lf 1302673) (lf 1130534360165761072) (lf 1302673) (lf 1302673)) (lf 103367511432038939215151174) (lf 819740903148535836) (lf 1026926274868150324)) (node (node (lf 11208532131) (lf 104463000453182) (lf 11208532131) (lf 11208532131)) (lf 7181475939) (lf 981870486713860124) (lf 1035927978309894198)) (node (lf 100067571941522) (lf 2023669) (lf 7896125283639350624284) (lf 8412697187890150195264)) (node (lf 8412670172895966150788) (lf 3277077) (lf 94566456131628) (lf 131956428750960))) (node (node (node (lf 10537312403) (lf 909808497716264968) (lf 10537312403) (lf 10537312403)) (lf 123709622509781) (lf 475188) (lf 981896874993221684)) (node (node (lf 125905692565637) (lf 130852219371590) (lf 125905692565637) (lf 125905692565637)) (lf 61029808136231) (lf 85765799706652) (lf 112157300195386)) (node (lf 136352328261814) (lf 2007269) (lf 1080987066341130268) (lf 1117015866312949832)) (node (lf 119860459299010) (lf 3260743) (lf 1008911881190506540) (lf 137997836664840)))) (node (node (node (node (lf 1597603) (lf 137999850618918) (lf 1597603) (lf 1597603)) (lf 5839167571) (lf 3391851) (lf 94566456573996)) (node (node (lf 101165137297544) (lf 93467615739912) (lf 101165137297544) (lf 101165137297544)) (lf 9224362949183415074970) (lf 12885426234) (lf 119855223881780)) (node (node (lf 1417261) (lf 7969786164642314584102) (lf 1417261) (lf 1417261)) (lf 16175177957) (lf 819740901202378780) (lf 125352782102586)) (node (lf 1581121) (lf 25233924214) (lf 8456142888) (lf 1080980466318524500))) (node (node (node (lf 145140367032329) (lf 134701315047462) (lf 145140367032329) (lf 145140367032329)) (lf 121510330785989) (lf 3473785) (lf 15032860724)) (node (node (lf 120956816408724) (lf 81373256269844) (lf 120956816408724) (lf 120956816408724)) (lf 1008928926708973774) (lf 14227947604) (lf 123157516599350)) (node (node (lf 106114751766673) (lf 882809985267433534) (lf 106114751766673) (lf 106114751766673)) (lf 1974385) (lf 8855301932278463594524) (lf 8855355995265201438784)) (node (lf 125907571876035) (lf 3482023) (lf 94561892728876) (lf 123159932911706))) (node (node (node (lf 1695903) (lf 138002266832958) (lf 1695903) (lf 1695903)) (lf 135804653068439) (lf 123155772399644) (lf 1116998268757737524)) (node (node (lf 12013854883) (lf 882786895523250196) (lf 12013854883) (lf 12013854883)) (lf 15369789603) (lf 774704901304713244) (lf 954868679756480570)) (node (lf 1499191) (lf 2056439) (lf 918820093004709916) (lf 1035951072483262528)) (node (lf 1646665) (lf 3178785) (lf 900814488306401324) (lf 1103463281693196296))) (node (node (node (lf 14295474325) (lf 6051207670890045292552) (lf 14295474325) (lf 14295474325)) (lf 14564384969) (lf 15033491508) (lf 1080976068271767604)) (node (node (lf 125355869642884) (lf 96761721258016) (lf 125355869642884) (lf 125355869642884)) (lf 16577847527) (lf 954848888547082268) (lf 116555346772026)) (node (lf 483373) (lf 8121147495) (lf 94561490010152) (lf 8855392030659290234956)) (node (lf 121509793849541) (lf 3375445) (lf 864785694911365164) (lf 16845586572)))) (node (node (node (node (lf 11074084997) (lf 138001461231678) (lf 11074084997) (lf 11074084997)) (lf 14698586323) (lf 3285391) (lf 900819985864507444)) (node (node (lf 118759605043336) (lf 882806691161735176) (lf 118759605043336) (lf 118759605043336)) (lf 14832853149) (lf 15301640250) (lf 136354475212852)) (node (node (lf 97318390243469) (lf 972868784883286054) (lf 97318390243469) (lf 97318390243469)) (lf 15906676909) (lf 123155771768860) (lf 136347898544186)) (node (lf 12953567408) (lf 16711884985) (lf 126450682773544) (lf 981902373625217110))) (node (node (node (lf 95118293049477) (lf 138001461362750) (lf 95118293049477) (lf 95118293049477)) (lf 9003002018649834406084) (lf 3416479) (lf 131948912001076)) (node (node (lf 12819095707) (lf 9395814432) (lf 12819095707) (lf 12819095707)) (lf 1004422578034032798) (lf 131956428824688) (lf 864791191127326774)) (node (lf 105564995944592) (lf 16175177905) (lf 7822320292945868685340) (lf 8412670166292385923136)) (node (lf 125908377215173) (lf 3211529) (lf 954857684640104492) (lf 8855473103149164445786))) (node (node (node (lf 11879456905) (lf 138003609108574) (lf 11879456905) (lf 11879456905)) (lf 1108004270019068054) (lf 9060171816) (lf 963880277192015924)) (node (node (lf 8338730055520019054755) (lf 111062084141078) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 195719848542276) (lf 7379472334386467536924) (lf 1026926274868150330)) (node (lf 11437512784544503578662) (lf 2056419) (lf 954848890023739420) (lf 918844283602698312)) (node (lf 5973286981) (lf 3195173) (lf 1026915279751823404) (lf 137999045165064))) (node (node (node (lf 1237015) (lf 675614715594063880) (lf 1237015) (lf 1237015)) (lf 14564368585) (lf 868404) (lf 1026937269984591924)) (node (node (lf 161635054714919) (lf 7969741127546529169444) (lf 161635054714919) (lf 161635054714919)) (lf 16712081639) (lf 1026906483658752028) (lf 1035945568885194810)) (node (lf 532509) (lf 8523800663) (lf 123156845396008) (lf 1026932873683042380)) (node (lf 130305886822541) (lf 3359063) (lf 7822338316140471222316) (lf 16845979788))))) (node (node (node (node (node (lf 1335429) (lf 1130494776001740822) (lf 1335429) (lf 1335429)) (lf 16040714443) (lf 3514795) (lf 1008926174841880620)) (node (node (lf 14429708439) (lf 74771488571400) (lf 14429708439) (lf 14429708439)) (lf 9150593986187843240136) (lf 105565330604086) (lf 1035945568885194804)) (node (node (lf 26940786663461) (lf 111061680832548) (lf 26940786663461) (lf 26940786663461)) (lf 136355549855944) (lf 85770363109404) (lf 125359358771258)) (node (lf 69823350956091) (lf 16712130775) (lf 112155286732840) (lf 1080987070099226708))) (node (node (node (lf 13221666949) (lf 16845717536) (lf 13221666949) (lf 13221666949)) (lf 14698569875) (lf 3391859) (lf 100064014286900)) (node (node (lf 119857371906203) (lf 7231979435594699227144) (lf 119857371906203) (lf 119857371906203)) (lf 14832803997) (lf 16643981370) (lf 1117019159478976564)) (node (node (lf 1062946280693858444) (lf 972878686393663536) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 69826572574823) (lf 85770363158556) (lf 8412616123096857378880)) (node (lf 15235375299) (lf 137455329968348) (lf 954868679756480552) (lf 1117015867252473942))) (node (node (node (lf 918828891648401540) (lf 1130507971886301232) (lf 918828891648401540) (lf 918828891648401540)) (lf 1761367) (lf 3473791) (lf 963875879145439284)) (node (node (lf 158333969637404) (lf 12349177926) (lf 158333969637404) (lf 158333969637404)) (lf 15101296856) (lf 900805692213231644) (lf 123157516992566)) (node (lf 3959873587) (lf 811091) (lf 9150485866255372320796) (lf 8412679173491640680512)) (node (lf 7822338331541218279556) (lf 3178773) (lf 1035922479140732972) (lf 126458870612070))) (node (node (node (lf 7748434236364146507923) (lf 828743704423596040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66526426882133) (lf 819749699241558060) (lf 109959619084340)) (node (node (lf 55528894341157) (lf 118758665568344) (lf 55528894341157) (lf 55528894341157)) (lf 15369543845) (lf 8412490002516081475612) (lf 123158724673594)) (node (lf 9076653868811560468630) (lf 1728691) (lf 981870489130188828) (lf 9150566955237920948296)) (node (lf 118760746287240) (lf 3473717) (lf 7527136367765052981292) (lf 138001058430984)))) (node (node (node (node (lf 1597575) (lf 134700241305622) (lf 1597575) (lf 1597575)) (lf 22549495884) (lf 3359079) (lf 123156846067756)) (node (node (lf 14564139159) (lf 747672309632122888) (lf 14564139159) (lf 14564139159)) (lf 122610245066907) (lf 1080963975187660854) (lf 123159932780596)) (node (node (lf 1409195) (lf 111062084272166) (lf 1409195) (lf 1409195)) (lf 24294309995) (lf 7822239228152575868956) (lf 136354475212858)) (node (lf 12886466742) (lf 16577650871) (lf 126450682724392) (lf 8855473099850629562452))) (node (node (node (lf 1368199) (lf 1130500274499485732) (lf 1368199) (lf 1368199)) (lf 12544182333624451366932) (lf 3408249) (lf 116553870164020)) (node (node (lf 121506572230797) (lf 972852292208869384) (lf 121506572230797) (lf 121506572230797)) (lf 123710025195735) (lf 123158188318784) (lf 136347898544180)) (node (node (lf 62126769446953) (lf 13557497926) (lf 62126769446953) (lf 62126769446953)) (lf 16108085454) (lf 1008911880116764700) (lf 7896125303430559924288)) (node (lf 55530505183301) (lf 1720444884563509310) (lf 125359358771240) (lf 1117010363385987158))) (node (node (node (lf 1695889) (lf 16845979832) (lf 1695889) (lf 1695889)) (lf 103367511405016791359471638) (lf 85770967138332) (lf 1035933474257109044)) (node (node (lf 11476967587) (lf 107761535336516) (lf 11476967587) (lf 11476967587)) (lf 7181492323) (lf 123155771621404) (lf 1116992771602710582)) (node (lf 3557187621) (lf 2056437) (lf 8043699236229295472668) (lf 8855419045659984740416)) (node (lf 8412670172896167501956) (lf 3162391) (lf 819749694074175532) (lf 136354475262072))) (node (node (node (lf 14295408787) (lf 7969660047360073564168) (lf 14295408787) (lf 14295408787)) (lf 119311441764553) (lf 105562176487476) (lf 123158993141812)) (node (node (lf 94569074278532) (lf 90164651393056) (lf 94569074278532) (lf 94569074278532)) (lf 13208400242012121219110) (lf 864776894657495068) (lf 112158642372666)) (node (lf 4228341811) (lf 2007253) (lf 1035913684658733084) (lf 123158725115976)) (node (lf 119860593516738) (lf 3391821) (lf 8412580083304722071596) (lf 138002266390536)))) (node (node (node (node (lf 873787397950718084) (lf 16845717658) (lf 873787397950718084) (lf 873787397950718084)) (lf 6107603027) (lf 3441003) (lf 1116987274044571692)) (node (node (lf 118757323341960) (lf 828759097586614280) (lf 118757323341960) (lf 118757323341960)) (lf 15101305051) (lf 109960223064122) (lf 125359358771252)) (node (node (lf 97318390292645) (lf 972878685722574886) (lf 97318390292645) (lf 97318390292645)) (lf 16175177933) (lf 864776894657544220) (lf 1117019159478976570)) (node (lf 35738356162593) (lf 206716307161176) (lf 109955995090984) (lf 116556689129556))) (node (node (node (lf 13490004101) (lf 137999849930790) (lf 13490004101) (lf 13490004101)) (lf 121510599237829) (lf 3506553) (lf 125351036928052)) (node (node (lf 120956816408716) (lf 82472767897622) (lf 120956816408716) (lf 120956816408716)) (lf 1008928926708973726) (lf 123159664713814) (lf 1035927976698921014)) (node (node (lf 132504104607917) (lf 111063828316228) (lf 132504104607917) (lf 132504104607917)) (lf 202317723713584) (lf 9150449837458353291292) (lf 918839885556187200)) (node (lf 125907840311491) (lf 3514795) (lf 864785690750517292) (lf 1080987070501879898))) (node (node (node (lf 113260302041222) (lf 1130525565012131902) (lf 113260302041222) (lf 113260302041222)) (lf 1108007568621101266) (lf 1116978478555529244) (lf 105561572507700)) (node (node (lf 15235080355) (lf 111060607090708) (lf 15235080355) (lf 15235080355)) (lf 15504007363) (lf 6715389547731715719196) (lf 963875879145439290)) (node (lf 30239992635415) (lf 2023651) (lf 9150503880653881835548) (lf 123158188081216)) (node (lf 4899528773) (lf 3244321) (lf 918828887084318764) (lf 1130484879457419272))) (node (node (node (lf 14295408773) (lf 6124994647185017716744) (lf 14295408773) (lf 14295408773)) (lf 16711885015) (lf 1835060) (lf 112158642372660)) (node (node (lf 1368103) (lf 107756837699616) (lf 1368103) (lf 1368103)) (lf 1108016365720846502) (lf 963856087936040988) (lf 1080980466318344250)) (node (lf 483357) (lf 8121147479) (lf 94561892663336) (lf 981896876067078220)) (node (lf 130305886871749) (lf 3391829) (lf 7527172396562072010796) (lf 137999716286500)))) (node (node (node (node (lf 13221568645) (lf 16442933318) (lf 13221568645) (lf 13221568645)) (lf 14295916739) (lf 3441009) (lf 918834384642424884)) (node (node (lf 87421711769747) (lf 101164197134344) (lf 87421711769747) (lf 87421711769747)) (lf 15101305045) (lf 15435874362) (lf 15033417780)) (node (node (lf 130304007577741) (lf 8191327237512327004198) (lf 130304007577741) (lf 130304007577741)) (lf 15906480301) (lf 1026906483658801180) (lf 7527172407557188288576)) (node (lf 12953518256) (lf 1121531563521802424) (lf 7114014760) (lf 8855419057754612645974))) (node (node (node (lf 112710479093893) (lf 16845717574) (lf 112710479093893) (lf 112710479093893)) (lf 9003002018649834406036) (lf 3359103) (lf 8456192052)) (node (node (lf 14966579355) (lf 91268860919846) (lf 14966579355) (lf 14966579355)) (lf 123710025212121) (lf 774704900767809564) (lf 1008916279908171830)) (node (lf 131953275011216) (lf 132507124990128) (lf 8043681221830785957916) (lf 8486457142587358347328)) (node (lf 125907571875973) (lf 3227913) (lf 963864884029063212) (lf 1080983764853407834))) (node (node (node (lf 10403094675) (lf 666609719791747080) (lf 10403094675) (lf 10403094675)) (lf 1108007568621101206) (lf 117656804573224) (lf 981894675969933364)) (node (node (lf 1351717) (lf 882787995034877974) (lf 1351717) (lf 1351717)) (lf 195719848542244) (lf 7527046286976412385308) (lf 1035933474257109050)) (node (lf 11437512784544503578646) (lf 2056403) (lf 9150539909450900865052) (lf 1008922878185996360)) (node (lf 4899512329) (lf 3162407) (lf 1035922479140782124) (lf 1130493675550572552))) (node (node (node (lf 18656706583) (lf 7969669054559328321544) (lf 18656706583) (lf 18656706583)) (lf 16711885013) (lf 136348502523956) (lf 1035944469373550644)) (node (node (lf 127005875298467) (lf 828759099465662500) (lf 127005875298467) (lf 127005875298467)) (lf 16712081637) (lf 1035913683047710748) (lf 1117010363385823290)) (node (lf 434221) (lf 8523800631) (lf 1026915279751708712) (lf 1008923978502946900)) (node (lf 1062970472097464516) (lf 3490135) (lf 1008918478260371500) (lf 134704671064152))))) (node (node (node (node (node (lf 1597573) (lf 138000119021590) (lf 1597573) (lf 1597573)) (lf 16040845519) (lf 3391845) (lf 981879285223211052)) (node (node (lf 14429905047) (lf 828752500516749320) (lf 14429905047) (lf 14429905047)) (lf 190221820584018) (lf 1026920779659116598) (lf 1080981565829988404)) (node (node (lf 22542605918217) (lf 972867685371658276) (lf 22542605918217) (lf 22542605918217)) (lf 136355549839560) (lf 819740897981153308) (lf 126458870415418)) (node (lf 69823350956087) (lf 16712130743) (lf 116553870114856) (lf 1117015867118256212))) (node (node (node (lf 7231862348606289805445) (lf 16442245152) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1744981) (lf 3424627) (lf 105557411708980)) (node (node (lf 119857237680274) (lf 882780298453483528) (lf 119857237680274) (lf 119857237680274)) (lf 14832738461) (lf 9060728890) (lf 126452293746740)) (node (node (lf 1450033) (lf 882802288686039088) (lf 1450033) (lf 1450033)) (lf 69826438324327) (lf 7379562406379015110684) (lf 8855337980866691924032)) (node (lf 1017928978064244931) (lf 69826438225983) (lf 123159530078248) (lf 123159664640086))) (node (node (node (lf 918828892453732493) (lf 138000521019440) (lf 918828892453732493) (lf 918828892453732493)) (lf 52232775720983) (lf 1835143) (lf 981890277923356724)) (node (node (lf 19327623196) (lf 13557497996) (lf 19327623196) (lf 19327623196)) (lf 1859683) (lf 918820090991149084) (lf 1117015865104990262)) (node (lf 12282388643) (lf 811059) (lf 900805695837372444) (lf 8855401031261475225664)) (node (lf 8412634141899923931268) (lf 3195157) (lf 1080958476085526572) (lf 131956428636266))) (node (node (node (lf 1220629) (lf 7231790284410349322248) (lf 1220629) (lf 1220629)) (lf 66526426882121) (lf 100064618266676) (lf 954875276826345524)) (node (node (lf 1315106069726691365) (lf 118759605092440) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 9003074083391570215076) (lf 774704906270769180) (lf 109959619084346)) (node (lf 12953526455) (lf 9224480056518695862450) (lf 1035951070067343388) (lf 123158724952136)) (node (lf 113263389532354) (lf 3359031) (lf 7822284272944942678060) (lf 1103489669972656136)))) (node (node (node (node (lf 1335443) (lf 137998776188950) (lf 1335443) (lf 1335443)) (lf 22549495880) (lf 3424615) (lf 1026915281496997932)) (node (node (lf 14564139157) (lf 7969741112153366380552) (lf 14564139157) (lf 14564139157)) (lf 9224371956933029675210) (lf 1116992772206690358) (lf 1080983764853276724)) (node (node (lf 11544125602) (lf 828759099599880230) (lf 11544125602) (lf 11544125602)) (lf 24294285410) (lf 1008906382558543900) (lf 15033417786)) (node (lf 12886466718) (lf 2039929) (lf 7113965608) (lf 9150621005030519259220))) (node (node (node (lf 17717067785) (lf 1130507971080994852) (lf 17717067785) (lf 17717067785)) (lf 1531270608053633044) (lf 3424633) (lf 117653516009524)) (node (node (lf 121506572181645) (lf 8191327221019652587528) (lf 121506572181645) (lf 121506572181645)) (lf 123710025162959) (lf 12885934144) (lf 864791188308705334)) (node (node (lf 1369129474381414440) (lf 122058139484230) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 131957436235982) (lf 8412580074508629049372) (lf 1008918479602548800)) (node (lf 55531042054213) (lf 3187075) (lf 136354475212840) (lf 1117010363788755030))) (node (node (node (lf 1302663) (lf 138003206307928) (lf 1302663) (lf 1302663)) (lf 135804653084887) (lf 954848891969896476) (lf 105560230330420)) (node (node (lf 12013838499) (lf 118756651761734) (lf 12013838499) (lf 12013838499)) (lf 15504023779) (lf 1026906483658653724) (lf 900825483422728250)) (node (lf 3557072917) (lf 2007267) (lf 1008918477186629660) (lf 981890280339488832)) (node (lf 56630687899719) (lf 3227927) (lf 819749698637578284) (lf 1117019159881777254))) (node (node (node (lf 117108525670547) (lf 8191020976244990836744) (lf 117108525670547) (lf 117108525670547)) (lf 14564384981) (lf 12885426228) (lf 1026932871938015284)) (node (node (lf 125355869642914) (lf 91264163037216) (lf 125355869642914) (lf 125355869642914)) (lf 13208400238163494748198) (lf 900805692213329948) (lf 123159530078266)) (node (lf 532539) (lf 2023543) (lf 1116978477548781596) (lf 1117002666804592712)) (node (lf 1679437) (lf 3178833) (lf 8855301941074556616748) (lf 1130522262853320712)))) (node (node (node (node (lf 9463472261) (lf 138000521707568) (lf 9463472261) (lf 9463472261)) (lf 6107619411) (lf 3457387) (lf 100059450884148)) (node (node (lf 118759605059732) (lf 7231916385199915925512) (lf 118759605059732) (lf 118759605059732)) (lf 14832853205) (lf 15033491514) (lf 126458870415412)) (node (node (lf 97318390292621) (lf 882796791127900198) (lf 97318390292621) (lf 97318390292621)) (lf 16175177901) (lf 918820090991296540) (lf 126452293746746)) (node (lf 106115691389105) (lf 25233924184) (lf 112155286781992) (lf 1080980467258097748))) (node (node (node (lf 900799099506311300) (lf 138002266636326) (lf 900799099506311300) (lf 900799099506311300)) (lf 119311307415701) (lf 3187075) (lf 126450682773556)) (node (node (lf 120956816359564) (lf 10335912006) (lf 120956816359564) (lf 120956816359564)) (lf 1008928926708908190) (lf 15034138710) (lf 100062672142390)) (node (node (lf 132503030833297) (lf 972885277557702724) (lf 132503030833297) (lf 132503030833297)) (lf 16175194349) (lf 864776898818342940) (lf 7896161332227578953792)) (node (lf 125908377182403) (lf 3383707) (lf 900814488306352172) (lf 1117015867520909402))) (node (node (node (lf 9731940489) (lf 134703328313412) (lf 9731940489) (lf 9731940489)) (lf 999917878962176150) (lf 85770967695388) (lf 918844280247222324)) (node (node (lf 12013887651) (lf 972858889278636052) (lf 12013887651) (lf 12013887651)) (lf 15504007331) (lf 774704901707366428) (lf 981890277923356730)) (node (lf 34638307581975) (lf 2023635) (lf 918820094346887196) (lf 1117015865776078912)) (node (lf 5973286983) (lf 3293473) (lf 954857684640153644) (lf 1103464381204840456))) (node (node (node (lf 117108525670533) (lf 6493929528659879837704) (lf 117108525670533) (lf 117108525670533)) (lf 123709622493385) (lf 15301640244) (lf 963886874261880884)) (node (node (lf 56628540153895) (lf 828753601907441700) (lf 56628540153895) (lf 56628540153895)) (lf 16175128805) (lf 981870486713958428) (lf 116556688949306)) (node (lf 532533) (lf 8121147447) (lf 918828887084204072) (lf 8855419052257054507084)) (node (lf 112713566560397) (lf 3424597) (lf 7822320301741961707564) (lf 16845717644)))) (node (node (node (node (lf 11074117765) (lf 16845586502) (lf 11074117765) (lf 11074117765)) (lf 14295916691) (lf 3457393) (lf 123157516566580)) (node (node (lf 120407060603027) (lf 111063023550472) (lf 120407060603027) (lf 120407060603027)) (lf 15101305037) (lf 868410) (lf 1080989262411497524)) (node (node (lf 1062946280693907620) (lf 111063426482238) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1957999) (lf 1035913683047759900) (lf 7822320312737077985344)) (node (lf 13624713411) (lf 2056411) (lf 131948912001064) (lf 9150566962934502342742))) (node (node (node (lf 112711552966797) (lf 16845979818) (lf 112711552966797) (lf 112711552966797)) (lf 9002984002601856041108) (lf 3383707) (lf 900825483422728244)) (node (node (lf 12819095703) (lf 11409653830) (lf 12819095703) (lf 12819095703)) (lf 123709958095064) (lf 85765396955164) (lf 1008922876978036790)) (node (lf 131954281685136) (lf 974947) (lf 1008916278163341340) (lf 8855392024062220468288)) (node (lf 125908377247941) (lf 3260681) (lf 981879282806980652) (lf 1080983765792981082))) (node (node (node (lf 12013707411) (lf 675616919046504456) (lf 12013707411) (lf 12013707411)) (lf 1108007568553951382) (lf 15033491496) (lf 123158724673588)) (node (node (lf 29140078370853) (lf 111060741308438) (lf 29140078370853) (lf 29140078370853)) (lf 195719848296484) (lf 7822194192156302082076) (lf 105560230330426)) (node (lf 105015777091751) (lf 2056371) (lf 954848891365916700) (lf 9150539933640156676168)) (node (lf 5973286921) (lf 3309863) (lf 94565114003500) (lf 138000118906888))) (node (node (node (lf 18656968727) (lf 882790198487318536) (lf 18656968727) (lf 18656968727)) (lf 15101272265) (lf 16643981364) (lf 1080980466318344244)) (node (node (lf 100066766635142) (lf 792723699068698660) (lf 100066766635142) (lf 100066766635142)) (lf 16175112393) (lf 85769020932124) (lf 123159932780602)) (node (lf 434205) (lf 7986798679) (lf 94566456066088) (lf 9150548947436481200212)) (node (lf 1062970472097464460) (lf 3391835) (lf 918828890439909420) (lf 138004682342510))))))
set_option maxRecDepth 524288 in
private def p14827 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x106e01987ea880700cc3f043dd80661f7a1e7c0330fb10f3601987d4869b00cc3e8431980661f6a12cc995005d091618c83a481e72134429834d03362084079803307460d4c1ae87ed109220a440881950122216412280bd10b60afc12c82470e85091642c80f3102220a44c080ab018a0f5421483cf00fe091412389a510b50d36242834c879700cc3f2434d90a62084079835f06a605941e5884d03a2016c01483cd0ff6005c01b834d02d60c0409f434d80b600a400b803707460e840b4834d026a078c0fe8044869b005c02d8029006e0d341ad83530742078c17a82e706050f360e8801b056a016c3fd811b027a0bfc07743cb9042074402d89bf01e6064c41b88291022055c1e6807c85d3038c4a141d180661fb2032c08100c90586014801b006d057e13f82c481eb106c1e5403383a2058407a803302be07461ee87f103a200cc1ad83531026207c40b81090fe61ffc17a82eb08c1058607a8981015600cc0c8816102a6063c0c9884b05d1057e0c8815f10310f761cf80f50152003c4c080ab01e600cc0c781910222064c0a982e883a300cc07a835f06a6063c0c881970b3a058a019c4b70fe200cc425839f01ea074440a80a9002207b41018807080621020e8c0f3102900ce0e8843703a21fc43f9839f01ea00cc0548011100607b2019c7f3102e204c084882307ba00cc40947f381ea08141e884af002225c440a4485909620fa019c0fb03b200ca21bc81f01e6211c41a8485101d074625b81d101ea0e7c21b81ed002600444b88111102910de0e880f510420e8c1cf87f685d3201c4d4882483a31fcc40487f5086e200c028839f01ea02a4007810105d20e7c07a84370152003c08880f303a22102401c8031013080c3f8480582ae01f2401c0f306be0d4c0b2839f01ea02a400781111082200c42182eb1061200e1a9835b05ea210c4188807074e055c3654437886e20523fbc9810152002402e805500b202da25bc0f5073e206c25b883a8feb26ec10287f08fe703d41cf881f096e20f23f8c0f5073e208441f84b7931a02a209bc13700a912be1cf81ec890b042407cc15701f1074641e880703b207421e8c11100260e7c10281ec83a3092403f83d103a103d602980f5073e2054088801303da208221bc9bd0fe5109621d842506910f361e6843707a603221efc107005d0ee604782c4822b041c07c40f580a60e7c07a83b9022a02f4079884b07be100e1d1835306ba20f4124825f058212da1efc84b017a21021dcc8310222004c0f68836822b03d407988051096201a07ac0f3022a1fc407980bb022a202c40184af06be0d4c07a8165033620240ca8484822b1fd41dc8109020e045207cc7f708060f7c07c47f7878200ba3fac7f5077312bc01783b9086e0f3403e47f5820e12bc07980bb06be0d4c07a8165105a1fdc41589bd0fe91fde05e83a3019a21043fb833910860b041d386c88fef0334025813d02361fda416c0bb105912be05d84af02ae20e40848107108a20b641780cd107512be05d80f31006202c428819b105a06542498189095d214607987f1900e26f43f8483982ae00bc1dc8437079a02ec05e885500fe0924428482d908a055c4044115905a260c41c40cd819a04524e0c0cd024126fe19c813e937b045c08649bb86720cb208cc01f0232033407649b980b204ea08ac115021d26564ca80c4936f02ec0c749b5842a08a24d9c97100ba02da4d8c1710bbd26be1d089ad8222048a4d5c17102ee1b7a4d4c0c500fa0f841ea49a587460e7c4d249a780b2046c09d49a5858a0aca290c1710a410ed61da83f89347065c0c643ff88760ffa217c431085d1676079881887eb10ec1fa458f8b3a05c42c749a181760642079c0b901e510f621f843d12c9267e02e897a933b05c426b499b82ea178a4ccc19102ce063a4cbc1710b951f7608281090fb926561ea83bd88520ef24c9c109005d264605580c4931f014c0c843dd90260bac40f43af864615b2019c3dd075e0ee4019498d801e04421f0c429079d0ec61d883e092fb10dc1e6484b81a204423ffc7ff12fa26344258117108526364c6897d0742049c08f8111001e25ec411498d8ffe25f408c8842931710dc1ee498982ce06724c3c3a1130b04840928983819a04424c0c39f014925fe0c7804b027525f6086884292f702ec4b843c788720f1a4bcc441082710ec20940f3873e25da077c0ef000a03ca4bbc061015125d601680cb01fd111601680cb0201107e222833507670ecc20f497386e20edc1d54971873e02a249fc371127d25be1b8839281a7034c06a836692db0fe41ca83b5876a10d24b5c95d076f0edc21e4969810e058a4b3c373072125961b883ac92c710b41f1c43b07c50ede1db842b072925862ed81710b85257e1b8839492bb0df41d643e7887e0f9a4adc073016525661b6821904de0a94039823c92af05dc2e14955842a08aa4a9c4e502fe170a213c42706910fde21883f687f710fc1fd4139827201524a8c263129f084c11443eb800600440e243d187d6106c1e8494d80a200524a5c20700a9252614f81fe928f0a7c10042b58052016c01b425d8052078c01b425784ba0d5c12b42b3856a014c1594945854e0e924a1c39305ba250621684078876101a49fc393075610ac49ec43f08791e8e3c282650f4524ee29981750dc1087e10e821f0029) (q (ReplayFast.packedGroup 6 0x3425781d0900300cc40087d2894705c425140338066111c3e981d3001a000444c82bd011e09e442681c910921f8246cc1d911e922660ec808f125d09160068001039209140e2486f83aa226a436c8ad03ba24da400c029011e227221fc43f10de2002422c02d108a246a400c1df120d1f4e22387d3005221a40ef88d710a2200446c83cd03a621b2433c02910d2077c46b885103a6219a437c10708bd1f4e0ec87d290db0af413c84ac90cf0034000827903891f4e3e98447005600a4138809490b70d24215485983ae21b23e9c02910de00ac3e983cd03a6025442c82bd04f212b44284859805221bc028804f057104f609e83a486770c1c18282cf05cd04f6024833b060e0c6c09e443f85ca10fa42ac47d02fe1152211c00d0002108a25dc02b0052019c04944b983f60e92256c84907490bee1b883a884fb0c7401f820084eb0a5c1d2412d83a60e6c014800d000209f413a84b5025a0bec17e84b8825b117c2568049005212ec09f812d112a076449144b9897207240e7884d1139214e09a819c90a321440ec81dd11a52146014886903aa219a24ac47102e21252426c1d903ba24aa424c00d00020b8c0e44847805a00a444688f902162442422c02d0052075c0ef888c90870414083889890830144027802b05720adc110825a907f0a9415381c4892f0a6c1d24473892e05c4239449182e2124241ec109020e23f241dc04d06610a3614680a89073015c01b483782ee18ea41ac29f0581100620884009063059c0cc482f805600a404a421d843a071a1a3c34702a120b60d7882b85960b6a414c2a105810f960d682da86870d0c20482dd067e0d1c1c9896302a10d0e1f2843302a20d0c1c94825861225e41d4481b835e1faa40cc321059a0c223f7c2790fdd205e07082de90230fe4114480f86260e92405c2a703fd20261bb83929007062449f470b81c21c0616582dc8df7247c46d8157121918be068810081b3008402240d781ae03641b3448580b2045c02244418176028221ec43d08550eb61658942870f0b7c1c2c94107250e0e015825686df12141854089866a0ecc219406181720184044418b8176062a1abc059008902fe0c4896a81630a9c01f80b680970e1c02583ad02de05d40b881730c5e0d5c05f84f9016217021abc17102ea05bc1c3838507060dbc1ab864d0c8a13b430c8649054206240a28281057e08f4154864312ba084c3278441059a1092317c6550b9602c428243ad8c5e0e1c02583ad0c6602fe0b48281012e066405f81908c5f0eb4025838702fe18bc05888088c5f05f40bf83990e02135a1d6c3ad02ee18cc1d6817702f61c0427543ad8db218bc313404b9006012c1d681770db2200c02583ad02ee18be0bf87010a290eb6385880300961bec1d68067070e0e141b7834b06a618bc30b863b0c4e061c192817902f60eac2d984eb088201cc1fa862d042618cc11782a1074a0c7418d862b036218d2385c80300960d2c1a9870b0c4e05e40bd85b309d60c5c1d282a10c651c2e401804b06960d4c0bf817d02ee14542e88317074a0a8436c46fb8dc605dc31e441f8c7a05f42f143998c660c060be85d88097202c0b48199070e06740c880c10df602fc0258127030601c440183ad06de0e6404c803706021c3c20f870a9017200c405817f1013146c0b483871011202e0b48803070e18cc404c199032203041cc82c2900f0a741624803900605a40b88175070e201c27c82810332064406082c2900f0eb4401816902e605c41c3836f033206740c181270322030437d85c1026a1a7434c841f864a107c1d5480382e205d40b784ed0c921c061408282875b0e1c1c183ad02e205d40b7864d09fa05a40cc819101821a5c37dc28107e70a8415f43ad870618dc0bf81770a3e1b740b4880307060e1437d871700ce0dbc03981990de2060c109822b07e624f438083ac90070e0c13086370e0e05fc28f828385420b12058c169033206740998191017602fc0588097012600ec14180368e030e1437d871705520aac3808707052a0b023ffc29d04751fee11082908fef0c8c1d547f586a60e923f9c21b047507361cf83a48387070c00381cc8fe300840fb819f03891fbe14b821b04791fb6216895e8fd70fd420382db068a08a23f2c21307ea08a23f0c36b0749097e043838d04bd1f7e0dd82428fb706fc173430d86460c323ecc42d072909161b582448fab0b4c16880148fa301cc11e459d826a066a24ec08f016511e623c8171093912de09a833c890b10bc20a430f85960c3a145c215051511860108042887f008c078443b81720184050443984fe0b0a02dc05b04bb007412e443186da0e921f4c2a507490f0e14f81fc841f0f0c1f4820e885304f402283151289109e060894a865f081c197436986d20e92211c2e50391068e0d181a106cd108610a81ab0451105e01180ec881f10c421344058862103a1f6c43b07d90f2621483c887fb10141fe43f9880a0fe2208c421082d10362108410881310842044349887e0d221f8c43f08190fa61f483f087b710e41ed434988460d2207fc02d01fd040e0168102820300b4080423d86da08f2148c39f05210a4e1cf8292851f0e7c147408980560222173c36b05cd090e1b68242847f0db411f423b86da08ea120c36d048100de0148036873b0da41ce401b80360ad221bc0330fdd) (ReplayFast.packedGroup 6 0x18e031828c818f137427281b109bd031616b801480670dc401940a38146031426980e309c9031606f80e109f5028e25e84cf01ca12fa050c2a11001023e1aa834f06b60d84034c0d3020101260108040805f216c1c9400b805e002c02481d9005600a40eb887c809300bc0ec800b005600a4024885e80a30a9c05b40498052002c01587d700920f3c224802f03a60144050839b027a21dc0348029005600b443a81d3001a00040e382e510e6041422f40698052002c01581d30fae00bc02880a1079e12e2024c00b00d2112401780510736074c12584ad005600a41e7800d000209e413888710392071421182d903de21cc02480a310ed0126014802b005a21d4082808f005200ac0168875020a012400083d307b20fbc073820d10be044c09589910081023e4c580fb039e1172028c1d90769013e0288337065900ce1db83a88017074c0058033088e09e4424824b0892002c047804f03a610fa047c00d011e01440f3408f8016003402884af03e607d40e9843f001501f607682e6809f013c4cc80f2801703d4199802f00d200a4062808f05c600240ea800b03260654452807d018e02ac220887e801700a400580c907ae0ec409888910226043a07ac02f00d200a401984490736074c11b81d51122226408c833a80fb00a41ea83e100fa21fc0a9818a818b00a4034844900660e6c42681d3000203143f3813d088e2244430829f090903160ea802e8147074c09e40338066019c41740a1801a00040fc823480d30764017c159005a00bc477806911e622ec051811d0142046c47681070092000402188270052106c1d282a108bd0286051811d104e00a420d83a503f20282051c8270052106c024800108520102050c1dd11e901a6019802f02b2013c00480690156028c05088b6814700cc0ac802f00d202ac01688ef13260f041d8810900920004020811302f604ba034c02d11de264c1dd83db078e01a4113802d11de04240e9800d0002002c0ee88d90846072447682d901ce044c08788f0805f028c06281590066074c01681dd018e0f541de83c9005e0ff407a899303f6245a07ac1fb124d0316224815903be077407c80a30066019c0e98049001a000411c80c5032e031c1ea813b07920f84058806900fa089c0a981c502d624dc140812c818b03e40ac81dd02ae00cc0e981df0472028c03380c50326096411382a500d202dc1e280f5134e25f41df880507be240a12cc1d30066056405181dd01f2055c0ef8239018a064c014841b00ce012400680010fc604ec18b80b1038a0e0c1d282a1088d055e014841b03a600b40068001108a20cc0ab8916847300a420d802b001a000440688dd11c2055e1cd883f027903164d480c504b2055c1ea810712660f2448181fb80d2089c21140f9814600cc033802b00520254130815903ba114c13c82710502113c228845504260dd411c8390814702ac0ac8049005600040ee80a3116a237402181f711bd028e00480ab009e05640ee84b50146074c024802d000203e442288bd122e010c0fd802d0052106c14c8833074903e602780ab001205640ee84b50146077c014841b03a612ec46288cd0ff2233c1cd8299027a230c08480f90882232a14cc00d00020a6411ac235038912ee0ac84bb009200040218041063a013c00480a3053200a420d81f707060e9225dc0490002010c020831d009e002405182990052106c0e9843f03f912d6055802908360124000881d116e23a425a8042889312ec01943fd91b6211c08388fe82b300a4015887b02b2221403f83e107aa031c0558029009e0024050888085830e340b241598052074c2238159115a076c45382c504970034000829d113505661308029088e013c004828102b20a5415080a3110105660148447110a1fa420d804900020b041d282a902b202ac4318043063a01020acc033005200ac43d802d111a031c1ea83c907c201a403e821302b2092c1fe8435072e11221e6c36104810b8e014888303aa221211bc1d510c1023e0ea889680670b8c11b8029006621bc44e4033806608dc0478850876b00ac01481d510f10b8e0ee81d9046e00cc495808f11a509162198396846f00cc0e98001001a09140e382e30052071411b83cd046a10fa122c2450066023c1da44b583f212e21dac3b503b200a442e81f710d50ed61da84b510ce111a25ac8b303ee23521dac245011e00ca1cac3b5072d09160198029048a08dc43281d911a109160e9839500520f2c122443f895a0e921cac1d3006600340008235038a07cc1ca81d912590e56014800d000208d40e281f3113d09261ba839484730ed4114403380660aa400584b50586092411c884503be077421f893684930aa416181d703b2092225ac4b503b2077c46b44b580522164434438383ba215a124c2a9070600ac014887d049212d211cc2a9070600ac01488ad10f6091c25a4033914607643e984470066228c0ef81d303ba08e449b48db824e042442348a38066111c3e981d30052228c45681db0472229a451c02903a6075c0ea8239115110f621e896e84730b1400680010472226e14f81c490030c5c1d244ad801a00041b6836b039100ce01987d3005212b404788a28fc7012409f44ad8fa6111c019880103a600a415e81d5011e09e41e587e3095a226a44cc0291122002c087831b062e0c1a426c0510052))) (q (ReplayFast.packedGroup 6 0x9843dc86b50fa61d5419387528d6b1ee4019864f82de1c32019c033087a061412c452186260cf2229c033087a14840c484528a431aec19386b888a71b7c19386dc84a7114c327418792de10f42158185030e24f435b85210d69093e12782530129096612c87088e331c6419387148fd71c3c0b8869c820b042c082888a840b0c4c1028339023d0816189836b0662044402982050026063c07983e9038908f6152821f002a01bc11e476d8f9a1db43c440838106026a3f4c72302ee1af2041c16b010602523f1c38d12d1030e142808501861f8c0c647b98f720e5c3e647b9885a0fd43dc89b50f111f9e0c286328fc7097c14247238eae1ce413487228edb09a43b647d7921e20f444a4655807e202a211c4230ca91f4e17187568f9f0a9405b428f85360a3a22dc17108b51f2e0b8870c8f8b0dcc3d546d9872625bc36c42fb8cbe19b4105869885c70b8c17d47b7830e25ca3d3c2a107491e96000800d0052072c0f247378e3e099c39b479f8c7e0f9616583e48f3b0854109879c8d9f0ddc1c245ef8d9e17ba044c3230112257a3c9c2a905850ee61dc819c8f2305f433a45eb835a205a10bc215042e1dfa16ac139033903161c4836705aa03122bfc2650f4d14561658514848b091416e451b8b2605f42bf44fb82fa1a0226cc31504010916204824480a3146c346403d807a01421e4c5eb09f50ea61e483a90f95039607284d88c1f183c0be86a089b313642e546cf82ee1b3a2f7c5ef0ca11e360bb86a08f170b2c18545ef82fa17ba3c3c2cd07020c843bec0f705d91006145830988020c223b4c3e702b912ae3b484ab0c951dae0d7865688bf117c321476982f2255a2f2c5e502fa1902095c373025620623b3c20303d11d8619183aa8dc7082c3b343a986421f121bec32306fa0ea2370c20303cd140e0d589508583021c16044ff800a004c0e243958a0613fa116c3950459056e0a0837702b51b661b986a68d7f1edc10a87868d7b1a6c32f82690cf1110635f82690d790ade22082b684c71b8436c82628dc31df43c382670eb91b6613282690ec111060bb844084c71dac13187a48d970dc41bb83730d951b5e190830a8d9f171c0bc86508d4702dc02b80948ca70dac407463986460bea20ec2a500e609ec121411d823a1072155c2ab05f518a6044896e8bd705f40bb85ea8c4b067c0f5434380ce0d0a2f9c073048517c607280e30af513fe27f86528bdb060428245e792820e422d6c0df0b59101620a840505d9001e18981e903d6081425b80068b930c5c25b453585960ba42d2449386e204ac1884385870a20aa205c1af105a2044205448584261e7a0d2c493034a1212249c17702fe124a22ec17f08b914ae09d81e88a0705dc28144fb89f61922290c32706f20ea228dc17d0c0914660d887ea8a2b03844a1450382fa17c227fc1790b9113ee0bc85c089cb13940bb817d0be513962e581790ca9137e2dd818109e51366071857e899f060427444bb830213ea1f8c3f1085512e6166869685930b241b98942896b05041c08348895b05dc27d44ab82fa17b2229c4530ca9124e0be84d8890b134c0bc84ec88f30dcc1c9407d863e0cf2003c013000e01f209dc04d027506960bd81a488e305f426f445f82fa179a22ec17d09c904ee09d83ba834b06042da407d834a067c03e445585ce0bfc0e24453864e1932228c17709f1113e0bf864888931fac3f6444789e205ec32044438362253a1edc215005d0bd61c482f487b30f6c1ec41c9839205dc0b886ce8883002c255443f82e21b82217c16f0c6510a60b886d8884705c4371441b82e21b5a0a8c14102a106e60dc8192881f05dc39d43ab86fa061c1d5425587120952017c2cd06e600ba16bc2cd06f20b5a171c2e308850ff6134876687df09a43b443df83520b9a1edc17f02ee14d21ecc50302f6194a1ebc20506590c36186837102550f3e216839685e30f3c17843d582fe15b21e9c379064a0ea201ac2cb01f5009e01a802687a31e4c192878a879f05fc0bb853687930c8c19387c0878f0c8c193878c878b0c8c19386a287831fac21643bf82fe14ba1dec16b01250eee102833c876f25b411843b582e21c621d8c13302490e6e0b7863c85af0b5c188438386421e42188c2cd064e0c421bdc3230065089e0d7895083df089c0f743378a0205ec32842f18a0a05ec32a42eb81d60b9a171c42f12dd0b5e2078414856f002c238429986e2250a0fac20d03e90a36325817b09f509f613e817f02ee14aa13ec4f302f6190a136c63b02ea140212cc707064e1c3a126c241049705fc0b8851a848318cc0ba84f8846f08dc11cc17102fe146211bc4f302ea18b211ac6a3064e1aaa113c17f0a4108360bb817f02e214520fdc37106ee18920fcc63502ea13ea0fac1d303e705ec0b784ea83df18e40ba84fe83a713b40ba8626839318fc0b78628838f13bc0ba8628832b21341d240bf86fa02fa069c37501a5064e153827c8317061c4ae41579042207c40a884b10260f44411835b06a6055a053c39f014e0044052805303da02ec0794063817a018a047c2f1011d056600b883882af0bac17a8478827b01cc120413182ee05c4249412f82e2127a096c277058904ae20a811d885e0e4a07dc0e305b903e6136823a81eb003c00180f081cf081c06082b681a70994109824c81930dfc1ba837b0f9d) (q (ReplayFast.packedGroup 6 0x8040198007022a020e1898007006626140198007021e037c0da80070105037e06f82a100a2193c3ab40df800e0c4c06f82a7040200cc00380df022b0b94153831306d606d4012c0250749037e0198007022a071407483130242020e189836b0036020c0a1805301bd07160da831306d60b8404289af074905b61698084822b014414d82a102da030c15081148243044409041b58626048c173818585a60442032c06b00c905b63b6824f079d043e01980070626043c00982e51359043e01980070626071400280eb1359032606487c481b319e44da868c806701441ca816d0066098406c800706260dac08787a7004a0d743ff410f806601440878184834305bc2d94185839209a422f413b8e6e09941348720812b00dc04a403385ee0dac189803300a2001c0c28947129206d409d825e830b0dac1898033092e0c4c028852b01b20144189836b0342061419e41cd855a0afa0d1c1710dd9061e0df8200830b25fc0c34033806601441ca408586260212019c05105ee13940618033040a0e9c0c2419782e21b520b6c0510791050e189836b074a0e7c25781e9036a0802087c17702de05e42d940df874a26cc05a40d9854a0a8406c80510fd103661508051054e0a9414d84e502860e5205dc183127d0146003831306d6014415087a7016a02dc05d899f0b390146003831306d6014415283a501be0c4c15280bb86d60e941ad802501b20b9a028c00706260dac02880bb074a036406fc135130d036605a80b70522105a05dc051000e02ec1898135024203a408840bb821e0362054c0bb01510366153829b05ee037c0cc818301b1037e153829b02ce05b406f87cc82db0a9c14d816c80a3001c189836b00a20e941ad82e7004b213405a80b7052201744cf802501e6067c00a416d86a6050e0a18398829b1b9413486ee8287257c21683f502e618042fe85f90842181208cc1eb05a2067c1734051854e0a6c1898007001a0bdc028819903060364087c10d0d79036606c81190f921c34087869a823305b44b9410f8d7e1f0c0a182d6821b05f40e640d98f9a0e5c21683f5073602be0b9899680a3059c17b80510672066c4c78330810b0014009845480a30c4c003800d05ee05b408688c0801b04d40924007801a0dac1898051054a0e941cf835b02321f6c003836b06260a941d2815903a10146006831302320bdc112829b05420a9c05780ad00a200840e28013011a0c4c14780d880a30c4c17b815905ce0d8c16882d3011a01440cc808f01360a143f18093010a0642046c1350222047a028c1eb02b2043c0288197067a0cc4029807b82ce0642028c2c7011e059c03d809504c2238c0a68051011a24fc0b6c25902e205cc2e0414d8746037e3658391085a0fd41cd817303450146028808d8c1616bc06f869a80a31b2c4b7842d03ee014410a8425029a05b4319407b82ce01ec04688e50eda1af4180831902fa182a18cc76d0d9625bc220842b02821da2180c3010d8e06243864301888206241804225862605641b583a506b60b9c18c87f101e625ec14883eb007e043c1ee411985ee00340ac8119054e089409a819b0626214c0b3819100a60cc425b424f87ea0e6c0b8824f0d0219940d5867487371bdc38186e708421bb21a9c7cb0d350896189822482330464189836b07ba0e92148c013001e0e7c054897b00a612bc0794225803e0a4210fc42302ee0e6a08ac115085104f610f813c834f0a944ad40ed854a17ca067c8a1124a042448a400d844a0a84006826105890036112800d06260dac06782e706b61e9a067c225034e0bdc0ac831306d6007c076800f019e0a843d383cb086e0d4c0b54497873e1e9a242c1010fc50816102897307290a4e1b581e6830b24fc0c281790bb1027604e80b285230114147c059009908960d383c8840b05bc0bc8204834f003417b831306d600fc0d385e305421e9c1ad839f05ce07ac08d8606813f0a6c04f41e7873e125a04fc225013e079c370829283cf0a6c147829103ce027c4a64217842e12143c041a7801a0bdc0ac831306d60b4417381a70bc61e9c1e582a1002205ac162835386a61274046897b088a0592303c1a10679178e06185dd82ee10ba229c07d127d069e18982d1001a0b9c08d803f06d60d7c0d383a505360eee1dd81e8834f0d940d34429927e05dc3f3400d85ee00321d1c6fb0d990ace1c5815306cd097e25787a6849f1a044da8692820b0414443883d11ed082632181710da507de33c81710ddd013641d833c801b00344dc804c8347178c30a86130c06181c30885cf028a0f6a026c00d06260dac0d187f1033e07dc06c804d095e0fa20a9c14702a5068e18981a3067908162ee83270bbd07360b885d883470034189836b004220ec02282a703430cc4029818f030f03cc1d24105820a1f5a006c2e50019054e0a48014801b00fc189836b001a1fc40cf82a5039a07aa08ac16f04b1030e2148648810707441d2400d86260dac00682a500e60e9407989b7016500361898021007e08140ac836b03a21e9c1d280ad015e0a6c1d18021007e071400981010342003401c8159022a0aa410480550186020a08ac1a90d6e061c0a981a3050a098c1598909123a045445741a383521adc0c381a100260fac12f824f0d6a068a0c3c1870e46114c3ab4187830e193a35bc76d0f711ad60a58087012a) (ReplayFast.packedGroup 6 0x9ae13584ad0a5d111e0b881770db911162bf8788888305f40b98634887705fc0be84bc883f107c25e817d097d107e0bf81810ae510463fd843b04ad02be057841e834306840b981710b6106862e6817d0c2d044e208863502e6170a042c085022606842da4431830210a60ba85b2884f05f426743f387e6108e2e381730c7510864da868e882f1cec1348724882305c40be85da880b15f40be858a8047007c01180b68403021c10043fd8b8a05cc31b43f382fa0962027c04f0b210b5616a85a6827b257c21683f5027a26d43cc43ef837610720cbc1970c890fae3a182650e7106fe13781be87d305bc0bb8634879f0a541d243c384f2201a1e0c3c102e205f42ba43c18b0205cc2b943b982e2164a1b6c36d073e086c1b34389935611ea1bac1710e0905260b8871280a30524028426b82f605fc325421983620e120ccc26b043106460cc8191018220a21b4c03f054e02d21a1c32304490026004843c80b3047c0918059027d018e15281e900e609e415f806301650ace0bf853e847b08f40bf81810b6d08f6277817d09b501b602c80468003000403640c5800203120f9c0010565071600087d4836b000411e41538002054a09bc001026d062600084268273000409c40558002015200ac001002904b6096852702fe18fa096c17702f613ba094c71d074e1c8203cc34503d900ae28c87d8805305c423d400b83621c7a000c1f3000205a4000802b08e5000600084590002116a004c2a907e500060058473025a07cc000816700510006000848f00f2112c0948487091e119c00480e3068504a6150848d109a0dac1d2831b08ca122c094837505f2122203cc00100f200a40b381f280f305fc233400984fe20ba000c27f00120aa41f980df0001002613f882f001201cc42a8809085624f403c81b5090101e64b28189038a11a2014c27f005100ae1408029805600a404c400984fe0a0c000c009000201e4417423b863608ea096c12d06d10dd61b9832102390da60af827f05fe1e92005c00b09290d96085888e825b0a74096435988ba12ec2e14243854a090a181c40d05450c06180830286a30fbc3c241db86ea076a197c277053a090a036c06d047d0b5613285aa84db111c0bb826c844705fc0be899c83fb038407185ca82f318540c08570809307fc02481fc814b02f4052405f84e6021c04b82d5001e088c02f817909090bce06e83b085db05ac04b42dd8abe09a42a342d5810e025c127801900f1086610c87fe80d30d8c034426d82fe14a20ecc35906a20d7c1b281d883bf09b40b8817f0a45076e1bb83710d8501d637e81710d1101b603680750029061e1bc818682f30e2416e4003801e000a089c11302f1032618a83c281730e3c064400d862e003204fc0b912ed023618b808c8007000c04f41d780e61f3a064c3710191057e14f815e8397076c0eb81ca83b721b40ed81df114d0ae60f18192852f09ec3ef40fd87820e5a03dc317026a01ec00640f9854a03e2055c0ab03dd036e07e80da83d309e40f4427584d21082100c27104ad037e14e80de83ef0a7c162419584d209d20c3c2cd064e0bb20b1c2ff000d03c613580e7855a0b0a034c06902c501ee07780f1062e2702016c207018200cc016829700f60b52027c1710b3d00b606080e7016a02dc4cf8183040e0da401682b903220e344208261063e061c4b981f6805b039c01980b7005a0cbc19c83b8805b0304019802d00560bcc027835104020642027c0e7009e06521b4c0e7009e0da214dc2070661039e14d82a101cd067e101819e868f06c432c4045862e011216ec27304b50b6e20383e3068e0b720f6c1b105b5067e0cf81ec879b0c441668404837f08640df43b186360b9a1d3c26508850e8e1c2839b8352064a1a5c34b0fe9083e0b9863283bb0c7432a40d181a225d409141d981ae04420eac039016d072e0ea81d9115105e6042817302f2189a06ac1710ba902160bb817d02e21742009c01301aa02140e540378b1a05c42cd403183ba083c018401d803a00da1ccc2a102bd0e560c1815a86a7084c132822a86130a7413b87de850f0c24143432d863a2512192c07301610c6618d87e085d70c6c0e082ea8087048c02c8042861706c441543038b121a5407085c085eb0bd418143018be216b430442a387021df211dc36d07d106fe15181bf047509d60d58448808b0db41cf8274802f005c02242e18bb616cc071857485af20b413485e6856f0c8c1854297840e0cb207cc21901f10a4614e843084bf0e3c183425982e2178207fc50f099a03dc2b340d181a203fa047c08f088a0b9a127c0870131091e1928802845f0c8c166836f12dd0896208878a81770c8c05d819b024e18a209ec2650279081620383f505be053c117407f848e01fa100c16702c507de251847c830f061c24041f383e6124423641f382ee05bc23441e9854a1f420e2c17f089906d60bf8456830f05c4253411d823a0cd20a1c4130f1504f64af87e50859048618d83cd05cd04560bb81f2821f0a5c3f9403183ba00c2075c40705bd037e13c82be81070ff43c1405780720ec2028c08102c5011602b8044806703040c74007800e0c4c04182a5030e014415b8033000e037c0da80e9010603ac152813c81bf00cc0418007054a06dc189836b05ca04941d2805b073e07ac0e8408385ee001c04182a70626)))) (q (q (ReplayFast.packedGroup 6 0x101c4ac83aa805f030c030801101f200bc13e826d06ee0e4c216840706160ba2017c377072610ac49e842d0826101c13882a107320afc154818b005e04a43bd882d0eb504a61bb8393085a101c185878c81f30c5c0618061002225640cc80f9021f189408740f1852a0ab420840cb88f20b3419383030865030e09480f100220184138837704fa09b40a280cb018604b413481ab072210b41fa89b50276082c49d413b86ee0e44219840d071e05ac42782f70ca604ec14a817f0c8d030e17c82ff06ee0e4c219840d0185051613e8377043104a603080f100220ddc1c781290732001c1c98271085a0fd4209814502a2052c39a87410e9e09d439441518e7e1c9c39982750e99052e215893d0f260df2069c0d30e7d0516156822104aa0512069c6510e9a034c3ac4145887e20640a2412980c203c41bb81290e621cac16b83990e3904a603082a101e2004413883770732070c005873b082e1c940d582bf055a1d9c49c400b870a06b400540f180c200440cc81a912b21b3c065831b036e03c40f5810f85220634079406187920184177820d00c3177403040b382de05dc316406180c200444ac838f0e460ddc087839301d20be44ac838f0e4610ac094864901661d4a094c433081a25641e6410f86ee1d441c982cb085a101c08781ed0e5d043e29a864281f309bc1bb810f035205dc1c2828c81a70b3410a84b480c317740428061041902ce16684b5042a1d22030c377072210b41fa842b00c2004405980d301d203e410a89b506920b340a282f9039206ac32081710da103e620d864681d30c6c14940c58866103421683f507c60dac033806b00e208c41158955035208441a280f9073e07141d880dd01d2052c062815104a6193207cc64702a2071417940b392b20822030c01106ee018405980cb04fa00ac13640b387d20ddc1c8842d080e03e2030c01112b209ac1bb8129072100460ea8011030e02cc03082ed042605ec13e826509e9084e030821d04ca09a41cc865a80c307a4030865f07de0bba030c2670d050046059811500c2061c059838f06a600442f7845b09c900460598187052e018400881d5071e0d4c1a080b100ce0d5c109839b04590d5e343845b0d1505561bb8393085624f40aa812b08a90d0633f845b0d01004614b818701660d5c0ea834105fe0ef41bb8393085a0fd41ef82f700210f7e0bd84f50a0613ba1dec17b09e50d5e0598187052e01840ea83b706ee0e4c215893d085a0fd41c7840b077a0d5c22d868b0cca140c34043578d0e0d5c33f43bd84fe05ac17c8155065611541908930876f0e3c1a9c399000d0a16172819283a700fc464406183a60e3c14b828506ee0e4c21683f503aa19e4341835300ce05ac04b806111cd0d5e281866283a7074c0c380b302ee0be40b7863b06ee12e41c9842d08261b5c34b41d3876e061c1bb80b3072610cc20681d506ae0bdc0bd81d309dd0ede092818680230ddc1c9842b07f610cc20686670cd2195c008867086af0bfc0c34125871e058a02dc15900b604921a0c17b08cd0a5e0598187052e0bb604a8114852f075421780b283a713d427e81d3097d090e1f78006843b19dc1338659073207a62258678830f061c1f441d582ee02ca0cbc41d04bd061e1bb8393025310b4209830e818704a40bf80c30ca104ee26181870a6102ce05980768253130c29987870a61030e2c187870c9902de15080b7007602c40f48279043a090a059c0c306ee0e4c21683f50252025414b819702760bb415080b3071e001c04a813b010a01841bb838f063602c40ea835706821c843a3820b0e590d061fa8213129e0d041ef435782c20ef21a0c2c701a61092176c377072610b41fa806706a60edc3908645035206ac0be872d032617a20cbc2a1071e09fc1ab806706a6065a14bc209012b0a840398279052e02cc121806103821a8c04a412986ee0e4c21683ff080e030c223844f05da04a40588084825304ec1fa812906810bb606182a106ee0e4c216840707fe111c22780b300c20e3c13f82ec889f0ddc1c9842d08260fd4033830f08b9111e0f4807304f21fbc1088243035220ac3a5840f8f260a221e6c2ff0e7e169417c87870e790d0639d87450e4a140c398412987ea101c1e6834102510f3639583e50e3d0efe0d4806704850eae0cc81a910560ba2177c17b08a10836227852c81a7050406941b98372001a0c3c0f7030e14da0e9c2cd01ee073c1774077841a074a037c07700de0712174c177051903e641581a905960ddc1d580f9077e0ba432443bf8b4a00ac2d143ab85960eac174879f0c810eae2d183e50b41094e2c18253054508d6388802b0dd5055611a83ab0d550516223864c81a7051431340cb877e192a008c21306ee0042017c30f081d0046166802f039e0bbc0aa80d2800b032c00240038022000a009c32707990016002801288cf13b4280845b0a090eb61d6847a881719cc320861d08b619d21a0c2d70682102a232c67f02e21bd222fc17302fa18ea13bc2770505103e207867a887f117c21f865088bf05bc41b43e987d21b6c0b8864a88bb1d141a9873a88b70c8c3db445588f619343b086a686af0bb403080b2846b08d423d411b82360d5a218c43108aa134a22cc67d04ca1a1222bc2650f5111560b984ea889b05fc238444b84ca1a0a213c17f084e1352224c79d0451) (q (ReplayFast.packedGroup 6 0xc1419581e100da242a0eac001001605b418d836b011a061c08c805706ee0e4421583e702b61e9c0928377072210b40a081d503520ec416382cf084a0ddc1c88433081a07ac10a878483d71efc3de80f10f75045608a877683ab0ddc1c8842d07ea1e144da87b482b70d6c07983b1030609740ad83cb0fba268c2014155885a0fd437f89b50ddd05360a682f902a9074e18d82d3038a00ec4d64187830e05b20e1c171021d061e074800082db02340be808d02da002c0b880af0176177a0b6c12504b20232092c125000103de0be89b0811b0234000800b01ee04f423d82fb05f207b20a5c4210cfd04f618d805706d61e9c062812b86b604641d8825d03a103de04680f6820716e40b9862a81ef002c23d80af0176108a046c001071e090c005816d011a0bdc23d86d9086602bc1fe840d01e1032e13082828167083c2e0400d82da0232000c12b000200340b681f5011a0662006c001025605b40fa808d0166003421340b3801a04ac000816d03ea02340f5400d83ea0004095816d001a0234218400d849604ac17b800103ea032c0a581f5000204ac17f8377072210b40bf842b07ce0fd417b816d02060c4c1b580c5038604d40068159030e02cc138813d01ee0e542ce413d8aa215040d5813c830f131c26281ab030d070e0be84db041206ac26e414b86ee0e440bf842b07ce13442b680f702fa056c27381830b39032e17b826902fe0bfc2a084c50a86032c16e412b83be052c0e1817f0c3a11ec0bf81d3025618820e9c2f90416186a0e1c5130a16070c095851083870be410585088297070c0bf800103a60ddc1c98433081a156c2a4814b05f2082c29d41d383860ddc1c9842d02fe074c219840d07ea0dac0ea84c70aa605f43c384dd0aa20c6c16782f9018a0ec429c854d035205aa0eac1c302fe07540f781c306ee0e4c0bf8433081a1e1c0b8851f059e0be40e1837702e205f40bf81d309ae0ec40d48393085a0ffc1fa836b06360314105853d042a26d4130840e83a7070c0bf854f03a6070c1bb839302fe10cc20685690f0e159c17c820b0a7d070e10384f908f6081c0e9813b02ea08640e1866c840f11ec103820d027608740ba8219030205d41c7833b063616ca103c21308f60ddc106813b040e087627884fd04160be42774207835205d4103821985f218da103c3930002060421683f506d608642dc8657063609a4062820684330e4c0c0842d02ea0ffc1b585b306360314105828b0cb9084e000847b0b0e199c09d867d05f2082c32c4209833205fc0be80c5041108460bf81710a0d083625f81750b0108264da84e0840f199c4da866a837f08f4134819881ff16fc0c084f6800303fc0dd81bf07620d8416882d3000107b634c813b0d2d07ae26785b0800309ec00041d383a6162207fc1bf03ea0f0c0f581ed05ee04d40cd8183040e0ddc1c9842b07ce056c0bf80fe840f05fc28741ed83d607b41e1817f0a9d07b60f583c305660f0c0f5820b02fe15aa0f5c3c3048107560b884c083a705fc26641c9831a13720dfc1c9037e10a426941c982fa10c20e1c20b0cbd06fe1e1817f09c506e61118430835f0e3c1824199889a137a0c6c18102fe16e20c5c9b50ac9061e26589b509910166317805882f70e34161825100660592036c3a90f65011e023883b00d905ae13489b482ab1c1c09d87088237007c08d41518de21bcc37a813b0d61052e26485590f0e14320a2c2350de504ee40483f10f0d01b6036833c825b0c2418241298efe1e3c0e7875e822b26d43b94041851e0102087c6ef04ca1be207cc2070575039e38c871a81a7034c1e383d081a71e5c1c187948087010c08f40c5873e0f3a00cc0190569030e0d681af0bf502de15882af0271004e1c080f7002502ce05988431112042448040b392260d9447d409586460c843d5407986420eba03bc073016d01864ac80948017002c030861902e21aba030c17702de185a017c27b03760b9c1b0823e8017002c1c4401180f20812005c085001601dc1bb802f072610ac49e80c2801700bc005801100c206fc03b80b30bba09c407340b386ee0e4c2168177085624f41fa80b102aa019c17c80b30d021d8433f40b3818a1d8433280b30d25031634780b30cc501de06281a5024a01da062c00b005e01dc1c781b9022901de0428061801600bc08a837707460fa2017c08500ee0044030802f04e20ddc07c8392805f002c153802f018a0e7c18c40c5818a00440058061005e0e3c0df80d305f21c8c0b581d2818b0ddc008800b005e043c1c98261018a02c2087c1bf041103e621f814b043d034e1bb83930856034c095875280c30214017838f02c601da017c011001600bc008800b041a0ddc0178393085a1d44203839b105500be13881f680170044030802f001609c41bb84e50bde052c1c9400b805e0694030802f002209c41bb82a1057e0aa40058393085624f40c584e480170e3c1cc800712b20ddc2f2800b095503c616683270545030e0bb83370ec20bc2017c0c3005e0ddc1c9842b127a087c3b0843e805f00bc18d837701860e4c21683ff00220184138838f06a603c407c827d02f605dc14584f681f3043c0cc40b384d22552017c01100c2030c1bb8393085a03e401780b302ee0ddc1c9842b127a04a433a87610ce504a61bb8393085624f42168407061604a43b0869e81f3) (ReplayFast.packedGroup 6 0x4001851b006f25bc216841f080a00cc0be85870b0a032c28c4033880e15dc2b98579002306c40084021868a0812005c00b006609e4141802102fa17b2010c27905060082019c00b0002183c0fe80370066205c27d81b10f2100de2e785ff0c060ddc0d8838680671024219802f872605f40fd4027880e05f401382de8043266c273400b800600044b7842d080e002c010844102fa205c1cc8027804e1dac33340278bd60d1a010c00b12c225bc2168399080e008400e85f504d2206a010c5bb0bee038c06182de803b06c40ca82df01c616da005c00b12de10b4203835902fa005640b8181033206c4278400b92de10b41fa840712a6002c0cc827f003205fc0c68015074e0a540e685bc8033028c06382de802b25bc21683ff02fe03fc10a8289055210e2005c96f085a06fc0cc881b0479000e03181b880030004005802f059e0ec418d82f900060bac0db836b0032046400a805b03a208ea001c00b059e00bc1d8831b05f20bdc00184ff135a008406c8043023e00e409f4019873e086c0f9400b802a0074017800b037601ba005c015005e00740008027005e0c6c01b80030002016400e800b04c2006401d81bd0366054c019403b8f460fac222817700f1002e00a802f003a0004005802787620d6c18c83b105a60d8c1b0831b004e071403280ad1359002e0178015003206a40054033810e095c01982c0801703a40058396806f0bfc00e4019802a0e3c01b801900e604b200cc015005e013c000803700ae000c00c826105860aa405c8393085624f421f803b043d006618d82a100a2006201dc2e307a618e422b80d2803301641d8835506c6009c0e2806b0102027400c4027807601c40134057800600dc027827f05860aa421f821f06f60e22028c087071a06f40d9815304fe0c6c12d805902f5013e0d78037876e0052017c0030109007600a838f02c60c1200cc18f02c900560fa800380060be4001801507de007200ac001003a000c1cc802f00d20c6c00c8183002a049c074803700a206a404180b9072210b4219842b07ea0ecc49e804e80a30c6c0b382e7011e0d5402881d2809f02e403689b5129e11243d087f70f3500de0b3836b04e60e34043805700c2017a00ac00100d20c6c017801d02ce000c1cc8015023e076442587e303c6078405c8037020a0b5201bc391019e10b42c78413006e206402740838f461114087817100f311ec117845880db034c19a846480d300740018399016500be17f8002803b000c17c8003003a00040b3802f063606e2017c27b03760dac01782e706aa018404581e4802b0c6c00a811e80c30d841ad806880bf078c173401d811a049c0008003003a0bfc00780b903be04740f780d304ca025200ec1b900060be40468135024e00741b8837307aa1a9a00ec391086607bc0ef83b301760cd4190807902ea1c5a00cc831000100560c283b0801f059c02f400380060984000838f011a0064003828301060c6c099833b003a01840e081b700da045c0da800f0029020e001826100320e3c00382830002005c1c78351010602ec3b6401782ce01cc0eb80170135000e00c808d00020e3c003808901ae0c6c099833b003a000c049401583a6005404b830480db0c6c19d8133003a01b4182409382ce01cc0d3809f0125000e18d833b036e07041b5839f0006086c0e981f3060902261c78019000e0234093836b01ae0c6c099833b003a06a427f80db03ce02243f540f782e21c3a044c95f085a0fb41fa81150112042a06dc31b06d61e9c08883dc81af0e3c00c8007011a049c1f980af0112026607b847a8033023400080db059e06e409983b108c2007400c806d8636048c16783b107160dac17581b702a626b41b6811903a201b406b401983720c6c06d82cf07620234099846101b2048a006c087001a09c400c809881b702341c781b9026a0c1206cc4ff0221025e0a380da801b09c4006408d93120002036c23307490186130826300af059c127400d810e025a005c0d902e20552000c00d0002187c0b886b280030004005836b054201b4030831b074a015c095406d801a000407481a080c30684006c001071e0184046800d048601b2085c47b0dc605c4375406d8216013a006c00b00da0234030800d0217048417c810a801b0034027411586a207c408a4121824205c42c441218b2e082c2ca410b806e166412383b88167043405940d9885a0fd406c408d800201b409e800a80db0f04030c37700020234036800b00c2061c086831b00ae04641c9842b07ce056c11d406f854a0ec4037812080c30004030806d811a0ddc000836b02da0c6c0c3800b0232015c036810b072610ac1f3815b0f4e05c40a6410b824a061c0368261000202340a0828306a20be409d8171021504ee3e387b507b61f02036c16d024a023403683b1059e04ec0b8815082770ddc1c8842d011a05040b6806d07620b1c21282cf06d60c6c0c381190002002c02b842b07ce056c0ea87a7042a1ecc09d87b082170be40a8406d83aa061c000800b02da0c6c1b5808d0232015c1bb839108560f9c0ad87a7024a0c6c000800b00ae0974036810b05f21dc4105875c82170e3c182832b01a6078408e88b10216242a036c1a9072210b420983f5045226d41a2806d0eea0adc3bc406d83520e4421683f5136a08c41c7814f00da0be4105876280db))) (q (q (ReplayFast.packedGroup 6 0x7e17e82f7002a00341898163008e007c05288b8803f005c07c82f70011005e17b8017016e0c4c14d833c802f007c15782b1062604dc00b82f70099005e15782b100a9005600a8017000f007417e82ff000e0f6200ac2fd002e007418982f700320dac01087a7026a00540734021863e0bfc006876701e6030417e818f05ee006400380e70b92005200ec2ff001a000400e811b00360d3200ec36b003a04d405081f4803b0034000836b06261e9c00d82e50ca60af40e5823c802f0c7c290401582f20c9c0ba856e801f00543d6400d85fa0d4c41a829f06260dac00782f7018a0e941a5835d06b60d7c00e8017033e0032007c29f06260dac1d2801d001d007e17e81630349005616680150f5e0c9c412401586f20dfc3d7400f862a0b9417b84d9003e0102006c31503fe0a3c02440038846000c355896f085624f431d800d0d1e0b8c40182ab0552188c34c82010d0d000e355896f085a0fd400180210cfe003400782f90cc609a40a581ab0ce600540ef400d80060dac34c845f018a0c6c2e340038d321a7c0018687004219fc1328249085a0fd400682270cc500360018687004219fc132869f049210b41fa844302be19ca001c69f0d3210fc0018167001900861e18698803b00540538156802b0a14153836b007e0c6c058836900ba00540e2802505cd006638a81710d49005e1b582e707420d9a002c313011e0014080400d84e20a0c0064011859a0a1a006c3c30019003e1e2847a8013014c19840038012000c0078325002d003e0048003002e003c1a7835b0659003e0048003002e00fc18e8019001e0e3c16c801d0022034417a83d703b9007601f83070572007421b87fd065900760f08192803300fc15380b51342167200bc00f0132005c216896f005e183200bc2d9080e0c04380401580e200f2008c1c303d1003e00780210005003e004800303ee20d413082a90022003c1cb842d080e05f400a87011361005616c80e505c202fc0134011807e167401685c8801f002400181f704c207ec1c8842d080e20d418a82a708f606440a1882b093a0c7c0d480bd067a0064064400380060374004801504c2007400780110012250c4ac81da80230cfc1c9842d05b60efc075400f803a005c0b886e9003a000c06e801702e2003c19f8393085a0044377400f8532003a00ec01504c2000c06e800903f60e4c216840705be06a4076800301ba07ec1c9842d080e0b7c00a826100120a0c33681b10cf1005600180dd002a0e5c216840705be00740d4800905b2065a00ec00301ba0b641cb842d003a091419f8171080e1c040a2401d800603741cb842d080e1c0423d401780120b6400b801580120b6400e8003002a03d409a8045033602a40d3401d8666007409a8003033603740c180230fd60dc44b7893f087a10b4215840707ce1c0423d86c502820b240ae832908320f8403f84b3005612c2011c01d026a00240cd800305b20a84011807b007217240c48828803b0b6400ac0ef000500260fa8015001200d200ac015001306e44b7843303de0d0c0ef8009063a0072010c2d90041009e0b885cc8043057c12f4019840604e2007c94306ee1b22004c00902fe002400780dd02ea0eb41bb86168013006400780dd001100662748377001e03741d6400f800607d2006c00f001a0672004c009072610b4203870103dd00261bb82108007000c00c80f70011000e01b8027000200840014027806e00cc00c8009034605c401386f6806f0064004803582fe05c4292403380320024000814880330024000801906ea25bc216840702e2166401a8708804309dc03b4019806600641264011880e004200cc00900020f0c00c802102e205fc28b402192de10b4203817f02e208e426080fb0362008200cc17102fe1472004c0090d3a006400480010cea1a840318681004f06c406580fc8033002400ac50502ea18f2004c00900060054013803708f60064336896f085a101c41581a908260b2c1f282b7083a198a00cc96f085a101c00c866c806f000c00480150067009c0008017871e005a013c003026a0c5c0cd818308a500564b7842d08f6009c23d82cb0029009e4b78433062e007609a807d044900661858678802b104c15b81de801713c40ba862a8013000c00480010d2a002c000838f002a005e1cc8306802b04d44c4400980021a54000866f000600040058009050609fc34f820b0cc10026150859d10a6060c4d0849d0011002e00081f8800702bc021800b002a000c0be80d5003205f42bd81b902fa25bc216840702e2038c16f81ad002e174a00cc06302fa072421d817d12de10b420380e305b60b7c0bf8067035206b419784da800700540218019000616244b7842d080e1c2c23d40038006005200cc0030b81005e13d8016802b002c4b7842d0086000400a817d006605f44b7842d080e05c407182df0bae06c42ea401592de10b42038019002a00742c2803b0b0d00764b7842d02e6101c40b862d0362040a00ac019002a25bc216803701c20e640134019802a25bc21684070b7216ec2b9801d073200ea00ac96f085a101c20f801502fa05fc00c401592de10b402784070029013e4b7842d07ea101c2dc85bb074e007400785bc808700044b080010881002e1e080af0002044c1b8800b02fa145423d400b801604342e0403b83620c0416f400b8016) (ReplayFast.packedGroup 4 0x62a009c54102d61582008c2cd064e001429e826906de259a007c01505ee0bf40048007001a00640078163002215bc2aa85450aba158c0d58311082a0fdc002401185fa003c17b80150032005c05580110b52004c360401180220c9c1668400802f0bf417b8001002a00240038017040204a200bc00905fa0bdc00c800f002e0c9c166801b08021d9200dc2fd05ee000400c8007039e080403a4017876a11ea007c2fd02c615c40bf86ac800b26d413082c28003003c0028339001a0c4c1dd800105ee0bf449488ab002e24640848462800b000400a82f705fa00341898333067a001400d801d123200c43128916803b00741728625120a041c231401d806224d408c811b1199006e0068313067a003c45581190236218a00bc62f1241000600d8017001a00041728333006224d200dc00d00020c4c1dd80cd023622fa00bc00d0002003c1898017077603344494017801e22aa00ac00701bd00460bf8690801f002418982f7001e058400d804c801f001c1618091001a0c4c08c800902b2231a004c439000f00343b38007018203cc00482bd0ca5002600382f700120c4c19e82fd000e0bdc00480bd002e0bfc00a82a9003a0064162800f053a085c00881cf11d5001e00b80f9003e172418980070041004600c876f00221d92010c0f90679)) (q (ReplayFast.packedGroup 3 0xc34002c0050019003e014849e801b04c4237816f08d5002e24d817108ed002600684a8800b00140058281001100360b88482801711fc0b884a4801305a4025839c8007000c354400782e211d2002c47502e21262000c36b0626031400881ef00220034007801505ee0024003800102ea05fc0028637085a11e2002c3f5046e071c005863103560012008c2fd02c50006007801505ee0bf40b180010ab2124c2af400185fa058c006800f0002005417b8009000e00441fc843512de15b416e89668023004400981ab0a8e124c2a040138aae14e4263855104d2073c4b3854b0866103407882010a150046009801105ba) (ReplayFast.packedGroup 1 0x14000896f001100060068001085a003c0054001802205c4002838f0006000400340118942000424c400f88260c3c007400d801a04bc23d800d8012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14827 : (runProg 6 (evenMask 217) (s14827,get4 s14827 0) p14827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h28 h30 h40 h48 h64 h76 h80 h84 h87 h90 h93 h99 h104 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u23 := (R u7 (R u5 Z309 5) 7)
  have u39 := (R u7 (R u5 Z310 5) 7)
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have good : Claims4 f s14827 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6142 u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1976 u104 104),Z3738,(R Z5270 u48 48)⟩,⟨⟨(R u76 Z522 76),(R (R Z6772 u13 13) u99 99),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u76 Z2287 76),(R (R Z4310 u90 90) u127 127),(R (R Z5381 u90 90) u127 127)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z7518,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u116 Z2709 116),(R Z4949 u90 90),(R Z5561 u93 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R u57 Z3033 57),(R (R (R Z5074 u84 84) u90 90) u93 93),Z5766⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6272 u13 13) u37 37),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z2121 121),Z3830,(R Z5322 u90 90)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z6844 u28 28),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R u126 Z2390 126),(R (R u5 Z4411 5) u93 93),(R (R Z5407 u90 90) u127 127)⟩,⟨⟨(R Z1126 u94 94),(R (R (R Z7667 u21 21) u37 37) u99 99),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2826,(R (R Z4975 u93 93) u117 117),Z5589⟩,⟨(R u65 Z1694 65),(R u126 Z3197 126),(R Z5115 u84 84),(R Z5795 u127 127)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6484 u21 21),(R Z294 u69 69),(R Z294 u69 69)⟩,Z2187,Z3882,(R Z5341 u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z6981 u6 6) u21 21),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z4907 u84 84) u93 93),Z5471⟩,⟨(R u57 Z1239 57),(R u57 Z2940 57),Z4997,(R Z5616 u127 127)⟩,⟨Z1758,Z3357,(R (R Z5201 u48 48) u90 90),(R Z5844 u48 48)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z6723 u6 6),(R u65 Z424 65),(R u65 Z424 65)⟩,Z2242,(R (R u5 Z4171 5) u84 84),(R Z5357 u90 90)⟩,⟨⟨Z877,(R Z7274 u99 99),Z877,Z877⟩,(R u116 Z2589 116),Z4929,(R Z5518 u93 93)⟩,⟨Z1384,(R u121 Z2961 121),Z5031,(R Z5673 u48 48)⟩,⟨(R u116 Z1858 116),Z3550,(R Z5232 u93 93),Z5988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6192,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z2024 u99 99) u104 104),Z3780,(R Z5292 u48 48)⟩,⟨⟨Z545,Z6802,Z545,Z545⟩,(R (R (R Z2318 u13 13) u46 46) u61 61),Z4350,(R Z5388 u90 90)⟩,⟨⟨Z976,Z7561,Z976,Z976⟩,(R (R (R Z2740 u37 37) u54 54) u61 61),Z4954,(R (R (R Z5568 u48 48) u93 93) u117 117)⟩,⟨Z1566,(R u121 Z3058 121),(R (R (R Z5081 u48 48) u84 84) u90 90),(R (R Z5773 u48 48) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z6328 u37 37) u80 80),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z2157 u46 46) u58 58),Z3854,(R (R Z5328 u90 90) u93 93)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6859,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z2401,(R (R (R u5 Z4419 5) u93 93) u127 127),(R Z5415 u90 90)⟩,⟨⟨Z1195,(R (R Z7712 u37 37) u99 99),Z1195,Z1195⟩,(R (R Z2848 u23 23) u39 39),Z4980,(R Z5597 u127 127)⟩,⟨Z1712,(R (R Z3232 u61 61) u64 64),(R Z5155 u84 84),(R Z5807 u117 117)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z6512 u37 37),(R u71 Z319 71),(R u71 Z319 71)⟩,Z2207,(R u5 Z3967 5),(R (R Z5345 u48 48) u90 90)⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R Z6997 u6 6) u28 28),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,(R u57 Z2509 57),(R Z4911 u84 84),(R (R Z5493 u48 48) u127 127)⟩,⟨(R u121 Z1277 121),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5002,(R Z5625 u48 48)⟩,⟨Z1762,Z3415,(R Z5206 u90 90),(R (R Z5848 u48 48) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z462 u2 2) u9 9) u12 12),(R Z6741 u99 99),(R (R (R Z462 u2 2) u9 9) u12 12),(R (R (R Z462 u2 2) u9 9) u12 12)⟩,Z2256,(R (R Z4258 u90 90) u93 93),(R Z5364 u90 90)⟩,⟨⟨Z897,(R (R Z7370 u13 13) u99 99),Z897,Z897⟩,Z2613,(R Z4937 u90 90),(R (R Z5535 u48 48) u93 93)⟩,⟨(R u76 Z1439 76),(R u126 (R u121 Z2992 121) 126),(R (R Z5038 u48 48) u117 117),(R Z5690 u48 48)⟩,⟨(R (R Z1921 u69 69) u117 117),Z3613,Z5238,(R Z6002 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6212 u37 37),(R u65 Z32 65),(R u65 Z32 65)⟩,Z2083,Z3789,(R Z5306 u127 127)⟩,⟨⟨(R u76 Z592 76),(R Z6821 u21 21),(R u76 Z592 76),(R u76 Z592 76)⟩,Z2344,(R Z4370 u93 93),(R Z5395 u90 90)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z7581 u99 99),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,(R (R (R Z2745 u21 21) u37 37) u61 61),Z4961,(R (R Z5573 u93 93) u117 117)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5085 u84 84) u90 90),(R Z5782 u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R Z6404 u21 21),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,(R (R Z2162 u46 46) u58 58),Z3861,(R (R Z5332 u90 90) u93 93)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6880,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z2434,(R (R u5 Z4539 5) u117 117),(R Z5421 u93 93)⟩,⟨⟨(R (R Z1206 u8 8) u23 23),(R Z7765 u28 28),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z4986,Z5602⟩,⟨Z1729,Z3326,(R Z5193 u90 90),(R Z5818 u48 48)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z6576 u99 99),(R u71 Z329 71),(R u71 Z329 71)⟩,Z2228,Z4086,(R Z5349 u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R Z7130 u28 28) u99 99),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2541 121),(R (R Z4920 u84 84) u127 127),(R Z5510 u93 93)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2953 121),Z5007,(R Z5632 u48 48)⟩,⟨(R (R Z1790 u3 3) u39 39),Z3427,(R Z5222 u93 93),(R Z5956 u6 6)⟩⟩,⟨⟨⟨(R u76 Z477 76),(R Z6749 u80 80),(R u76 Z477 76),(R u76 Z477 76)⟩,(R u76 Z2275 76),(R Z4266 u90 90),(R Z5368 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z7427 u21 21) u80 80) u99 99),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u116 Z2643 116),(R Z4941 u90 90),(R Z5546 u93 93)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R u57 Z3019 57),(R Z5056 u127 127),(R Z5710 u48 48)⟩,⟨(R (R (R (R Z1949 u6 6) u37 37) u46 46) u54 54),Z3696,Z5245,(R Z6036 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z6256 u13 13) u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z2112 121),Z3821,(R Z5314 u90 90)⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z6835,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,(R u126 Z2382 126),(R (R (R u5 Z4395 5) u48 48) u93 93),(R (R Z5400 u48 48) u90 90)⟩,⟨⟨Z1108,(R (R Z7612 u37 37) u99 99),Z1108,Z1108⟩,(R u126 Z2815 126),(R Z4969 u93 93),(R (R Z5582 u93 93) u117 117)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R u116 Z3105 116),(R (R (R Z5108 u48 48) u84 84) u93 93),Z5791⟩⟩,⟨⟨⟨Z287,(R Z6452 u21 21),Z287,Z287⟩,Z2180,Z3868,(R (R (R Z5336 u90 90) u93 93) u117 117)⟩,⟨⟨(R u71 Z742 71),(R (R Z6931 u6 6) u13 13),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2452 u127 127),(R Z4654 u48 48),Z5438⟩,⟨⟨Z1228,(R Z7804 u37 37),Z1228,Z1228⟩,(R u116 Z2911 116),Z4991,(R Z5610 u48 48)⟩,⟨Z1750,Z3351,(R Z5197 u90 90),(R (R Z5822 u48 48) u127 127)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z6660 u37 37),(R u71 Z363 71),(R u71 Z363 71)⟩,Z2238,(R (R Z4126 u84 84) u90 90),(R Z5353 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z7155 u99 99),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2560,Z4924,(R (R Z5514 u48 48) u93 93)⟩,⟨Z1361,(R u121 Z2957 121),Z5016,Z5644⟩,⟨(R u40 Z1825 40),Z3488,(R (R Z5228 u48 48) u93 93),Z5964⟩⟩,⟨⟨⟨(R Z491 u90 90),Z6756,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u76 Z2281 76),(R (R u5 Z4295 5) u90 90),(R (R Z5375 u48 48) u90 90)⟩,⟨⟨(R (R (R Z938 u3 3) u17 17) u23 23),(R Z7494 u99 99),(R (R (R Z938 u3 3) u17 17) u23 23),(R (R (R Z938 u3 3) u17 17) u23 23)⟩,(R u116 Z2695 116),(R (R Z4945 u48 48) u90 90),(R (R Z5552 u48 48) u93 93)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R u57 Z3029 57),(R Z5063 u84 84),(R Z5731 u127 127)⟩,⟨Z1968,Z3713,(R Z5251 u48 48),(R (R Z6074 u6 6) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6176 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z2018 71),Z3756,(R Z5276 u127 127)⟩,⟨⟨(R u76 Z525 76),(R Z6785 u80 80),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u76 Z2288 76),(R (R (R u5 Z4311 5) u90 90) u127 127),(R (R Z5383 u48 48) u90 90)⟩,⟨⟨(R Z967 u84 84),(R Z7532 u99 99),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u116 (R Z2714 u84 84) 116),(R Z4950 u90 90),(R (R Z5565 u93 93) u127 127)⟩,⟨Z1553,(R u121 Z3046 121),(R (R Z5075 u84 84) u90 90),(R (R Z5770 u48 48) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6292 u13 13),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z2125 121),Z3833,(R Z5324 u90 90)⟩,⟨⟨(R Z647 u69 69),(R Z6845 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u126 Z2391 126),(R Z4414 u93 93),(R Z5409 u90 90)⟩,⟨⟨(R Z1127 u94 94),(R (R Z7690 u28 28) u99 99),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2827,(R Z4976 u93 93),(R Z5591 u48 48)⟩,⟨(R u65 Z1695 65),(R u126 Z3198 126),(R Z5116 u84 84),(R Z5799 u48 48)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6492 u21 21),(R Z295 u69 69),(R Z295 u69 69)⟩,Z2188,Z3883,(R Z5342 u90 90)⟩,⟨⟨(R Z754 u80 80),(R (R Z6985 u6 6) u99 99),(R Z754 u80 80),(R Z754 u80 80)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z4908 u84 84),(R Z5480 u127 127)⟩,⟨(R u57 Z1242 57),(R u57 Z2941 57),(R Z4998 u117 117),(R Z5618 u48 48)⟩,⟨Z1759,Z3359,(R Z5202 u90 90),(R Z5845 u48 48)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z6724 u6 6) u99 99),(R u65 Z431 65),(R u65 Z431 65)⟩,Z2244,(R (R u5 Z4183 5) u84 84),(R Z5360 u90 90)⟩,⟨⟨Z879,(R (R Z7308 u13 13) u21 21),Z879,Z879⟩,(R u116 Z2598 116),(R Z4930 u48 48),(R (R Z5520 u93 93) u127 127)⟩,⟨Z1391,(R u121 Z2962 121),Z5034,(R Z5680 u48 48)⟩,⟨(R u116 Z1860 116),Z3564,(R (R Z5234 u93 93) u127 127),(R Z5990 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6200,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u40 Z2042 40),Z3782,(R Z5296 u48 48)⟩,⟨⟨(R u76 Z574 76),(R Z6808 u28 28),(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R (R (R Z2320 u13 13) u37 37) u46 46) u61 61),(R Z4354 u117 117),(R (R Z5389 u90 90) u127 127)⟩,⟨⟨Z982,Z7563,Z982,Z982⟩,(R (R (R Z2741 u21 21) u54 54) u61 61),Z4955,(R (R Z5569 u48 48) u93 93)⟩,⟨(R (R Z1600 u87 87) u93 93),(R u121 Z3059 121),(R (R Z5082 u84 84) u90 90),(R Z5779 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6356 u21 21),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z2159 u46 46) u58 58),Z3858,(R (R Z5329 u90 90) u93 93)⟩,⟨⟨Z652,(R (R Z6863 u37 37) u99 99),Z652,Z652⟩,Z2413,Z4422,(R (R Z5416 u90 90) u127 127)⟩,⟨⟨Z1197,(R (R Z7741 u28 28) u99 99),Z1197,Z1197⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4981,Z5598⟩,⟨Z1723,(R (R Z3233 u61 61) u64 64),(R (R Z5158 u48 48) u84 84),(R Z5810 u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6532,(R u71 Z320 71),(R u71 Z320 71)⟩,Z2210,Z4062,(R Z5346 u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z7002 u6 6) u99 99),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2512 57),(R Z4913 u84 84),(R Z5502 u127 127)⟩,⟨(R (R Z1282 u90 90) u93 93),(R u121 Z2949 121),Z5003,Z5626⟩,⟨Z1763,Z3417,(R (R Z5207 u90 90) u127 127),(R (R Z5851 u48 48) u127 127)⟩⟩,⟨⟨⟨(R u76 Z467 76),(R Z6742 u37 37),(R u76 Z467 76),(R u76 Z467 76)⟩,Z2269,(R (R (R u5 Z4259 5) u90 90) u93 93),(R Z5365 u90 90)⟩,⟨⟨Z909,(R (R Z7382 u13 13) u99 99),Z909,Z909⟩,Z2632,(R (R Z4938 u90 90) u93 93),(R (R Z5538 u93 93) u117 117)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u126 (R u121 Z2996 121) 126),(R Z5039 u48 48),(R Z5691 u48 48)⟩,⟨(R (R Z1922 u69 69) u117 117),Z3647,(R Z5240 u48 48),(R Z6004 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6244 u13 13),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z2086 57),Z3803,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z6822 u21 21) u99 99),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,Z2346,(R (R u5 Z4371 5) u93 93),(R (R Z5396 u90 90) u127 127)⟩,⟨⟨Z1076,Z7584,Z1076,Z1076⟩,(R u126 Z2809 126),(R Z4962 u117 117),(R (R Z5576 u93 93) u127 127)⟩,⟨Z1606,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z5783 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z6422 u99 99),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z2167,Z3862,(R (R (R Z5333 u48 48) u90 90) u93 93)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z6894 u6 6) u99 99),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,(R Z2448 u127 127),(R (R u5 Z4575 5) u117 117),(R (R Z5424 u48 48) u93 93)⟩,⟨⟨Z1222,(R Z7769 u99 99),Z1222,Z1222⟩,Z2878,Z4988,Z5605⟩,⟨Z1741,Z3335,(R (R Z5194 u90 90) u93 93),(R (R Z5819 u48 48) u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6580 u37 37),(R u71 Z331 71),(R u71 Z331 71)⟩,Z2234,(R Z4094 u48 48),(R Z5350 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z7145 u99 99),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2542 121),(R Z4921 u90 90),(R Z5511 u93 93)⟩,⟨Z1341,(R u121 Z2954 121),(R Z5008 u117 117),(R Z5633 u48 48)⟩,⟨Z1818,Z3469,(R Z5223 u93 93),Z5958⟩⟩,⟨⟨⟨(R u76 Z479 76),Z6750,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u76 Z2277 76),(R (R Z4286 u48 48) u90 90),(R Z5370 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7437 u80 80) u99 99),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u116 Z2644 116),(R Z4942 u90 90),(R (R Z5547 u93 93) u117 117)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R u57 Z3020 57),(R (R Z5057 u84 84) u90 90),Z5714⟩,⟨Z1955,Z3707,(R Z5246 u127 127),(R (R Z6040 u6 6) u13 13)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6260 u13 13),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z2115 121),Z3823,(R Z5315 u90 90)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z6840 u28 28),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,(R u126 Z2384 126),(R (R u5 Z4399 5) u93 93),(R (R Z5401 u48 48) u90 90)⟩,⟨⟨Z1114,(R Z7614 u99 99),Z1114,Z1114⟩,(R u126 Z2816 126),(R (R Z4972 u48 48) u93 93),(R (R Z5586 u93 93) u127 127)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R u116 Z3117 116),(R (R Z5110 u84 84) u93 93),(R Z5792 u117 117)⟩⟩,⟨⟨⟨Z290,(R Z6460 u21 21),Z290,Z290⟩,Z2183,Z3875,(R (R Z5337 u90 90) u93 93)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z6939 u6 6) u80 80) u99 99),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2453 u127 127),(R Z4662 u48 48),(R Z5439 u117 117)⟩,⟨(R (R Z1229 u84 84) u87 87),(R u116 Z2917 116),Z4992,Z5611⟩,⟨Z1752,Z3352,(R Z5198 u90 90),Z5829⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z6664 u37 37),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z2239 u99 99),(R (R Z4134 u84 84) u93 93),(R Z5354 u90 90)⟩,⟨⟨Z859,(R (R Z7232 u21 21) u37 37),Z859,Z859⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4925,(R Z5515 u93 93)⟩,⟨(R Z1363 u28 28),(R u121 Z2958 121),(R Z5017 u117 117),(R Z5662 u127 127)⟩,⟨(R u40 Z1829 40),Z3489,(R Z5229 u93 93),(R Z5968 u13 13)⟩⟩,⟨⟨⟨Z493,(R Z6757 u99 99),Z493,Z493⟩,(R u76 Z2283 76),(R (R (R u5 Z4299 5) u90 90) u117 117),(R Z5376 u90 90)⟩,⟨⟨(R (R (R Z940 u3 3) u17 17) u23 23),Z7497,(R (R (R Z940 u3 3) u17 17) u23 23),(R (R (R Z940 u3 3) u17 17) u23 23)⟩,(R u116 Z2697 116),(R Z4946 u90 90),(R Z5554 u93 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R u57 Z3030 57),(R (R Z5066 u48 48) u84 84),(R Z5742 u127 127)⟩,⟨Z1969,Z3716,Z5258,(R (R Z6080 u6 6) u37 37)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6184,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z2019 71),Z3763,(R Z5285 u48 48)⟩,⟨⟨(R u76 Z526 76),(R (R Z6786 u80 80) u99 99),(R u76 Z526 76),(R u76 Z526 76)⟩,Z2289,(R u5 Z4319 5),(R Z5385 u90 90)⟩,⟨⟨Z971,(R (R Z7546 u37 37) u99 99),Z971,Z971⟩,(R u116 (R Z2717 u84 84) 116),(R (R Z4951 u90 90) u127 127),(R (R Z5566 u48 48) u93 93)⟩,⟨Z1557,(R u121 Z3047 121),(R (R Z5077 u84 84) u90 90),(R Z5771 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6304 u21 21) u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z2128 121),Z3835,(R (R Z5326 u90 90) u127 127)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6848,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R u126 Z2393 126),(R (R u5 Z4415 5) u93 93),(R Z5410 u90 90)⟩,⟨⟨(R Z1128 u94 94),(R Z7693 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2830,(R (R Z4978 u93 93) u127 127),Z5592⟩,⟨(R u65 Z1704 65),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5117 u84 84),(R Z5800 u48 48)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6500,(R Z296 u69 69),(R Z296 u69 69)⟩,Z2189,Z3884,(R Z5343 u90 90)⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z6994 u6 6) u28 28) u99 99),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z4909 u84 84),(R (R Z5490 u48 48) u117 117)⟩,⟨(R u57 Z1248 57),(R u57 Z2945 57),Z5000,Z5619⟩,⟨Z1760,Z3412,(R Z5203 u90 90),(R (R Z5846 u48 48) u127 127)⟩⟩,⟨⟨⟨Z436,(R Z6738 u28 28),Z436,Z436⟩,Z2245,Z4194,(R (R Z5362 u90 90) u127 127)⟩,⟨⟨Z882,(R (R Z7339 u13 13) u21 21),Z882,Z882⟩,(R u116 Z2602 116),Z4931,(R (R Z5525 u48 48) u93 93)⟩,⟨Z1393,(R u121 Z2963 121),(R Z5035 u127 127),Z5685⟩,⟨(R (R Z1866 u99 99) u104 104),Z3568,Z5236,(R Z5992 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6206 u99 99),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u48 48),Z3784,(R (R Z5297 u48 48) u127 127)⟩,⟨⟨(R u76 Z582 76),(R Z6811 u99 99),(R u76 Z582 76),(R u76 Z582 76)⟩,Z2334,Z4358,(R (R Z5390 u48 48) u90 90)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z7572 u21 21) u37 37),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,(R (R (R (R Z2743 u21 21) u37 37) u54 54) u61 61),Z4956,(R (R Z5570 u48 48) u93 93)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R u121 Z3060 121),(R (R Z5083 u84 84) u90 90),Z5780⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6360,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z2160 u58 58),Z3859,(R (R Z5330 u90 90) u93 93)⟩,⟨⟨Z687,(R Z6865 u99 99),Z687,Z687⟩,Z2428,(R Z4442 u48 48),(R (R Z5417 u90 90) u127 127)⟩,⟨⟨Z1200,(R (R (R Z7748 u28 28) u37 37) u99 99),Z1200,Z1200⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z4984 u48 48),Z5599⟩,⟨Z1724,(R (R Z3234 u61 61) u64 64),(R (R Z5172 u48 48) u84 84),(R Z5812 u117 117)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z6548 u28 28) u37 37),(R u71 Z322 71),(R u71 Z322 71)⟩,Z2213,(R Z4066 u93 93),(R Z5347 u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z7009 u6 6) u99 99),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2518 57),(R (R Z4914 u48 48) u84 84),(R Z5508 u127 127)⟩,⟨(R u30 Z1293 30),(R u121 Z2950 121),Z5004,Z5629⟩,⟨Z1764,Z3422,(R Z5208 u93 93),(R (R Z5852 u48 48) u127 127)⟩⟩,⟨⟨⟨(R u76 Z470 76),Z6744,(R u76 Z470 76),(R u76 Z470 76)⟩,Z2270,(R Z4262 u90 90),(R (R Z5366 u48 48) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z7404 u80 80) u99 99),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2635 u52 52),(R Z4939 u90 90),(R (R Z5541 u93 93) u127 127)⟩,⟨(R u30 Z1448 30),(R u126 (R u121 Z2997 121) 126),(R Z5050 u127 127),(R (R Z5692 u48 48) u127 127)⟩,⟨(R (R Z1923 u69 69) u117 117),Z3672,Z5241,(R Z6008 u37 37)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z6248 u13 13) u21 21),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z2089 57),Z3805,(R Z5312 u127 127)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z6829 u28 28),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,(R u126 Z2377 126),(R Z4374 u93 93),(R (R Z5397 u48 48) u90 90)⟩,⟨⟨Z1103,(R Z7593 u28 28),Z1103,Z1103⟩,(R u126 Z2812 126),(R Z4966 u93 93),(R Z5579 u93 93)⟩,⟨Z1614,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5103 u84 84) u93 93),(R (R Z5785 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6424 u99 99),(R u76 Z182 76),(R u76 Z182 76)⟩,Z2173,Z3863,(R (R Z5334 u90 90) u93 93)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z6910 u6 6) u99 99),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R Z2450 u127 127),(R Z4594 u48 48),(R Z5426 u93 93)⟩,⟨⟨Z1223,(R (R Z7797 u37 37) u99 99),Z1223,Z1223⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4989,(R Z5607 u127 127)⟩,⟨Z1744,Z3337,(R Z5195 u90 90),(R Z5820 u48 48)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z6592,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,(R Z2236 u99 99),Z4114,(R (R Z5351 u90 90) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z7152 u37 37) u99 99),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2547 121),Z4922,(R Z5512 u93 93)⟩,⟨Z1355,(R u121 Z2955 121),Z5010,(R (R Z5634 u48 48) u117 117)⟩,⟨(R u40 Z1819 40),Z3471,(R Z5224 u93 93),Z5960⟩⟩,⟨⟨⟨(R u76 Z481 76),Z6751,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u76 Z2278 76),(R (R (R u5 Z4287 5) u48 48) u90 90),(R (R Z5372 u90 90) u127 127)⟩,⟨⟨Z917,(R (R Z7461 u80 80) u99 99),Z917,Z917⟩,(R Z2665 u99 99),(R Z4943 u90 90),(R Z5548 u93 93)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R u57 Z3021 57),(R (R Z5059 u84 84) u93 93),(R Z5728 u117 117)⟩,⟨Z1956,Z3708,Z5247,(R Z6048 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z6266 u13 13) u99 99),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z2117 121),Z3828,(R Z5316 u90 90)⟩,⟨⟨Z626,(R (R Z6841 u28 28) u99 99),Z626,Z626⟩,(R u126 Z2386 126),(R (R u5 Z4403 5) u93 93),(R (R (R Z5402 u48 48) u90 90) u127 127)⟩,⟨⟨Z1118,Z7627,Z1118,Z1118⟩,(R u126 Z2818 126),(R Z4973 u93 93),Z5587⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z3120 u128 128),(R (R (R Z5111 u84 84) u93 93) u117 117),Z5793⟩⟩,⟨⟨⟨Z291,(R (R Z6468 u21 21) u99 99),Z291,Z291⟩,Z2185,Z3880,(R (R (R Z5339 u90 90) u93 93) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z6964 u6 6) u99 99),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2481,(R Z4904 u84 84),(R Z5447 u48 48)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z2928 u104 104) u128 128),Z4994,Z5612⟩,⟨Z1754,Z3353,(R Z5199 u90 90),(R Z5832 u117 117)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z6713 u6 6),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z2240 u99 99),(R Z4154 u84 84),(R Z5355 u90 90)⟩,⟨⟨Z864,(R Z7265 u99 99),Z864,Z864⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4926,(R Z5516 u93 93)⟩,⟨(R Z1364 u28 28),(R u121 Z2959 121),Z5019,(R Z5665 u48 48)⟩,⟨(R u40 Z1831 40),Z3498,(R Z5230 u93 93),Z5976⟩⟩,⟨⟨⟨(R (R (R (R Z514 u3 3) u9 9) u12 12) u15 15),Z6760,(R (R (R (R Z514 u3 3) u9 9) u12 12) u15 15),(R (R (R (R Z514 u3 3) u9 9) u12 12) u15 15)⟩,(R u76 Z2284 76),(R Z4306 u90 90),(R Z5377 u90 90)⟩,⟨⟨Z958,(R Z7512 u28 28),Z958,Z958⟩,(R u116 Z2703 116),(R Z4947 u90 90),(R Z5557 u93 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R u57 Z3031 57),(R Z5067 u84 84),(R Z5754 u48 48)⟩,⟨(R Z1971 u104 104),Z3722,(R Z5261 u48 48),(R Z6086 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z6188 u21 21),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z2023 71),Z3776,(R Z5291 u127 127)⟩,⟨⟨(R u76 Z529 76),(R Z6796 u28 28),(R u76 Z529 76),(R u76 Z529 76)⟩,(R (R (R Z2316 u37 37) u46 46) u61 61),Z4346,(R Z5387 u90 90)⟩,⟨⟨Z973,(R Z7548 u99 99),Z973,Z973⟩,(R u116 (R Z2718 u84 84) 116),(R Z4952 u93 93),(R (R Z5567 u48 48) u93 93)⟩,⟨Z1560,(R u121 Z3048 121),(R (R Z5078 u84 84) u90 90),(R Z5772 u48 48)⟩⟩,⟨⟨⟨Z87,(R (R Z6322 u80 80) u99 99),Z87,Z87⟩,Z2136,Z3837,(R (R Z5327 u90 90) u93 93)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z6856 u99 99),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R u126 Z2394 126),(R (R Z4418 u93 93) u127 127),(R (R Z5411 u90 90) u127 127)⟩,⟨⟨Z1182,(R Z7705 u99 99),Z1182,Z1182⟩,Z2836,Z4979,Z5595⟩,⟨(R Z1706 u99 99),Z3231,(R (R Z5150 u48 48) u84 84),(R (R Z5801 u48 48) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6508 u99 99),(R Z297 u69 69),(R Z297 u69 69)⟩,Z2196,(R (R u5 Z3947 5) u48 48),(R Z5344 u90 90)⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R Z6995 u6 6) u28 28) u37 37),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,Z2507,(R Z4910 u84 84),(R Z5492 u48 48)⟩,⟨(R u121 Z1276 121),(R u57 Z2946 57),(R Z5001 u127 127),Z5622⟩,⟨Z1761,Z3413,(R Z5205 u90 90),(R (R Z5847 u48 48) u117 117)⟩⟩,⟨⟨⟨Z440,Z6740,Z440,Z440⟩,Z2250,(R Z4254 u90 90),(R Z5363 u90 90)⟩,⟨⟨(R (R Z887 u2 2) u17 17),(R (R Z7358 u13 13) u28 28),(R (R Z887 u2 2) u17 17),(R (R Z887 u2 2) u17 17)⟩,Z2611,(R Z4936 u127 127),(R (R Z5531 u93 93) u127 127)⟩,⟨(R u76 Z1426 76),(R u121 Z2964 121),(R Z5037 u48 48),(R (R Z5689 u48 48) u117 117)⟩,⟨(R (R Z1920 u69 69) u117 117),Z3572,Z5237,Z5998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6208 u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u48 48),Z3787,(R Z5302 u127 127)⟩,⟨⟨(R u76 Z588 76),Z6814,(R u76 Z588 76),(R u76 Z588 76)⟩,Z2342,Z4362,(R Z5394 u90 90)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z7578 u28 28),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R (R (R (R Z2744 u21 21) u37 37) u54 54) u61 61),(R Z4959 u48 48),(R (R (R Z5571 u48 48) u93 93) u127 127)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z3071,(R (R (R Z5084 u84 84) u90 90) u117 117),Z5781⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z6368,(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,(R (R Z2161 u46 46) u58 58),Z3860,(R (R Z5331 u90 90) u93 93)⟩,⟨⟨Z696,Z6878,Z696,Z696⟩,Z2432,(R (R u5 Z4467 5) u127 127),(R Z5418 u93 93)⟩,⟨⟨(R (R Z1203 u8 8) u23 23),(R (R Z7751 u28 28) u99 99),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,(R (R Z2876 u87 87) u127 127),Z4985,(R Z5601 u48 48)⟩,⟨Z1726,Z3318,(R (R Z5176 u48 48) u84 84),(R Z5816 u127 127)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z6556 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,Z2221,Z4082,(R (R Z5348 u90 90) u117 117)⟩,⟨⟨(R u65 Z845 65),(R (R Z7018 u6 6) u99 99),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2535 121),(R Z4915 u84 84),(R Z5509 u93 93)⟩,⟨(R u30 Z1305 30),(R u121 Z2951 121),(R Z5005 u48 48),(R Z5631 u127 127)⟩,⟨Z1773,Z3425,(R Z5221 u127 127),(R Z5868 u127 127)⟩⟩,⟨⟨⟨Z473,Z6745,Z473,Z473⟩,(R u76 Z2272 76),(R (R u5 Z4263 5) u90 90),(R Z5367 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7416 u80 80) u99 99),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2637 u52 52),(R Z4940 u90 90),(R (R Z5544 u48 48) u93 93)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z3018,(R Z5052 u117 117),(R Z5703 u117 117)⟩,⟨Z1924,Z3689,Z5244,Z6016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6252 u13 13),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z2095 57),Z3806,(R (R Z5313 u90 90) u93 93)⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6831,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R u126 Z2380 126),(R (R Z4394 u48 48) u93 93),(R (R Z5398 u48 48) u90 90)⟩,⟨⟨Z1105,(R Z7605 u99 99),Z1105,Z1105⟩,(R u126 Z2813 126),(R Z4968 u93 93),(R (R Z5580 u93 93) u127 127)⟩,⟨Z1637,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5104 u84 84) u93 93),(R Z5787 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6428 u37 37),(R Z190 u84 84),(R Z190 u84 84)⟩,Z2177,Z3866,(R (R Z5335 u90 90) u93 93)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z6925 u6 6) u13 13) u99 99),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R Z2451 u127 127),(R (R u5 Z4595 5) u48 48),(R (R Z5427 u93 93) u117 117)⟩,⟨⟨Z1224,(R Z7799 u99 99),Z1224,Z1224⟩,(R u116 Z2905 116),(R Z4990 u127 127),Z5608⟩,⟨Z1746,Z3341,(R Z5196 u90 90),(R Z5821 u48 48)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z6602 u99 99),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z2237 u99 99),(R Z4118 u127 127),(R Z5352 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z7154 u99 99),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2548 121),(R Z4923 u93 93),(R Z5513 u93 93)⟩,⟨Z1358,(R u121 Z2956 121),(R Z5011 u127 127),(R Z5636 u48 48)⟩,⟨(R u40 Z1823 40),Z3473,(R Z5225 u93 93),Z5962⟩⟩,⟨⟨⟨Z484,Z6753,Z484,Z484⟩,Z2279,(R (R u5 Z4291 5) u90 90),(R Z5373 u90 90)⟩,⟨⟨Z926,(R Z7491 u28 28),Z926,Z926⟩,(R u116 Z2693 116),(R Z4944 u90 90),(R (R Z5550 u93 93) u127 127)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R u57 Z3022 57),(R Z5062 u84 84),Z5729⟩,⟨Z1957,Z3710,Z5248,(R (R Z6056 u6 6) u21 21)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z6268 u13 13) u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z2119 121),Z3829,(R (R Z5320 u48 48) u90 90)⟩,⟨⟨Z632,(R (R Z6842 u28 28) u37 37),Z632,Z632⟩,(R u126 Z2388 126),(R (R (R u5 Z4407 5) u93 93) u117 117),(R Z5405 u90 90)⟩,⟨⟨(R Z1124 u94 94),(R (R Z7654 u21 21) u37 37),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2825,(R Z4974 u93 93),Z5588⟩,⟨(R u65 Z1692 65),(R u126 (R u121 Z3156 121) 126),(R (R Z5112 u84 84) u93 93),Z5794⟩⟩,⟨⟨⟨Z293,(R (R Z6472 u21 21) u37 37),Z293,Z293⟩,Z2186,Z3881,(R Z5340 u90 90)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z6975 u6 6) u21 21) u99 99),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2503 u80 80) u128 128),(R (R Z4905 u84 84) u90 90),(R Z5466 u48 48)⟩,⟨(R (R Z1233 u84 84) u87 87),(R u57 Z2939 57),(R Z4995 u48 48),Z5614⟩,⟨Z1755,Z3355,(R Z5200 u90 90),(R Z5836 u127 127)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z6714 u6 6),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z2241 u99 99),(R (R Z4162 u48 48) u84 84),(R (R Z5356 u48 48) u90 90)⟩,⟨⟨Z875,(R (R Z7272 u37 37) u99 99),Z875,Z875⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4927,(R (R Z5517 u93 93) u117 117)⟩,⟨Z1372,(R u121 Z2960 121),(R Z5020 u127 127),Z5670⟩,⟨(R u40 Z1836 40),Z3505,(R (R Z5231 u93 93) u117 117),(R Z5984 u21 21)⟩⟩,⟨⟨⟨(R (R (R (R Z515 u3 3) u9 9) u12 12) u15 15),(R Z6771 u13 13),(R (R (R (R Z515 u3 3) u9 9) u12 12) u15 15),(R (R (R (R Z515 u3 3) u9 9) u12 12) u15 15)⟩,(R u76 Z2286 76),(R (R u5 Z4307 5) u90 90),(R Z5379 u90 90)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z7515 u99 99),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R u116 Z2704 116),(R (R Z4948 u90 90) u117 117),(R (R Z5559 u48 48) u93 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R u57 Z3032 57),(R (R Z5072 u84 84) u127 127),Z5759⟩,⟨(R Z1974 u104 104),Z3735,(R Z5267 u127 127),(R Z6100 u6 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14827 ok14827)
