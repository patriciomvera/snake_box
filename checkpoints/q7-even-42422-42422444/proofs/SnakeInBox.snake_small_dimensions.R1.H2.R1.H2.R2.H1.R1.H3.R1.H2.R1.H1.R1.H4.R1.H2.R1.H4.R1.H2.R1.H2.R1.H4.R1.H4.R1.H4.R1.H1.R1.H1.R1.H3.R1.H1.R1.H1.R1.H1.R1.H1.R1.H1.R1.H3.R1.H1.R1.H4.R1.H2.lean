import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s34279 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469425180) (lf 8781559997477323096102) (lf 155653)) (node (lf 15369281669) (lf 1117004865827602486) (lf 15369281669) (lf 15369281669)) (node (lf 1613961) (lf 9150666044325327929434) (lf 1613961) (lf 1613961)) (node (lf 2023635) (lf 1103512763877933126) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136196747268) (lf 8412526040109193527340) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062946280693907596) (lf 123157785346106) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101173905) (lf 1103463281961631756) (lf 15101173905) (lf 15101173905)) (node (lf 3227913) (lf 855785093397463048) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670547) (lf 8486529189186280128556) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 8855473088855513284672) (lf 1482805) (lf 1482805)) (node (lf 1144037465621479630) (lf 138001058545686) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 918828887084204043) (lf 675621314945531924) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 12819112095) (lf 125356405981236) (lf 12819112095) (lf 12819112095)) (node (lf 4362469408) (lf 1008922871877861460) (lf 4362469408) (lf 4362469408)) (node (lf 1621357445551800420) (lf 1103512761730449446) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 15301927012) (lf 101165136936982) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1597575) (lf 9150449837458353291292) (lf 101166881767472) (lf 1597575)) (node (lf 12416508069) (lf 16107044918) (lf 12416508069) (lf 12416508069)) (node (lf 120410416439491) (lf 8855473108646722584676) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147447) (lf 134706147213416) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 7084387488397454164012) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 1035930175990972474) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 1130507969470382092) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178789) (lf 5534689831825006821388) (lf 3178789) (lf 3178789))) (node (node (lf 86871553228934) (lf 954862082686631988) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307581975) (lf 9150539935839179931724) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272225) (lf 1103478676466827296) (lf 15101272225) (lf 15101272225)) (node (lf 112155286749195) (lf 8191102047635353419796) (lf 112155286749195) (lf 112155286749195))) (node (node (lf 53330676293649) (lf 8855446060660679245876) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161584323) (lf 9150666041026793046100) (lf 14161584323) (lf 14161584323)) (node (lf 1080994217999302828) (lf 1130534359763107882) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 123154362876000) (lf 6493992592248802672672) (lf 123154362876000) (lf 123154362876000)))) (node (node (node (lf 10000343173) (lf 123155772080156) (lf 122058139566174) (lf 10000343173)) (node (lf 58827831894059) (lf 1035953265466703926) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 1144050653250650218) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905708437688) (lf 6124994647185017716744) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473609) (lf 8486421102795223040044) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 8043735284817523802176) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777753) (lf 1103473178103300116) (lf 1777753) (lf 1777753)) (node (lf 3260721) (lf 6051207673089068548108) (lf 3260721) (lf 3260721))) (node (node (lf 14698143901) (lf 9150422829054728552500) (lf 14698143901) (lf 14698143901)) (node (lf 12819325107) (lf 9371954907919625748556) (lf 12819325107) (lf 12819325107)) (node (lf 57181383442500) (lf 1130534359092019232) (lf 57181383442500) (lf 57181383442500)) (node (lf 954868683179196480) (lf 1071938082557460500) (lf 954868683179196480) (lf 954868683179196480))) (node (node (lf 2617548835) (lf 9372026952319524274228) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 126459138850916) (lf 13758931139) (lf 13758931139)) (node (lf 140203773452495) (lf 1103512762401538096) (lf 140203773452495) (lf 140203773452495)) (node (lf 1144040758250029158) (lf 101165808025632) (lf 1144040758250029158) (lf 1144040758250029158)))) (node (node (node (lf 1237127) (lf 9150611967044938924060) (lf 909835983359918150) (lf 1237127)) (node (lf 24741897609229) (lf 105565599039546) (lf 24741897609229) (lf 24741897609229)) (node (lf 1958095) (lf 1130500272620437512) (lf 1958095) (lf 1958095)) (node (lf 140204310257855) (lf 720650714149552136) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013707411) (lf 125355869110316) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 8486484164185122619456) (lf 16174817457) (lf 16174817457)) (node (lf 14967070931) (lf 1103503964429336596) (lf 14967070931) (lf 14967070931)) (node (lf 3178857) (lf 8191120057635816423436) (lf 3178857) (lf 3178857))) (node (node (lf 1946320908) (lf 8486421107193269551156) (lf 1946320908) (lf 1946320908)) (node (lf 140200686117051) (lf 123159530176596) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407143526567) (lf 1103512761596231716) (lf 131407143526567) (lf 131407143526567)) (node (lf 1144026463994478603) (lf 7305658333195195957270) (lf 1144026463994478603) (lf 1144026463994478603))) (node (node (lf 55528894341157) (lf 12885426230) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468216364241534982) (lf 8486511200076538052698) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 16175177905) (lf 1103503967247908926) (lf 16175177905) (lf 16175177905)) (node (lf 8486276978811053899804) (lf 101166076461092) (lf 8486276978811053899804) (lf 8486276978811053899804))))) (node (node (node (node (lf 155659) (lf 85769020948508) (lf 8781650069469870669862) (lf 155659)) (node (lf 125906229436549) (lf 1008922871206674486) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1026943867457142880) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 134703731245130) (lf 2056371) (lf 2056371))) (node (node (lf 112711552835717) (lf 9150395803058917769260) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 139650460008506) (lf 3288719403) (lf 3288719403)) (node (lf 16175079569) (lf 1130491476795719692) (lf 16175079569) (lf 16175079569)) (node (lf 3195149) (lf 101164197412872) (lf 3195149) (lf 3195149))) (node (node (lf 117110136348821) (lf 9371972904725949218860) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557064724) (lf 1116998268758081600) (lf 3557064724) (lf 3557064724)) (node (lf 1144037465621381278) (lf 1130512368188047382) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 1116987273641295879) (lf 7010483405318030360596) (lf 1116987273641295879) (lf 1116987273641295879))) (node (node (lf 1826975) (lf 136351522422836) (lf 1826975) (lf 1826975)) (node (lf 106115288670369) (lf 8486529211176512684116) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076604459) (lf 134702523826218) (lf 61030076604459) (lf 61030076604459)) (node (lf 16107233392) (lf 8781532967083465801750) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 873787397950718084) (lf 8486421093999130017820) (lf 891817192172601406) (lf 873787397950718084)) (node (lf 12416508041) (lf 1026940568519524406) (lf 12416508041) (lf 12416508041)) (node (lf 119860459299010) (lf 1117018059967381604) (lf 119860459299010) (lf 119860459299010)) (node (lf 17114800375) (lf 6272523563778688778248) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302663) (lf 9150422824656682041388) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1080966172667363386) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1103492968776024076) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211559) (lf 6272559594774731063308) (lf 3211559) (lf 3211559))) (node (node (lf 1543675913) (lf 1035926877187260468) (lf 1543675913) (lf 1543675913)) (node (lf 12953526453) (lf 125358016593996) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 1103486373048336416) (lf 7181475939) (lf 7181475939)) (node (lf 125353386082358) (lf 7969759133148945661972) (lf 125353386082358) (lf 125353386082358))) (node (node (lf 123708011454623) (lf 1026919678201331764) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 125358956118106) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929871) (lf 1130507971886301232) (lf 62129856929871) (lf 62129856929871)) (node (lf 1035953267681312868) (lf 828753601639006240) (lf 1035953267681312868) (lf 1035953267681312868)))) (node (node (node (lf 11074117765) (lf 131951865233436) (lf 8781532989073698357310) (lf 11074117765)) (node (lf 96218878664867) (lf 1144039658134208566) (lf 96218878664867) (lf 96218878664867)) (node (lf 130305886822541) (lf 1103463281693196296) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056411) (lf 7231799291609604079624) (lf 2056411) (lf 2056411))) (node (node (lf 11879456909) (lf 9371864818334892130348) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 9150539929242110165056) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967257) (lf 1130500273425743892) (lf 8120967257) (lf 8120967257)) (node (lf 3178821) (lf 7969669056758351577100) (lf 3178821) (lf 3178821))) (node (node (lf 12550660243) (lf 8043645206227906461748) (lf 12550660243) (lf 12550660243)) (node (lf 1564735) (lf 9150611993433217990732) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 1103478676735262756) (lf 130307497435301) (lf 130307497435301)) (node (lf 1035933476472012864) (lf 7010483406417541988374) (lf 1035933476472012864) (lf 1035933476472012864))) (node (node (lf 11476967587) (lf 954865381221548086) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 139653278580836) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080995317645164718) (lf 134703463465030) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 139647037456490) (lf 7969885240535582031904) (lf 139647037456490) (lf 139647037456490)))) (node (node (node (lf 1188959098322862084) (lf 9150620974244193681436) (lf 8781650087062056714310) (lf 1188959098322862084)) (node (lf 24741830492172) (lf 8486367067296275890234) (lf 24741830492172) (lf 24741830492172)) (node (lf 14966972615) (lf 1130507969201946632) (lf 14966972615) (lf 14966972615)) (node (lf 1148555360443547838) (lf 828753600028393480) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14161207443) (lf 136350985551916) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 9371927879724791709760) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1103512760522489876) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 855785093665898508) (lf 3285391) (lf 3285391))) (node (node (lf 10537312397) (lf 9371864822732938641460) (lf 10537312397) (lf 10537312397)) (node (lf 140200551866527) (lf 131955623329876) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407143297191) (lf 1130500274633703462) (lf 131407143297191) (lf 131407143297191)) (node (lf 1008922871206674439) (lf 6494019608349008805910) (lf 1008922871206674439) (lf 1008922871206674439))) (node (node (lf 10773348923200854310916) (lf 1035933474257109046) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736546106338197510) (lf 9371954915616207143002) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974899) (lf 1103512763341062206) (lf 974899) (lf 974899)) (node (lf 810733698457960476) (lf 855785095410728998) (lf 810733698457960476) (lf 810733698457960476))))) (node (node (node (node (lf 548899) (lf 837755299711893532) (lf 972878685991010346) (lf 548899)) (node (lf 10847144907794593103878) (lf 1080980466318344246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829174300739) (lf 9150621011627589025888) (lf 58829174300739) (lf 58829174300739)) (node (lf 9224480056518695862450) (lf 1103503968992739416) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 918828891648401540) (lf 981879282806997036) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3154468903) (lf 8412724206189379584058) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 1130494775330652172) (lf 5704933395) (lf 5704933395)) (node (lf 3211535) (lf 8781532959386884407304) (lf 3211535) (lf 3211535))) (node (node (lf 954862087519248530) (lf 9371981911925203976236) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973625493) (lf 9372062987713613070400) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510329944) (lf 1130525562327777302) (lf 6510329944) (lf 6510329944)) (node (lf 954862086109429812) (lf 8191075026037589147668) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 1318945) (lf 8486484157588052852788) (lf 1318945) (lf 1318945)) (node (lf 869299194036617376) (lf 9371972926716181774420) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 60480320782378) (lf 1130511270018580522) (lf 60480320782378) (lf 60480320782378)) (node (lf 17046757502) (lf 891795196571336726) (lf 17046757502) (lf 17046757502)))) (node (node (node (lf 2483101701) (lf 116558702215196) (lf 1071961177267748926) (lf 2483101701)) (node (lf 12416589961) (lf 1117012562409111606) (lf 12416589961) (lf 12416589961)) (node (lf 5167988804) (lf 9372063007504822370404) (lf 5167988804) (lf 5167988804)) (node (lf 2039929) (lf 6493920521460625080328) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 8265006130714777223212) (lf 1695903) (lf 1695903)) (node (lf 8781505959783715651750) (lf 9372062984415078187066) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48384216432660) (lf 1103512759985618956) (lf 48384216432660) (lf 48384216432660)) (node (lf 3326247) (lf 7231790286609372577804) (lf 3326247) (lf 3326247))) (node (node (lf 5972877321) (lf 1144013269854765108) (lf 5972877321) (lf 5972877321)) (node (lf 136352328261812) (lf 8486484170782192386124) (lf 136352328261812) (lf 136352328261812)) (node (lf 15369789603) (lf 1130512368859136032) (lf 15369789603) (lf 15369789603)) (node (lf 139646432886795) (lf 891813891221798932) (lf 139646432886795) (lf 139646432886795))) (node (node (lf 123708011454609) (lf 1035926877456089140) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 136354072559706) (lf 1613893) (lf 1613893)) (node (lf 69826438324303) (lf 1130512369932877872) (lf 69826438324303) (lf 69826438324303)) (node (lf 1080989262411497483) (lf 828755800662294560) (lf 1080989262411497483) (lf 1080989262411497483)))) (node (node (node (lf 13221798021) (lf 8486511165991677591580) (lf 8781541996272953114686) (lf 13221798021)) (node (lf 837765199746654370) (lf 1144040757645852726) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 1103469878763061256) (lf 6375989323) (lf 6375989323)) (node (lf 16779215084) (lf 6051252706886319079432) (lf 16779215084) (lf 16779215084))) (node (node (lf 1187977) (lf 8412670155297269645356) (lf 1187977) (lf 1187977)) (node (lf 132504104607919) (lf 125357211287616) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950553) (lf 1130507970007253012) (lf 16711950553) (lf 16711950553)) (node (lf 3211591) (lf 7453205258689818394636) (lf 3211591) (lf 3211591))) (node (node (lf 119857371906194) (lf 864790091615698996) (lf 119857371906194) (lf 119857371906194)) (node (lf 69823350956087) (lf 9150621000632472748108) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074083391570215076) (lf 1130507971080994852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1144019866924613643) (lf 720658410730946582) (lf 1144019866924613643) (lf 1144019866924613643))) (node (node (lf 12013854883) (lf 1026922976333217846) (lf 12013854883) (lf 12013854883)) (node (lf 15369674949) (lf 139653412798566) (lf 15369674949) (lf 15369674949)) (node (lf 1974385) (lf 138003608961118) (lf 1974385) (lf 1974385)) (node (lf 1144050653250650119) (lf 972865487422292000) (lf 1144050653250650119) (lf 1144050653250650119)))) (node (node (node (lf 352267) (lf 9150666010240467468316) (lf 1071975465952804952) (lf 352267)) (node (lf 130304007577771) (lf 8486421110491804434490) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101190349) (lf 1103492968507588616) (lf 15101190349) (lf 15101190349)) (node (lf 3195139) (lf 747672311913824264) (lf 3195139) (lf 3195139))) (node (node (lf 29139004465171) (lf 8855419034664868462636) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 8855446067257749012544) (lf 3557187603) (lf 3557187603)) (node (lf 69825498701855) (lf 1103472078725873686) (lf 69825498701855) (lf 69825498701855)) (node (lf 3219847) (lf 7305766414088694906892) (lf 3219847) (lf 3219847))) (node (node (lf 2214846487) (lf 8412670159695316156468) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588751483038) (lf 8412697198885266473044) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1071983720075411622) (lf 1103489671985922086) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 116557293109332) (lf 7231916392896497319958) (lf 116557293109332) (lf 116557293109332))) (node (node (lf 99517413499043) (lf 954875276826345526) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177349128326) (lf 9150612001129799385178) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 64877763379250) (lf 1103503967650562116) (lf 64877763379250) (lf 64877763379250)) (node (lf 8264952078723155656732) (lf 972878685722574886) (lf 8264952078723155656732) (lf 8264952078723155656732))))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 8191210146121038413866) (lf 1335429)) (node (lf 15503515811) (lf 15033172022) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385788735498) (lf 9150666047623862812768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007221) (lf 1130534362850115672) (lf 2007221) (lf 2007221))) (node (node (lf 647185) (lf 94565113970732) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 1026922976736215098) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1130500272888872972) (lf 14295916739) (lf 14295916739)) (node (lf 3227927) (lf 8191327221019652587528) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 9150666019036560490540) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 8412670172889455689804) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510280736) (lf 1130493677161185312) (lf 6510280736) (lf 6510280736)) (node (lf 1116991671687872523) (lf 828752501322055700) (lf 1116991671687872523) (lf 1116991671687872523))) (node (node (lf 6509830173) (lf 9371927873127721943092) (lf 6509830173) (lf 6509830173)) (node (lf 5033730115) (lf 9371981933915436531796) (lf 5033730115) (lf 5033730115)) (node (lf 16175177901) (lf 1130525563669954602) (lf 16175177901) (lf 16175177901)) (node (lf 1117012562409111559) (lf 8191327228716233981974) (lf 1117012562409111559) (lf 1117012562409111559)))) (node (node (node (lf 4630618117) (lf 8855392004271011168284) (lf 1071965575314260038) (lf 4630618117)) (node (lf 101166882275464) (lf 123152416636982) (lf 101166882275464) (lf 101166882275464)) (node (lf 13758980293) (lf 9372026979807314968678) (lf 13758980293) (lf 13758980293)) (node (lf 8121139288) (lf 8191020976244990836744) (lf 8121139288) (lf 8121139288))) (node (node (lf 1140957193) (lf 7822338316140471222316) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 8265060184905422045248) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070630109332) (lf 1103469879568367636) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3309867) (lf 8191020978444014092300) (lf 3309867) (lf 3309867))) (node (node (lf 5972959241) (lf 8412553066105004310580) (lf 5972959241) (lf 5972959241)) (node (lf 4161232946) (lf 8412724216084984234060) (lf 4161232946) (lf 4161232946)) (node (lf 1876069) (lf 1103503965234642976) (lf 1876069) (lf 1876069)) (node (lf 1026922976333217803) (lf 7969849205141493235732) (lf 1026922976333217803) (lf 1026922976333217803))) (node (node (lf 8265006124671624773776) (lf 1080962874132480052) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042021381) (lf 15033253984) (lf 55531042021381) (lf 55531042021381)) (node (lf 132507192058063) (lf 1103503966308384816) (lf 132507192058063) (lf 132507192058063)) (node (lf 1144039658134208523) (lf 855785095008075808) (lf 1144039658134208523) (lf 1144039658134208523)))) (node (node (node (lf 188423) (lf 9371954881531346681884) (lf 8781650082664010203198) (lf 188423)) (node (lf 102266259726498) (lf 1117024657037197366) (lf 102266259726498) (lf 102266259726498)) (node (lf 7449862223) (lf 1103473177297993736) (lf 7449862223) (lf 7449862223)) (node (lf 69826908110942) (lf 7010483398720960593928) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 1204243) (lf 9150539918246993887276) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 136352327729216) (lf 106114751766673) (lf 106114751766673)) (node (lf 51683154083914) (lf 1103492969312894996) (lf 51683154083914) (lf 51683154083914)) (node (lf 3342663) (lf 738667311682322444) (lf 3342663) (lf 3342663))) (node (node (lf 1286173) (lf 7822338320538517733428) (lf 1286173) (lf 1286173)) (node (lf 69823216672815) (lf 1144026463994724428) (lf 69823216672815) (lf 69823216672815)) (node (lf 61029942616103) (lf 1130514568150859812) (lf 61029942616103) (lf 61029942616103)) (node (lf 112157300195339) (lf 828752501456273430) (lf 112157300195339) (lf 112157300195339))) (node (node (lf 8338730055520019054755) (lf 1116994970222805046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 136355548954736) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584202800) (lf 1103489673596534846) (lf 7584202800) (lf 7584202800)) (node (lf 7527046286976412385308) (lf 7969786163542802956324) (lf 7527046286976412385308) (lf 7527046286976412385308)))) (node (node (node (lf 42334217805837) (lf 7822230229749414133804) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 954865382698156090) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843405) (lf 1130525561388253192) (lf 1843405) (lf 1843405)) (node (lf 3318163) (lf 7231916385199915925512) (lf 3318163) (lf 3318163))) (node (node (lf 5704687637) (lf 8486511174787770613804) (lf 5704687637) (lf 5704687637)) (node (lf 12148170899) (lf 8855464081656258527296) (lf 12148170899) (lf 12148170899)) (node (lf 140202833862863) (lf 1130496975025029142) (lf 140202833862863) (lf 140202833862863)) (node (lf 10470088732) (lf 6493929535256949604372) (lf 10470088732) (lf 10470088732))) (node (node (lf 6375596055) (lf 9150539922645040398388) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 9150566961834990714964) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454243941) (lf 1103500667102363686) (lf 62129454243941) (lf 62129454243941)) (node (lf 1144030862645379156) (lf 882806692101259286) (lf 1144030862645379156) (lf 1144030862645379156))) (node (node (lf 11611185285) (lf 1026932871938015286) (lf 11611185285) (lf 11611185285)) (node (lf 1777863) (lf 9371981937213971415130) (lf 1777863) (lf 1777863)) (node (lf 2007251) (lf 1130514570432561222) (lf 2007251) (lf 2007251)) (node (lf 8855247889082935050268) (lf 7969849215037097885734) (lf 8855247889082935050268) (lf 8855247889082935050268)))))) (node (node (node (node (node (lf 286725) (lf 1008892084880850972) (lf 8191327237512327004198) (lf 286725)) (node (lf 99517413499013) (lf 1144026463994478646) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564237449) (lf 9372026973210245202010) (lf 14564237449) (lf 14564237449)) (node (lf 2023603) (lf 1130534361642156102) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 8486313016404165951532) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 125356808634426) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1974497) (lf 1130484879725854732) (lf 1974497) (lf 1974497)) (node (lf 3293449) (lf 882806691161735176) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283283) (lf 1026915280154820652) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557179428) (lf 9150620994035402981440) (lf 3557179428) (lf 3557179428)) (node (lf 1008928926708908190) (lf 1130507970141470742) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1008900883591462956) (lf 6125039689778361270292) (lf 1008900883591462956) (lf 1008900883591462956))) (node (node (lf 14966595743) (lf 126455917625396) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389105) (lf 8855446078252865290324) (lf 106115691389105) (lf 106115691389105)) (node (lf 1621361843598311524) (lf 1130534359494672422) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 15436144742) (lf 1071957876451164182) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1335443) (lf 9371810766343270563868) (lf 7969849220534656024624) (lf 1335443)) (node (lf 11208532105) (lf 16643981366) (lf 11208532105) (lf 11208532105)) (node (lf 981897982156300482) (lf 9150621013826612281444) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8523800679) (lf 5460866824533992112136) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 102266124582956) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 8855473085556978401338) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1130511268005314572) (lf 1744981) (lf 1744981)) (node (lf 3195173) (lf 5903624713299868942348) (lf 3195173) (lf 3195173))) (node (node (lf 10134634630) (lf 12080037940) (lf 10134634630) (lf 10134634630)) (node (lf 531458844581576742) (lf 9371900864724097204300) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 123709958062240) (lf 1130500274231050272) (lf 123709958062240) (lf 123709958062240)) (node (lf 116557292929078) (lf 747678908983590932) (lf 116557292929078) (lf 116557292929078))) (node (node (lf 87046201075363972919820304) (lf 9150593965840568942644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 9372026969911710318676) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 134702523875376) (lf 1957999) (lf 1957999)) (node (lf 1080987064931844192) (lf 828752502127362080) (lf 1080987064931844192) (lf 1080987064931844192)))) (node (node (node (lf 11074084997) (lf 125354795368476) (lf 130854232637544) (lf 11074084997)) (node (lf 58827831861283) (lf 125351439925302) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906480325) (lf 9372063014101892137072) (lf 15906480325) (lf 15906480325)) (node (lf 1121531563521802424) (lf 6493929528659879837704) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288604689) (lf 918828889097732140) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 8412670166292385923136) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769429) (lf 1130494775867523092) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309873) (lf 6272568601973985820684) (lf 3309873) (lf 3309873))) (node (node (lf 12550643859) (lf 7527136372163099492404) (lf 12550643859) (lf 12550643859)) (node (lf 12819325099) (lf 8486529206778466173004) (lf 12819325099) (lf 12819325099)) (node (lf 57181383442468) (lf 1130494776941264932) (lf 57181383442468) (lf 57181383442468)) (node (lf 12886007872) (lf 6051252714582900473878) (lf 12886007872) (lf 12886007872))) (node (node (lf 2885984291) (lf 9372062981116543303732) (lf 2885984291) (lf 2885984291)) (node (lf 14295802051) (lf 15301689444) (lf 14295802051) (lf 14295802051)) (node (lf 140203773452463) (lf 1130534360165761072) (lf 140203773452463) (lf 140203773452463)) (node (lf 131950455947370) (lf 7969849211738563002400) (lf 131950455947370) (lf 131950455947370)))) (node (node (node (lf 1368199) (lf 9371972895929856196636) (lf 8781560015069509140550) (lf 1368199)) (node (lf 26941055082509) (lf 8043645209526441345082) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 134702523547656) (lf 13893198023) (lf 13893198023)) (node (lf 140203773386943) (lf 6272631650169745866760) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161191059) (lf 126455380754476) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 981890278997311552) (lf 16174686353) (lf 16174686353)) (node (lf 14967070923) (lf 1130525562193559572) (lf 14967070923) (lf 14967070923)) (node (lf 3228009) (lf 765688909446594572) (lf 3228009) (lf 3228009))) (node (node (lf 17594132365324) (lf 918833287144243252) (lf 17594132365324) (lf 17594132365324)) (node (lf 140200686117039) (lf 125358553464916) (lf 140200686117039) (lf 140200686117039)) (node (lf 127008828350631) (lf 1130534359360454692) (lf 127008828350631) (lf 127008828350631)) (node (lf 14228185172) (lf 7969741119849947774998) (lf 14228185172) (lf 14228185172))) (node (node (lf 55528357404677) (lf 981890277923356726) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736546106338197510) (lf 1008926170412744794) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507124990128) (lf 1130525565012131902) (lf 132507124990128) (lf 132507124990128)) (node (lf 774704904928591900) (lf 7231979450987862016036) (lf 774704904928591900) (lf 774704904928591900))))) (node (node (node (node (lf 286731) (lf 1080949679992520732) (lf 7969786166841337839658) (lf 286731)) (node (lf 8412526040113556504708) (lf 1026937269984591926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50033081294923) (lf 8855464099248444571744) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 138002266128458) (lf 1859795) (lf 1859795))) (node (node (lf 112711552966797) (lf 918828887084285996) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 8486484160886587736122) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069697327248) (lf 1103472078054785036) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3244301) (lf 7969849198544423469064) (lf 3244301) (lf 3244301))) (node (node (lf 117110136283269) (lf 1035922479409578028) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740197) (lf 1144019866924957760) (lf 101716973740197) (lf 101716973740197)) (node (lf 1144036915530023070) (lf 1103492969447112726) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 1116987274648551468) (lf 7231844334202947633172) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 12819095703) (lf 139650057355316) (lf 12819095703) (lf 12819095703)) (node (lf 106115624272048) (lf 1026937270387376212) (lf 106115624272048) (lf 106115624272048)) (node (lf 58830516477995) (lf 138001058709546) (lf 58830516477995) (lf 58830516477995)) (node (lf 16643981319) (lf 7453376400973216923670) (lf 16643981319) (lf 16643981319)))) (node (node (node (lf 1089541) (lf 918820093004709916) (lf 972881985465417790) (lf 1089541)) (node (lf 12416589989) (lf 1035947767908483126) (lf 12416589989) (lf 12416589989)) (node (lf 119860593516738) (lf 1144039658134257764) (lf 119860593516738) (lf 119860593516738)) (node (lf 16712130791) (lf 6493884492663606050824) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433735) (lf 7822284272944942678060) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1116994970223198266) (lf 12819226791) (lf 12819226791)) (node (lf 48384216547396) (lf 1130514566540247052) (lf 48384216547396) (lf 48384216547396)) (node (lf 3227943) (lf 6493920523659648335884) (lf 3227943) (lf 3227943))) (node (node (lf 5972877333) (lf 98963160481844) (lf 5972877333) (lf 5972877333)) (node (lf 136902151184565) (lf 13691076684) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181492323) (lf 1130507970812559392) (lf 7181492323) (lf 7181492323)) (node (lf 131950455947318) (lf 828759098391920660) (lf 131950455947318) (lf 131950455947318))) (node (node (lf 106113677893777) (lf 8855464075059188760628) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 126458467762266) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929839) (lf 1103489672657010736) (lf 62129856929839) (lf 62129856929839)) (node (lf 125353386131556) (lf 7969741125347505913888) (lf 125353386131556) (lf 125353386131556)))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 7453376422963449479230) (lf 13221601413)) (node (lf 102816082665643) (lf 126450951569462) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062962225558880396) (lf 1130484879457419272) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056379) (lf 7969669054559328321544) (lf 2056379) (lf 2056379))) (node (node (lf 1187981) (lf 116559775957036) (lf 1187981) (lf 1187981)) (node (lf 132503030849709) (lf 9371900858127027437632) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272277) (lf 134702523645972) (lf 15101272277) (lf 15101272277)) (node (lf 3195205) (lf 6051252709085342334988) (lf 3195205) (lf 3195205))) (node (node (lf 14698373279) (lf 8265006135112823734324) (lf 14698373279) (lf 14698373279)) (node (lf 35738356244535) (lf 9371972922318135263308) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 1130500274499485732) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 105560230330375) (lf 7231844335302459260950) (lf 105560230330375) (lf 105560230330375))) (node (node (lf 12013838499) (lf 12482723894) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 15435907174) (lf 125908377182403) (lf 125908377182403)) (node (lf 1144046262788145326) (lf 134703731900490) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 1117024658043895920) (lf 891800694129475616) (lf 1117024658043895920) (lf 1117024658043895920)))) (node (node (node (lf 1122437) (lf 1080949679992946716) (lf 1071967769371410506) (lf 1122437)) (node (lf 26391299260428) (lf 864793390150582330) (lf 26391299260428) (lf 26391299260428)) (node (lf 16040714439) (lf 1103489669972656136) (lf 16040714439) (lf 16040714439)) (node (lf 1148555359906676926) (lf 7305658325498614562824) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1466515) (lf 139649520484396) (lf 1466515) (lf 1466515)) (node (lf 3691421747) (lf 8412724209487914467392) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701915) (lf 1130534358286712852) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309935) (lf 972878683977744396) (lf 3309935) (lf 3309935))) (node (node (lf 88521223348365) (lf 116560312827956) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299262110) (lf 136353669906516) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805189808295) (lf 134702523793446) (lf 135805189808295) (lf 135805189808295)) (node (lf 1008922873824018516) (lf 828755799991205910) (lf 1008922873824018516) (lf 1008922873824018516))) (node (node (lf 11611185315) (lf 105560230330422) (lf 11611185315) (lf 11611185315)) (node (lf 13893165251) (lf 8486529214475047567450) (lf 13893165251) (lf 13893165251)) (node (lf 811091) (lf 1130534361105285182) (lf 811091) (lf 811091)) (node (lf 7527082315773431414812) (lf 882806693175001126) (lf 7527082315773431414812) (lf 7527082315773431414812))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855274910680699322396) (lf 101166479114282) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 1117009263874179126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 9371981940512506298464) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040053) (lf 1130525566756962392) (lf 2040053) (lf 2040053))) (node (node (lf 918828892453732493) (lf 1008900880973873196) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228243499) (lf 1008908578226700346) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 1103475376589717516) (lf 6107586627) (lf 6107586627)) (node (lf 3244303) (lf 7969885227341442498568) (lf 3244303) (lf 3244303))) (node (node (lf 954862087049461892) (lf 1080958476085968940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296319140) (lf 116561923440716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332622901280) (lf 134700241584150) (lf 53332622901280) (lf 53332622901280)) (node (lf 12080701492) (lf 720657311219318804) (lf 12080701492) (lf 12080701492))) (node (node (lf 4362346527) (lf 981883681927544884) (lf 4362346527) (lf 4362346527)) (node (lf 106115221553312) (lf 1035944469642133588) (lf 106115221553312) (lf 106115221553312)) (node (lf 58830449360938) (lf 1130512369530224682) (lf 58830449360938) (lf 58830449360938)) (node (lf 1008926172358901850) (lf 8781541974282720559126) (lf 1008926172358901850) (lf 1008926172358901850)))) (node (node (node (lf 4630585349) (lf 8412670146501176623132) (lf 972886383511928902) (lf 4630585349)) (node (lf 101166882275492) (lf 1144034160575987766) (lf 101166882275492) (lf 101166882275492)) (node (lf 5167988748) (lf 1080990361923174502) (lf 5167988748) (lf 5167988748)) (node (lf 66528440295513) (lf 828743704423596040) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1695919) (lf 864785693569187884) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 7822338327135587500096) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 1130534357749841932) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162411) (lf 7305577262904345001996) (lf 3162411) (lf 3162411))) (node (node (lf 2214764553) (lf 7822257255745224917044) (lf 2214764553) (lf 2214764553)) (node (lf 1531963) (lf 981896876067078220) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 1103492970118201376) (lf 15504007363) (lf 15504007363)) (node (lf 864793387331960843) (lf 972878684514615316) (lf 864793387331960843) (lf 864793387331960843))) (node (node (lf 864779649745649808) (lf 8855473082258443518004) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042021443) (lf 139652607492186) (lf 55531042021443) (lf 55531042021443)) (node (lf 69826438324271) (lf 1103492971191943216) (lf 69826438324271) (lf 69826438324271)) (node (lf 1117018060974129252) (lf 7010528447911373914144) (lf 1117018060974129252) (lf 1117018060974129252)))) (node (node (node (lf 7231862348606289805445) (lf 1008892085552283676) (lf 972881980096708670) (lf 7231862348606289805445)) (node (lf 95669055742114) (lf 131948912394294) (lf 95669055742114) (lf 95669055742114)) (node (lf 7449731147) (lf 1130491476527284232) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 6272613635771236352008) (lf 2089087) (lf 2089087))) (node (node (lf 11879587985) (lf 8486457131592242069548) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 126456722931776) (lf 12953460909) (lf 12953460909)) (node (lf 136354476007636) (lf 1103489670777962516) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227975) (lf 7969714092754625363980) (lf 3227975) (lf 3227975))) (node (node (lf 119859250970780) (lf 8855301945472603127860) (lf 119859250970780) (lf 119859250970780)) (node (lf 69823350956079) (lf 9371981929517390020684) (lf 69823350956079) (lf 69823350956079)) (node (lf 1099008066820014244) (lf 1103489671851704356) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 1008918475777507404) (lf 8781370837496880168982) (lf 1008918475777507404) (lf 1008918475777507404))) (node (node (lf 15235080355) (lf 1035930175722176566) (lf 15235080355) (lf 15235080355)) (node (lf 14295801989) (lf 16107044970) (lf 14295801989) (lf 14295801989)) (node (lf 62129856913457) (lf 16443179112) (lf 62129856913457) (lf 62129856913457)) (node (lf 1144050653854679160) (lf 1071944679627227168) (lf 1144050653854679160) (lf 1144050653854679160)))) (node (node (node (lf 614411) (lf 9372062967922403770396) (lf 1071978764487688286) (lf 614411)) (node (lf 95119232770189) (lf 9150503897146556252218) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843407) (lf 1130514566271811592) (lf 1843407) (lf 1843407)) (node (lf 3252619) (lf 8781397851398063046664) (lf 3252619) (lf 3252619))) (node (node (lf 46732801122323) (lf 9150566939844758159404) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 9150593972437638709312) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195727) (lf 1130493676490096662) (lf 123710025195727) (lf 123710025195727)) (node (lf 810733703893778460) (lf 8191210129628363997196) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 4228128799) (lf 8486457135990288580660) (lf 4228128799) (lf 4228128799)) (node (lf 1144019871287591070) (lf 8486484175180238897236) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1108012517094375590) (lf 1103490771497566246) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1080980466318344203) (lf 7305703369191469744150) (lf 1080980466318344203) (lf 1080980466318344203))) (node (node (lf 125905692565667) (lf 13690830902) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630405) (lf 9371972930014716657754) (lf 1630405) (lf 1630405)) (node (lf 2023669) (lf 134703328591940) (lf 2023669) (lf 2023669)) (node (lf 8412526031313100505116) (lf 999900283486847014) (lf 8412526031313100505116) (lf 8412526031313100505116))))) (node (node (node (node (lf 1597573) (lf 8412580074508629049372) (lf 8781505956480817807402) (lf 1597573)) (node (lf 15503581351) (lf 15301640246) (lf 15503581351) (lf 15503581351)) (node (lf 113813212455107) (lf 9372026976508780085344) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023543) (lf 134705073422430) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 1080958476085542956) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 8855464078357723643962) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 134702523580428) (lf 14295916691) (lf 14295916691)) (node (lf 3277079) (lf 972852293282758664) (lf 3277079) (lf 3277079))) (node (node (lf 3691175955) (lf 9372026947921477763116) (lf 3691175955) (lf 3691175955)) (node (lf 1098979476296204436) (lf 8486457149184428113996) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101321433) (lf 1103473178908606496) (lf 15101321433) (lf 15101321433)) (node (lf 105562176487478) (lf 738671709728833556) (lf 105562176487478) (lf 105562176487478))) (node (node (lf 53330676293661) (lf 8412724202890844700724) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 1080980466318524500) (lf 5033746499) (lf 5033746499)) (node (lf 15906676941) (lf 134701583761450) (lf 15906676941) (lf 15906676941)) (node (lf 1117012563415990362) (lf 972859989864153110) (lf 1117012563415990362) (lf 1117012563415990362)))) (node (node (node (lf 2483200005) (lf 9150539909450900865052) (lf 999917876880851032) (lf 2483200005)) (node (lf 101166882259080) (lf 1080987063388209206) (lf 101166882259080) (lf 101166882259080)) (node (lf 15906480331) (lf 9372063008604333998182) (lf 15906480331) (lf 15906480331)) (node (lf 8121024600) (lf 666607518621007880) (lf 8121024600) (lf 8121024600))) (node (node (lf 2214731789) (lf 112161729380396) (lf 2214731789) (lf 2214731789)) (node (lf 62125695672337) (lf 8412634137495366893632) (lf 62125695672337) (lf 62125695672337)) (node (lf 9002984002601856041108) (lf 1130491477332590612) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178801) (lf 666609717644263436) (lf 3178801) (lf 3178801))) (node (node (lf 48380659286036) (lf 8486340042399976734772) (lf 48380659286036) (lf 48380659286036)) (node (lf 4161232938) (lf 1008918473831350348) (lf 4161232938) (lf 4161232938)) (node (lf 57731139264581) (lf 1130525562998865952) (lf 57731139264581) (lf 57731139264581)) (node (lf 102263641948218) (lf 882786897804951572) (lf 102263641948218) (lf 102263641948218))) (node (node (lf 1008911880453079184) (lf 1116991671688314932) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953868503918561476612) (lf 131956428636256) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 132507192058031) (lf 1130525564072607792) (lf 132507192058031) (lf 132507192058031)) (node (lf 126452897759334) (lf 882806692772347936) (lf 126452897759334) (lf 126452897759334)))) (node (node (node (lf 319495) (lf 8486529180390187106332) (lf 1071961172301643838) (lf 319495)) (node (lf 1417261) (lf 1144046255204073526) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 1130494775062216712) (lf 1695947) (lf 1695947)) (node (lf 69826908110910) (lf 7231844327605877866504) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1543675923) (lf 9371900847131911159852) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 139650862661696) (lf 132504104607917) (lf 132504104607917)) (node (lf 6308978770) (lf 1130514567077117972) (lf 6308978770) (lf 6308978770)) (node (lf 3162443) (lf 828753600296828940) (lf 3162443) (lf 3162443))) (node (node (lf 18143888187405) (lf 112162266251316) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251522628260181950494) (lf 9150666036628746534988) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 65427989127239) (lf 1103500666968145956) (lf 65427989127239) (lf 65427989127239)) (node (lf 1080976068271767563) (lf 7305649325995941199894) (lf 1080976068271767563) (lf 1080976068271767563))) (node (node (lf 1351717) (lf 1144016568389681206) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 139654083887216) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584153648) (lf 1130512370872401982) (lf 7584153648) (lf 7584153648)) (node (lf 7822194192156302082076) (lf 792723701350400036) (lf 7822194192156302082076) (lf 7822194192156302082076)))) (node (node (node (lf 80999653353768227677749252) (lf 98967589650476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 8855392020763685584954) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974477) (lf 134699302060040) (lf 1974477) (lf 1974477)) (node (lf 3326211) (lf 7305703361494888349704) (lf 3326211) (lf 3326211))) (node (node (lf 46732801187861) (lf 1008900881645305900) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 9150611986836148224064) (lf 12550824099) (lf 12550824099)) (node (lf 140202833862815) (lf 1103478675795738646) (lf 140202833862815) (lf 140202833862815)) (node (lf 1026906486007955484) (lf 828744804740546580) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 6375858207) (lf 9371900851529957670964) (lf 6375858207) (lf 6375858207)) (node (lf 4362584112) (lf 9371927890719907987540) (lf 4362584112) (lf 4362584112)) (node (lf 66527500755045) (lf 1130525563401519142) (lf 66527500755045) (lf 66527500755045)) (node (lf 14630838362) (lf 891813891356016662) (lf 14630838362) (lf 14630838362))) (node (node (lf 15369347237) (lf 1035940071326974006) (lf 15369347237) (lf 15369347237)) (node (lf 1630345) (lf 1080983764853407834) (lf 1630345) (lf 1630345)) (node (lf 2007219) (lf 1103500669249847366) (lf 2007219) (lf 2007219)) (node (lf 9150395794262824747036) (lf 7453376409769309945894) (lf 9150395794262824747036) (lf 9150395794262824747036)))))) (node (node (node (node (node (lf 548869) (lf 1026906483658768412) (lf 972868785957175334) (lf 548869)) (node (lf 125906229502117) (lf 14227767350) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777801) (lf 9372063002007264231514) (lf 1777801) (lf 1777801)) (node (lf 2056419) (lf 1103500669518282826) (lf 2056419) (lf 2056419))) (node (node (lf 95118293049477) (lf 810742498040643628) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 131953878499386) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1843345) (lf 1103464381473275916) (lf 1843345) (lf 1843345)) (node (lf 3326217) (lf 891813890416492552) (lf 3326217) (lf 3326217))) (node (node (lf 99516339626117) (lf 8855464070661142249516) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179412) (lf 9371981922920320254016) (lf 3557179412) (lf 3557179412)) (node (lf 1144037465621479582) (lf 1103489670912180246) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 1026915279751708683) (lf 6493974571253223391252) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 1302679) (lf 12080463924) (lf 1302679) (lf 1302679)) (node (lf 106115691389089) (lf 9150593983432754987092) (lf 106115691389089) (lf 106115691389089)) (node (lf 1621361844068098150) (lf 1103478677137915946) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 15435874315) (lf 7969849206241004863510) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1597587) (lf 112160655638556) (lf 8191327243009885143088) (lf 1597587)) (node (lf 12416589991) (lf 17046683702) (lf 12416589991) (lf 12416589991)) (node (lf 113263389532354) (lf 9371981942711529554020) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523800631) (lf 5903588682303826657288) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 8486340038001930223660) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 9150620990736868098106) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 1103490769752735756) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227941) (lf 6051198665889813790732) (lf 3227941) (lf 3227941))) (node (node (lf 10604437638) (lf 1008905279020384308) (lf 10604437638) (lf 10604437638)) (node (lf 531458844581576726) (lf 119860458373196) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1859683) (lf 134702523744288) (lf 1859683) (lf 1859683)) (node (lf 1105974) (lf 6494019607249497178132) (lf 1105974) (lf 1105974))) (node (node (lf 106113677910173) (lf 9371954894725486215220) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 9372062998708729348180) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929895) (lf 138001058758704) (lf 62129856929895) (lf 62129856929895)) (node (lf 1117015861950873696) (lf 7969732118148251156512) (lf 1117015861950873696) (lf 1117015861950873696)))) (node (node (node (lf 13221568645) (lf 126454307012636) (lf 7969876249829001691198) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 1080989262411497526) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758931085) (lf 1103458883646619656) (lf 13758931085) (lf 13758931085)) (node (lf 136905573990584) (lf 828744803935240200) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 9731940489) (lf 8855355984270085161004) (lf 9731940489) (lf 9731940489)) (node (lf 11216124835161333678096) (lf 8486457142587358347328) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510288981) (lf 1130496974890811412) (lf 6510288981) (lf 6510288981)) (node (lf 3244351) (lf 6493929530858903093260) (lf 3244351) (lf 3244351))) (node (node (lf 14698127507) (lf 7822284277342989189172) (lf 14698127507) (lf 14698127507)) (node (lf 12550824107) (lf 1026932872340865100) (lf 12550824107) (lf 12550824107)) (node (lf 55531914428452) (lf 1103475378200330276) (lf 55531914428452) (lf 55531914428452)) (node (lf 981890277923356679) (lf 6493974572352735019030) (lf 981890277923356679) (lf 981890277923356679))) (node (node (lf 2886000675) (lf 864793387331960886) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 131956697071716) (lf 15369543875) (lf 15369543875)) (node (lf 1144046262788341966) (lf 138001461477438) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 136348502524010) (lf 7969876233336327274528) (lf 136348502524010) (lf 136348502524010)))) (node (node (node (lf 1630343) (lf 1035913683316555804) (lf 972886378143219782) (lf 1630343)) (node (lf 26391299309604) (lf 8265006138411358617658) (lf 26391299309604) (lf 26391299309604)) (node (lf 14966972619) (lf 138001058430984) (lf 14966972619) (lf 14966972619)) (node (lf 1148555360443678942) (lf 6493992579054663139336) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1237139) (lf 11543593004) (lf 1237139) (lf 1237139)) (node (lf 132504104607889) (lf 8855419045659984740416) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569931) (lf 134700107366420) (lf 14698569931) (lf 14698569931)) (node (lf 3309929) (lf 7969786150348663422988) (lf 3309929) (lf 3309929))) (node (node (lf 10805813397) (lf 8855355988668131672116) (lf 10805813397) (lf 10805813397)) (node (lf 140200686117023) (lf 126458065109076) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805726941383) (lf 1130496976098770982) (lf 135805726941383) (lf 135805726941383)) (node (lf 14227767307) (lf 8191102048734865047574) (lf 14227767307) (lf 14227767307))) (node (node (lf 55528894275589) (lf 1008911876090232886) (lf 55528894275589) (lf 55528894275589)) (node (lf 1468229558381068294) (lf 8855446081551400173658) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 974947) (lf 134702925938750) (lf 974947) (lf 974947)) (node (lf 8855211860285916020764) (lf 7969849213937586257956) (lf 8855211860285916020764) (lf 8855211860285916020764))))) (node (node (node (node (lf 548875) (lf 1116978477548355612) (lf 792726999885283370) (lf 548875)) (node (lf 1368103) (lf 1035944469373550646) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 9150612004428334268512) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 1103512764146368586) (lf 1859763) (lf 1859763))) (node (node (lf 774704907479523460) (lf 954857684640120876) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228259887) (lf 981886980462428218) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1130493675819008012) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 8191210127429340741640) (lf 3293453) (lf 3293453))) (node (node (lf 810733704834072708) (lf 8855473077860397006892) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740181) (lf 9150666030031676768320) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843297) (lf 1130514567211335702) (lf 1843297) (lf 1843297)) (node (lf 1116987273641295883) (lf 7305631310497920057364) (lf 1116987273641295883) (lf 1116987273641295883))) (node (node (lf 14966579351) (lf 8265123228703135580212) (lf 14966579351) (lf 14966579351)) (node (lf 106115624272032) (lf 8855464092651374805076) (lf 106115624272032) (lf 106115624272032)) (node (lf 60480320979018) (lf 1130507971483648042) (lf 60480320979018) (lf 60480320979018)) (node (lf 16644104312) (lf 7969885235038023893014) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 872488965) (lf 9150503880653881835548) (lf 999903583229689918) (lf 872488965)) (node (lf 11879620745) (lf 119853881704502) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 9150666049822886068324) (lf 1679437) (lf 1679437)) (node (lf 17114783975) (lf 5534689829625983565832) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695879) (lf 105564659515436) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1144016568390074426) (lf 16040452263) (lf 16040452263)) (node (lf 48384216547348) (lf 134699570495500) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260711) (lf 828743704692031500) (lf 3260711) (lf 3260711))) (node (node (lf 2214780937) (lf 1080962874132054068) (lf 2214780937) (lf 2214780937)) (node (lf 16711622837) (lf 136353133035596) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 1103489671583268896) (lf 15504023779) (lf 15504023779)) (node (lf 136348502523958) (lf 7969786154746709934100) (lf 136348502523958) (lf 136348502523958))) (node (node (lf 123705863938193) (lf 9150611980239078457396) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235375299) (lf 14630600794) (lf 15235375299) (lf 15235375299)) (node (lf 69826572574823) (lf 1130511270421233712) (lf 69826572574823) (lf 69826572574823)) (node (lf 125351439925259) (lf 8191102054232423186464) (lf 125351439925259) (lf 125351439925259)))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 7969885257028256448574) (lf 11074183301)) (node (lf 102815948431523) (lf 1080990361923141686) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 1103464381204840456) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 8191029983444245594120) (lf 2056429) (lf 2056429))) (node (node (lf 10805715081) (lf 8043735273822407524396) (lf 10805715081) (lf 10805715081)) (node (lf 12953460911) (lf 119859653066816) (lf 12953460911) (lf 12953460911)) (node (lf 136904298930389) (lf 138001058529300) (lf 136904298930389) (lf 136904298930389)) (node (lf 3342661) (lf 828750301761896460) (lf 3342661) (lf 3342661))) (node (node (lf 14698373267) (lf 8412580087702768582708) (lf 14698373267) (lf 14698373267)) (node (lf 69823350956091) (lf 1035940071595622476) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099008066820260004) (lf 134702523777060) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1116998269764829248) (lf 7969714098252183502870) (lf 1116998269764829248) (lf 1116998269764829248))) (node (node (lf 15235063971) (lf 981886979388424246) (lf 15235063971) (lf 15235063971)) (node (lf 14295867589) (lf 131956831289446) (lf 14295867589) (lf 14295867589)) (node (lf 9372026984762097385646) (lf 138002266783818) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 1117024657037197323) (lf 7969903254934091546656) (lf 1117024657037197323) (lf 1117024657037197323)))) (node (node (node (lf 1187977) (lf 1116978477548781596) (lf 999917871512141912) (lf 1187977)) (node (lf 97318390292645) (lf 9150449853951027707962) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1103490769484300296) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 7969741112153366380552) (lf 3162371) (lf 3162371))) (node (node (lf 1728659) (lf 8265123224305089069100) (lf 1728659) (lf 1728659)) (node (lf 3959857203) (lf 8486511185782886891584) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034719) (lf 1103469879702585366) (lf 53332690034719) (lf 53332690034719)) (node (lf 3252619) (lf 101164465848332) (lf 3252619) (lf 3252619))) (node (node (lf 87971467526284) (lf 8043735278220454035508) (lf 87971467526284) (lf 87971467526284)) (node (lf 1144019871287689390) (lf 139652204838996) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1108016365720846534) (lf 138001058676774) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1008922871206674443) (lf 7305676347593705472022) (lf 1008922871206674443) (lf 1008922871206674443))) (node (node (lf 12148056227) (lf 1116998268757737526) (lf 12148056227) (lf 12148056227)) (node (lf 15503777987) (lf 1026940568922259546) (lf 15503777987) (lf 15503777987)) (node (lf 811059) (lf 1130514570298343492) (lf 811059) (lf 811059)) (node (lf 7822230220953321111580) (lf 891813892429758502) (lf 7822230220953321111580) (lf 7822230220953321111580))))) (node (node (node (node (lf 1106053) (lf 9371783744745506291740) (lf 7231979454286396899370) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1144030862041055286) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 1117015860944126048) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 134704670769240) (lf 2007269) (lf 2007269))) (node (node (lf 918828892453707908) (lf 1026915279751790636) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7449468971) (lf 9150593969139103825978) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 1130496974353940492) (lf 6107586579) (lf 6107586579)) (node (lf 3293455) (lf 891787499989942280) (lf 3293455) (lf 3293455))) (node (node (lf 7822230220957683957892) (lf 1116987273641803820) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098979476296319124) (lf 8043735291414593568844) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510329888) (lf 137998776467478) (lf 6510329888) (lf 6510329888)) (node (lf 12080021515) (lf 6272631656766815633428) (lf 12080021515) (lf 12080021515))) (node (node (lf 53330676293663) (lf 8855419039062914973748) (lf 53330676293663) (lf 53330676293663)) (node (lf 1597507) (lf 8855473099850629562452) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 1130514568553513002) (lf 16175177957) (lf 16175177957)) (node (lf 1026940570868416602) (lf 7969903249436533407766) (lf 1026940570868416602) (lf 1026940570868416602)))) (node (node (node (lf 1409392645) (lf 8486457122796149047324) (lf 999907981276201030) (lf 1409392645)) (node (lf 96768164659336) (lf 1026943867054456886) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336164282380) (lf 1117019159479009382) (lf 42336164282380) (lf 42336164282380)) (node (lf 66528373178456) (lf 7010429355525432049672) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 927837191354318982) (lf 9150449846254446313516) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 35737416622125) (lf 112163071557696) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 1103464382010146836) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195179) (lf 7453151215494289850380) (lf 3195179) (lf 3195179))) (node (node (lf 5972959253) (lf 102266661453876) (lf 5972959253) (lf 5972959253)) (node (lf 34638576115755) (lf 9150566957436944203852) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007331) (lf 1130514567882424352) (lf 15504007331) (lf 15504007331)) (node (lf 918836583665713163) (lf 101165002719252) (lf 918836583665713163) (lf 918836583665713163))) (node (node (lf 1008894837821505680) (lf 9150620987438333214772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042086981) (lf 125359358771296) (lf 55531042086981) (lf 55531042086981)) (node (lf 110621361578709332299202606) (lf 1130514568956166192) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 1117018059967332363) (lf 7231916398394055458848) (lf 1117018059967332363) (lf 1117018059967332363)))) (node (node (node (lf 1105927) (lf 8855446047466539712540) (lf 8781623061066245931070) (lf 1105927)) (node (lf 102266259734699) (lf 136347495776310) (lf 102266259734699) (lf 102266259734699)) (node (lf 6375989319) (lf 1103472077786349576) (lf 6375989319) (lf 6375989319)) (node (lf 69826975096895) (lf 6493974564656153624584) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1319057) (lf 954857686116761644) (lf 1319057) (lf 1319057)) (node (lf 11879686289) (lf 12885770304) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 1103490770289606676) (lf 1794139) (lf 1794139)) (node (lf 3260743) (lf 720652913172807692) (lf 3260743) (lf 3260743))) (node (node (lf 119859250954386) (lf 9150449850652492824628) (lf 119859250954386) (lf 119859250954386)) (node (lf 69823350956063) (lf 1080976068272013388) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 1103490771363348516) (lf 1892455) (lf 1892455)) (node (lf 1026932874287022156) (lf 6272631657866327261206) (lf 1026932874287022156) (lf 1026932874287022156))) (node (node (lf 12013887651) (lf 102261695397942) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 16643981418) (lf 15369543813) (lf 15369543813)) (node (lf 7584202856) (lf 134706147819630) (lf 7584202856) (lf 7584202856)) (node (lf 1144050653250650123) (lf 7969759141945038684196) (lf 1144050653250650123) (lf 1144050653250650123)))) (node (node (node (lf 1155085) (lf 810742494550982700) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 116560715481146) (lf 130303739125901) (lf 130303739125901)) (node (lf 1974479) (lf 1103500665089097736) (lf 1974479) (lf 1974479)) (node (lf 3285391) (lf 6494019600652427411464) (lf 3285391) (lf 3285391))) (node (node (lf 3557007381) (lf 9371927868729675431980) (lf 3557007381) (lf 3557007381)) (node (lf 12550840499) (lf 9371954901322555981888) (lf 12550840499) (lf 12550840499)) (node (lf 140202833862875) (lf 1103473178237517846) (lf 140202833862875) (lf 140202833862875)) (node (lf 85770967105564) (lf 8191264172823892541452) (lf 85770967105564) (lf 85770967105564))) (node (node (lf 6375612447) (lf 954862084163272756) (lf 6375612447) (lf 6375612447)) (node (lf 1144019321196232862) (lf 981901274113589332) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1108016365720617126) (lf 1130512369261789222) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1117009264881107028) (lf 7969786155846221561878) (lf 1117009264881107028) (lf 1117009264881107028))) (node (node (lf 125906229436579) (lf 981896874993221686) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564253893) (lf 8855473103149164445786) (lf 14564253893) (lf 14564253893)) (node (lf 2056437) (lf 1103512763743715396) (lf 2056437) (lf 2056437)) (node (lf 8486313007608072929308) (lf 101166210678822) (lf 8486313007608072929308) (lf 8486313007608072929308))))) (node (node (node (node (lf 1204359) (lf 8486367050803601473564) (lf 855785096081817648) (lf 1204359)) (node (lf 1035923583015338118) (lf 15435874358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 9372063005305799114848) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523817079) (lf 138003608305758) (lf 8523817079) (lf 8523817079))) (node (node (lf 647215) (lf 1116987273641377836) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 9150611983537613340730) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 138001058463756) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 8781623031379431981064) (lf 3293463) (lf 3293463))) (node (node (lf 10256632915856606773254) (lf 9372062976718496792620) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307680279) (lf 954875278302806092) (lf 34638307680279) (lf 34638307680279)) (node (lf 123710025179297) (lf 1130494776672829472) (lf 123710025179297) (lf 123710025179297)) (node (lf 105557411676171) (lf 828753600833699860) (lf 105557411676171) (lf 105557411676171))) (node (node (lf 4362346513) (lf 8486511179185817124916) (lf 4362346513) (lf 4362346513)) (node (lf 13356277955) (lf 1117009263874359380) (lf 13356277955) (lf 13356277955)) (node (lf 15906676909) (lf 138000118644778) (lf 15906676909) (lf 15906676909)) (node (lf 1144034161180262490) (lf 8781623039076013375510) (lf 1144034161180262490) (lf 1144034161180262490)))) (node (node (node (lf 4630814725) (lf 9371900838335818137628) (lf 118759604682840) (lf 4630814725)) (node (lf 1400875) (lf 1117015860944044086) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 1117024657037197418) (lf 13758980237) (lf 13758980237)) (node (lf 136905775325369) (lf 5903633718300100444168) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 8265060173910305767468) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446929) (lf 9150503900445091135552) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098995421161226388) (lf 1103472078591655956) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211569) (lf 8781316788803793485836) (lf 3211569) (lf 3211569))) (node (node (lf 10671595667) (lf 837768493851426868) (lf 10671595667) (lf 10671595667)) (node (lf 3959832618) (lf 8855446073854818779212) (lf 3959832618) (lf 3959832618)) (node (lf 57731139264549) (lf 134700912672800) (lf 57731139264549) (lf 57731139264549)) (node (lf 1116994970222805003) (lf 891794097059708948) (lf 1116994970222805003) (lf 1116994970222805003))) (node (node (lf 1008911880453062800) (lf 1144013269855191092) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 11953940561512599404548) (lf 136354475212896) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140203907735759) (lf 134701986414640) (lf 140203907735759) (lf 140203907735759)) (node (lf 1080990363466727526) (lf 891813892027105312) (lf 1080990363466727526) (lf 1080990363466727526)))) (node (node (node (lf 581639) (lf 1026906484061798428) (lf 8191327254005001420868) (lf 581639)) (node (lf 26941055131685) (lf 1144050653250650166) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695943) (lf 1130496974085505032) (lf 1695943) (lf 1695943)) (node (lf 69826907979838) (lf 7969714090555602108424) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 10134659219) (lf 119858310889516) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 8265123235300205346880) (lf 132503030833297) (lf 132503030833297)) (node (lf 6308978762) (lf 1103500665894404116) (lf 6308978762) (lf 6308978762)) (node (lf 3195211) (lf 7010528436916257636364) (lf 3195211) (lf 3195211))) (node (node (lf 2147721236) (lf 8265060178308352278580) (lf 2147721236) (lf 2147721236)) (node (lf 106115691405487) (lf 9372062994310682837068) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273252903) (lf 134701181108260) (lf 57731273252903) (lf 57731273252903)) (node (lf 1117004865827602443) (lf 7969732112650693017622) (lf 1117004865827602443) (lf 1117004865827602443))) (node (node (lf 29140078338083) (lf 918839882200645686) (lf 29140078338083) (lf 29140078338083)) (node (lf 8412670172895966150788) (lf 139654620758136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194349) (lf 1130514569895690302) (lf 16175194349) (lf 16175194349)) (node (lf 94568469331996) (lf 855785095276511268) (lf 94568469331996) (lf 94568469331996)))) (node (node (node (lf 81000833945388945089052676) (lf 8043591158634331406380) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 9150539925943575281722) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679505) (lf 1103512759717183496) (lf 1679505) (lf 1679505)) (node (lf 3178761) (lf 7453277314084833198088) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122309) (lf 9150593961442522431532) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 9371972915721065496640) (lf 12550824083) (lf 12550824083)) (node (lf 140202699612367) (lf 1130500273559961622) (lf 140202699612367) (lf 140202699612367)) (node (lf 85770967531548) (lf 7969669061156398088212) (lf 85770967531548) (lf 85770967531548))) (node (node (lf 1319071) (lf 119858847760436) (lf 1319071) (lf 1319071)) (node (lf 4362584096) (lf 8412724220483030745172) (lf 4362584096) (lf 4362584096)) (node (lf 66528037642343) (lf 134701315325990) (lf 66528037642343) (lf 66528037642343)) (node (lf 14630469643) (lf 972878684648833046) (lf 14630469643) (lf 14630469643))) (node (node (lf 12148056197) (lf 112157300195382) (lf 12148056197) (lf 12148056197)) (node (lf 14564253833) (lf 1117012562409242714) (lf 14564253833) (lf 14564253833)) (node (lf 2056439) (lf 134703462809670) (lf 2056439) (lf 2056439)) (node (lf 918820090991263772) (lf 8191246172719034187814) (lf 918820090991263772) (lf 918820090991263772)))))) (node (node (node (node (node (lf 286727) (lf 1035913683047727132) (lf 999890383721447462) (lf 286727)) (node (lf 125905692565637) (lf 981901273039798326) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760544960648) (lf 8486529217773582450784) (lf 118760544960648) (lf 118760544960648)) (node (lf 2056403) (lf 1130525565817438282) (lf 2056403) (lf 2056403))) (node (node (lf 112710479093893) (lf 8855247897879028072492) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 136351925076026) (lf 1433647) (lf 1433647)) (node (lf 1974417) (lf 1130485979237498892) (lf 1974417) (lf 1974417)) (node (lf 3178765) (lf 972878683709308936) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 9150611975841031946284) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140413874196) (lf 1080969471202246720) (lf 29140413874196) (lf 29140413874196)) (node (lf 9371954918371161129118) (lf 1103490770423824406) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 94565113888779) (lf 828750302298767380) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 1564831) (lf 131953475846196) (lf 1564831) (lf 1564831)) (node (lf 106115691323553) (lf 9371954912317672259668) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621361844068098148) (lf 1130500274902138922) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 1106026) (lf 8191237156723686408214) (lf 1106026) (lf 1106026)))) (node (node (node (lf 1597603) (lf 8412634117704157593628) (lf 882809992917844030) (lf 1597603)) (node (lf 11879637129) (lf 1008926169741606966) (lf 11879637129) (lf 11879637129)) (node (lf 119860593524939) (lf 1080989262411546724) (lf 119860593524939) (lf 119860593524939)) (node (lf 7986798647) (lf 6051162634893771505672) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 837764095804915756) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 9371981919621785370682) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 1130512367516958732) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162407) (lf 6124985642184786214924) (lf 3162407) (lf 3162407))) (node (node (lf 2214780949) (lf 1026919677798301748) (lf 2214780949) (lf 2214780949)) (node (lf 531454995955236886) (lf 123158993305676) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 6913040483) (lf 138001058627616) (lf 6913040483) (lf 6913040483)) (node (lf 123154362794038) (lf 828755799856988180) (lf 123154362794038) (lf 123154362794038))) (node (node (lf 123705863954589) (lf 8486529193584326639668) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 123159932829786) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574827) (lf 1103486374122078256) (lf 69826572574827) (lf 69826572574827)) (node (lf 1144037459110920199) (lf 8781388857392947822624) (lf 1144037459110920199) (lf 1144037459110920199)))) (node (node (node (lf 10000375941) (lf 10469851164) (lf 8191237178713918963774) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1117018059967332406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480269) (lf 1130480481410842632) (lf 15906480269) (lf 15906480269)) (node (lf 2089211) (lf 7010438362724686807048) (lf 2089211) (lf 2089211))) (node (node (lf 10805715085) (lf 9150503889449974857772) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 954868681233039424) (lf 11879702701) (lf 11879702701)) (node (lf 8120901717) (lf 1103478675661520916) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 7305586270103599759372) (lf 3350935) (lf 3350935))) (node (node (lf 14698373277) (lf 105565196386356) (lf 14698373277) (lf 14698373277)) (node (lf 1126004372998078634) (lf 8855464088253328293964) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57181383196708) (lf 1130496975964553252) (lf 57181383196708) (lf 57181383196708)) (node (lf 1026926274868150283) (lf 828750302432985110) (lf 1026926274868150283) (lf 1026926274868150283))) (node (node (lf 11208532131) (lf 918836583665713206) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 136354743648356) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144046262788341934) (lf 134703329247300) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 136347495776267) (lf 8781532972581023940640) (lf 136347495776267) (lf 136347495776267)))) (node (node (node (lf 1122313) (lf 8855473069064303984668) (lf 999907975907491910) (lf 1122313)) (node (lf 26391299309580) (lf 8412580091001303466042) (lf 26391299309580) (lf 26391299309580)) (node (lf 16040714443) (lf 1103486371437723656) (lf 16040714443) (lf 16040714443)) (node (lf 1148555360443678910) (lf 828752500516749320) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013723795) (lf 131952938975276) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 9150566950839874437184) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1126021967331868874) (lf 137998642249748) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3342697) (lf 792710507210866700) (lf 3342697) (lf 3342697))) (node (node (lf 10805813389) (lf 9150503893848021368884) (lf 10805813389) (lf 10805813389)) (node (lf 140200551866543) (lf 14227947604) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805726941351) (lf 1103478676869480486) (lf 135805726941351) (lf 135805726941351)) (node (lf 981901276059746388) (lf 747680008495218710) (lf 981901276059746388) (lf 981901276059746388))) (node (node (lf 10773132750418740527108) (lf 1026926274868150326) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468229558850871302) (lf 9150593986731289870426) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 974931) (lf 138001460822078) (lf 974931) (lf 974931)) (node (lf 9150359765465805717532) (lf 8781505953182282924068) (lf 9150359765465805717532) (lf 9150359765465805717532))))) (node (node (node (node (lf 286739) (lf 8412553052910864777244) (lf 855785095679164458) (lf 286739)) (node (lf 10846928735012479320070) (lf 116555346772022) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979623499) (lf 8855473106447699329120) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 1130534361910591562) (lf 1728691) (lf 1728691))) (node (node (lf 918820095555379332) (lf 11543167020) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449485359) (lf 9371927876426256826426) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1103473177566429196) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 855758702970912776) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 9150620983040286703660) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99517816152213) (lf 9372026958916594040896) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690018337) (lf 1103500666028621846) (lf 53332690018337) (lf 53332690018337)) (node (lf 98965106638900) (lf 7969714097152671875092) (lf 98965106638900) (lf 98965106638900))) (node (node (lf 14966841503) (lf 8412697181293080428596) (lf 14966841503) (lf 14966841503)) (node (lf 106115624206496) (lf 9150611997831264501844) (lf 106115624206496) (lf 106115624206496)) (node (lf 60480320978986) (lf 1103489672254357546) (lf 60480320978986) (lf 60480320978986)) (node (lf 16643981323) (lf 8191246163922941165590) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 1409359877) (lf 9371864809538799108124) (lf 104465953521726) (lf 1409359877)) (node (lf 12416491657) (lf 1080983764853276726) (lf 12416491657) (lf 12416491657)) (node (lf 42336231399437) (lf 9372026978707803340900) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654621749478) (lf 5903624711100845686792) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1433759) (lf 8043645201829859950636) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 9150666026733141884986) (lf 16040583343) (lf 16040583343)) (node (lf 46734747664404) (lf 137998105378828) (lf 46734747664404) (lf 46734747664404)) (node (lf 3309863) (lf 7010429357724455305228) (lf 3309863) (lf 3309863))) (node (node (lf 5972959255) (lf 1116991671687888948) (lf 5972959255) (lf 5972959255)) (node (lf 16711688377) (lf 139651667968076) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 1103490771094913056) (lf 15369789635) (lf 15369789635)) (node (lf 139646432886791) (lf 855785094202769428) (lf 139646432886791) (lf 139646432886791))) (node (node (lf 123708011454621) (lf 9371972909123995729972) (lf 123708011454621) (lf 123708011454621)) (node (lf 8338874188302428700867) (lf 131956025983066) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438324327) (lf 1103490772168654896) (lf 69826438324327) (lf 69826438324327)) (node (lf 1080989263955099748) (lf 747685506053357600) (lf 1080989263955099748) (lf 1080989263955099748)))) (node (node (node (lf 13221666949) (lf 8412724189696705167388) (lf 8191246185913173721150) (lf 13221666949)) (node (lf 102816082649251) (lf 1117019159478976566) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 1130485978969063432) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 675614717875765256) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 8265096202707324796972) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 123158187999296) (lf 16174686383) (lf 16174686383)) (node (lf 16711885013) (lf 1103486372243030036) (lf 16711885013) (lf 16711885013)) (node (lf 3162439) (lf 7305631306099873546252) (lf 3162439) (lf 3162439))) (node (node (lf 102265185861778) (lf 8486367063997741006900) (lf 102265185861778) (lf 102265185861778)) (node (lf 35738356211759) (lf 8855473095452583051340) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099004218327990436) (lf 138001058660388) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1116998268757737483) (lf 8191075027137100775446) (lf 1116998268757737483) (lf 1116998268757737483))) (node (node (lf 11476983971) (lf 1008908577555300406) (lf 11476983971) (lf 11476983971)) (node (lf 15369609413) (lf 136354877866086) (lf 15369609413) (lf 15369609413)) (node (lf 1144045712428351662) (lf 134704671424600) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 1144046255808168048) (lf 8191327234213792120864) (lf 1144046255808168048) (lf 1144046255808168048)))) (node (node (node (lf 106507) (lf 1144000075715657756) (lf 8781650096957661364312) (lf 106507)) (node (lf 97318390292621) (lf 9371810782835944980538) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695949) (lf 1130512367248523272) (lf 1695949) (lf 1695949)) (node (lf 3187075) (lf 8191102041038283653128) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 981879283881033772) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 1008911876761583680) (lf 3557187619) (lf 3557187619)) (node (lf 69825498701903) (lf 1130491477466808342) (lf 69825498701903) (lf 69825498701903)) (node (lf 3187075) (lf 7231979437793722482700) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 8265096207105371308084) (lf 1302559) (lf 1302559)) (node (lf 1144019871287689374) (lf 8265123246295321624660) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1108016365720846502) (lf 1130507971215212582) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1026937272333533268) (lf 7969759134248457289750) (lf 1026937272333533268) (lf 1026937272333533268))) (node (node (lf 15369281699) (lf 1144019866924613686) (lf 15369281699) (lf 15369281699)) (node (lf 15503843527) (lf 8855464095949909688410) (lf 15503843527) (lf 15503843527)) (node (lf 679987) (lf 1103500669115629636) (lf 679987) (lf 679987)) (node (lf 98966515908636) (lf 909828290939273254) (lf 98966515908636) (lf 98966515908636))))) (node (node (node (node (lf 1204357) (lf 7822284264148849655836) (lf 7305766430581369323562) (lf 1204357)) (node (lf 11745419427) (lf 14630469686) (lf 11745419427) (lf 11745419427)) (node (lf 99739700883462732043010058) (lf 1144037459111002208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 1103512765085892696) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 1035922479140749356) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 9371954898024021098554) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1103478675124649996) (lf 14698586323) (lf 14698586323)) (node (lf 3211543) (lf 8781541966586139164680) (lf 3211543) (lf 3211543))) (node (node (lf 954862087519248516) (lf 1144008871808679980) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002839869819446395028) (lf 8265096220299510841420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332622901280) (lf 1130534358420930582) (lf 53332622901280) (lf 53332622901280)) (node (lf 1008905281637974068) (lf 6493992585651732906004) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 4362346525) (lf 9150566944242804670516) (lf 4362346525) (lf 4362346525)) (node (lf 4765294659) (lf 9150621005030519259220) (lf 4765294659) (lf 4765294659)) (node (lf 16175177933) (lf 1103500667370799146) (lf 16175177933) (lf 16175177933)) (node (lf 1080983764853276683) (lf 8191264178321450680342) (lf 1080983764853276683) (lf 1080983764853276683)))) (node (node (node (lf 2483134469) (lf 954848890023739420) (lf 108864000032838) (lf 2483134469)) (node (lf 101166211170440) (lf 1035951066443415606) (lf 101166211170440) (lf 101166211170440)) (node (lf 5167939596) (lf 9150666050922397696102) (lf 5167939596) (lf 5167939596)) (node (lf 8121139304) (lf 7969660047360073564168) (lf 8121139304) (lf 8121139304))) (node (node (lf 1187857) (lf 9371810775139363586092) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 8043699256020504772672) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098997070630109380) (lf 1130485979774369812) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244331) (lf 7969660049559096819724) (lf 3244331) (lf 3244331))) (node (node (lf 5972860937) (lf 8264979113515059462196) (lf 5972860937) (lf 5972860937)) (node (lf 34088820293674) (lf 9371927886321861476428) (lf 34088820293674) (lf 34088820293674)) (node (lf 1035953273856082082) (lf 1103500666699710496) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 12483354682) (lf 1071957876316946452) (lf 12483354682) (lf 12483354682))) (node (node (lf 1008911880453079196) (lf 9371981916323250487348) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55530505150469) (lf 126458870415456) (lf 55530505150469) (lf 55530505150469)) (node (lf 140203907735783) (lf 1103500667773452336) (lf 140203907735783) (lf 140203907735783)) (node (lf 1144039658738401380) (lf 7969786161343779700768) (lf 1144039658738401380) (lf 1144039658738401380)))) (node (node (node (lf 73735) (lf 9150593952646429409308) (lf 999903577860980798) (lf 73735)) (node (lf 102266125508770) (lf 139646433312822) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731143) (lf 1130493675550572552) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 828750301493461000) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1450129) (lf 8855392013067104190508) (lf 1450129) (lf 1450129)) (node (lf 16174686381) (lf 131954281152576) (lf 16174686381) (lf 16174686381)) (node (lf 52232909905995) (lf 1130512368053829652) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293511) (lf 7969732107153134878732) (lf 3293511) (lf 3293511))) (node (node (lf 119859250970770) (lf 9371810779537410097204) (lf 119859250970770) (lf 119859250970770)) (node (lf 69823216705591) (lf 1117004865827848268) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616135) (lf 1103492970386636836) (lf 61029942616135) (lf 61029942616135)) (node (lf 1026932871938015243) (lf 6493992586751244533782) (lf 1026932871938015243) (lf 1026932871938015243))) (node (node (lf 15235113123) (lf 1080966172666970166) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 17046683754) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129789796400) (lf 138004682702958) (lf 62129789796400) (lf 62129789796400)) (node (lf 6641602571436743295004) (lf 765702103586127908) (lf 6641602571436743295004) (lf 6641602571436743295004)))) (node (node (node (lf 42333143932933) (lf 7527082324569524437036) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390243469) (lf 8412670162993851039802) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079631) (lf 1130522262853320712) (lf 16175079631) (lf 16175079631)) (node (lf 3293443) (lf 828755799051681800) (lf 3293443) (lf 3293443))) (node (node (lf 5704491029) (lf 8412724198492798189612) (lf 5704491029) (lf 5704491029)) (node (lf 12148170915) (lf 1026926275271098432) (lf 12148170915) (lf 12148170915)) (node (lf 123710025195679) (lf 1130494776001740822) (lf 123710025195679) (lf 123710025195679)) (node (lf 954848891969896476) (lf 5903633724897170210836) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 4228112407) (lf 8855392017465150701620) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 8855419056655101018196) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 1130514568285077542) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1117009263874179083) (lf 855785094336987158) (lf 1117009263874179083) (lf 1117009263874179083))) (node (node (lf 12148121765) (lf 1008918473160097846) (lf 12148121765) (lf 12148121765)) (node (lf 13356277897) (lf 9150621008329054142554) (lf 13356277897) (lf 13356277897)) (node (lf 2007267) (lf 1103492972668338246) (lf 2007267) (lf 2007267)) (node (lf 810733701947621404) (lf 1071957877524906022) (lf 810733701947621404) (lf 810733701947621404))))) (node (node (node (node (lf 1335431) (lf 864776897476165660) (lf 972878686393663536) (lf 1335431)) (node (lf 11879637157) (lf 868406) (lf 11879637157) (lf 11879637157)) (node (lf 120410282221763) (lf 1035953265735155812) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 1130534363252768862) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 1144008871808253996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 9371972912422530613306) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1103486371706159116) (lf 14698569875) (lf 14698569875)) (node (lf 3277089) (lf 1071931485487693832) (lf 3277089) (lf 3277089))) (node (node (lf 86871553228934) (lf 918833285130797108) (lf 86871553228934) (lf 86871553228934)) (node (lf 30239992635415) (lf 8855392030659290234956) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321377) (lf 1130496975696117792) (lf 15101321377) (lf 15101321377)) (node (lf 112155286749191) (lf 7969741118750436147220) (lf 112155286749191) (lf 112155286749191))) (node (node (lf 6510092321) (lf 1008905279691817012) (lf 6510092321) (lf 6510092321)) (node (lf 13624713411) (lf 1144030862041235540) (lf 13624713411) (lf 13624713411)) (node (lf 15906480301) (lf 1103512761998884906) (lf 15906480301) (lf 15906480301)) (node (lf 1035951068658057312) (lf 1071939182069088278) (lf 1035951068658057312) (lf 1035951068658057312)))) (node (node (node (lf 9463472261) (lf 119857237147676) (lf 1071975470918910040) (lf 9463472261)) (node (lf 58827831877675) (lf 1144037459110920246) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 1144046255204073578) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905708437720) (lf 6051207670890045292552) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214731785) (lf 8412634126500250615852) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 116561118134336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070629994644) (lf 1130493676355878932) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244337) (lf 5903633720499123699724) (lf 3244337) (lf 3244337))) (node (node (lf 12550660253) (lf 8855274923874838855732) (lf 12550660253) (lf 12550660253)) (node (lf 105015911276715) (lf 9150593979034708475980) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731139018789) (lf 137999447556128) (lf 57731139018789) (lf 57731139018789)) (node (lf 918839882200645643) (lf 972858890352525332) (lf 918839882200645643) (lf 918839882200645643))) (node (node (lf 1335331) (lf 9150666023434607001652) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 139653010145376) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203907735727) (lf 138000521297968) (lf 140203907735727) (lf 140203907735727)) (node (lf 1117019160485757030) (lf 972878685319921696) (lf 1117019160485757030) (lf 1117019160485757030)))) (node (node (node (lf 1122439) (lf 8855464061865049227292) (lf 8781623064364780814404) (lf 1122439)) (node (lf 26941055131661) (lf 7822284280641524072506) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827023) (lf 1103478674856214536) (lf 1827023) (lf 1827023)) (node (lf 69826371108926) (lf 8191075019440519381000) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 1220755) (lf 123156845821996) (lf 1220755) (lf 1220755)) (node (lf 12953460881) (lf 8412697187890150195264) (lf 12953460881) (lf 12953460881)) (node (lf 6107578442) (lf 1130522263658627092) (lf 6107578442) (lf 6107578442)) (node (lf 3318163) (lf 7969759128750899150860) (lf 3318163) (lf 3318163))) (node (node (lf 2147721228) (lf 8412634130898297126964) (lf 2147721228) (lf 2147721228)) (node (lf 106115691405471) (lf 119860995244116) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808136231) (lf 137999715991588) (lf 61029808136231) (lf 61029808136231)) (node (lf 1144026464598868044) (lf 828753600967917590) (lf 1144026464598868044) (lf 1144026464598868044))) (node (node (lf 29140078338053) (lf 954868679756480566) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630279) (lf 8412724223781565628506) (lf 1630279) (lf 1630279)) (node (lf 16175194289) (lf 1103500668712976446) (lf 16175194289) (lf 16175194289)) (node (lf 8412490002516081475612) (lf 972878685588357156) (lf 8412490002516081475612) (lf 8412490002516081475612)))) (node (node (node (lf 81000834017446539126980612) (lf 8264952087519248678956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 9371900854828492554298) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079629) (lf 1130534357481406472) (lf 16175079629) (lf 16175079629)) (node (lf 3211529) (lf 7969786148149640167432) (lf 3211529) (lf 3211529))) (node (node (lf 99516339626131) (lf 9371954890327439704108) (lf 99516339626131) (lf 99516339626131)) (node (lf 837768498751226002) (lf 1035933474525855808) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 140202699612319) (lf 134702523662358) (lf 140202699612319) (lf 140202699612319)) (node (lf 1116978477548142603) (lf 8191029990041315360788) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 10805829783) (lf 123157382692916) (lf 10805829783) (lf 10805829783)) (node (lf 35738289045536) (lf 8486511196778003169364) (lf 35738289045536) (lf 35738289045536)) (node (lf 66528037642341) (lf 137999850209318) (lf 66528037642341) (lf 66528037642341)) (node (lf 15033491552) (lf 999900282413105174) (lf 15033491552) (lf 15033491552))) (node (node (lf 15369412773) (lf 1080976068271767606) (lf 15369412773) (lf 15369412773)) (node (lf 1777861) (lf 1144034160576118874) (lf 1777861) (lf 1777861)) (node (lf 2023651) (lf 138001997692998) (lf 2023651) (lf 2023651)) (node (lf 954848888547098652) (lf 909818391173873702) (lf 954848888547098652) (lf 954848888547098652)))))))
set_option maxRecDepth 524288 in
private def p34279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c1f1467588b619d28b3c45308ae37e233cc6a70d5e19bc33c867d0dae450a8b2c693013d458e04f868f0d2619bc339867d0da6450e8a18068a2c31bb4369515d8d5e1b7c36b5159837e09628aac1c5042136fe0c58dad80c2049233ac6490ce9246e48d8dad18c202fc8aa8d229b6305ac0d94dada282010c6d8818722b2246c05b8da5007e35a46c3864d0c0a17f42fa822f0ade36fc6a5854d04fe15646d68090a2b708fc5514dad888a10f46d68db50a7e162460f51498c96191c8a4515787360fa248dc1871b6245046b4804322b6455c48d51598c9645628adc64b00e2361c8acd0f1054e008c12c491b92360a6402d864b0c8e027c34986730d560dd41538d87038a45628aac64b0c8e45541b65157a2ba36ee88d8d229b63010c48d91411ad20a6402d864b0c92191c89a8c9921f201bc6c3836d22ae456c6d8809f06ea02cc8ae8d23220e33f40bc91291b76457e0d78506a2bb05c48838cfca2b7071414c805b0d2619cc3559159842215646df51578c96191c1b68c990176348c8aac3851b4936c6037816f0302027c05d8d229237192422984571b6a43146d8490d8c8e243448d8912a2a706041ba491b8b5e246a8a8c07104be02f400342c38586027a8a7c07b057e1a248a6c6f10d79452e22d80b4a2930e4c1b646998dda1a62587c647161e2c1c2d78b00a28f1a648a2c6ed0d250b0e34a82c30d8719e43615143800a0f8a003c28f0c920afc88286bb000e016402e866f19f2342435990c5048e162468651418556440289fd13f1a9d43f60b590fca27f09746c5513d8ba6367288ec64b039e0962886c55507d1370e85e82be8087010c6e1864b0c8e44741b64043a21a010c326864b056609fc89bc2a7226d44e6145805b0c96191c8929104a21b44340b79139008609cc6d0807104ee370c144818f1c3e43ec0c58d1700b206046a080c3013e1a3c33786bb04b60afc3258647224b0ddc1b65121a2421a9a88dc16722514436886911b227a31fa88dd11b0156449289ec22f1bad44ee37786a6a273061c02191350542192c323911d06e144de12c80231ac544d6326864b05020a141539130a2670a14898c1c904b144be37786cea25b1bc4348512b8302192c32382a1070e0dc2021c0431bad44a6325864902a5010e02180ab2201449e325864703020e141b84043808644026b1c18721e1010e02190f91b42192c32380af0542370c12e8d6306da0e146a09125045e31fa892c133025a33ac68b912381ba047a34dc69b0dd21ab2890c6ef0cf9447e32388eaa23b0e0c6eb50f98c96443a021c043030e441a33ac43d084d010e0c3864b0c92191c0218e1f0cea0dc4059850a8ceb010c70f8d1700b2061c87c86490c8e0ddc88080b3050e0a841538dc31b4201c433a909d1a81446e32591198c8e0dd2021cd1700b2061c325864721f6010c039911106ee0dd4324864b02a643e405982870542370c33a91051a8202f40b38cb2a22f19e435740438086238447291158a521632889c6af013e19e434a51118c96191c1b651078c961924883510f854e095287cd0f9221b35046eb910b8c96191c884c38506d943e60b7864b0c9205c488440e5838a083a021c64b0c92191c1b690f9220202bc059828705560a841538d831b86368402d80710086442c70f85070c9619240a98157035e03946a081711a2d442e325864902f2442668b910781ca055a021c3770c9a192432386050bea19d46a0909d1c3e43ec88280bd018232cc63f8043012211142a55105857e440e04f86bb0dde1a3a33ac64b0c92191c06182bf0d761b0433786750d1e1a7c04f90fb1c3e141c28681a302b2054a880c64b0c8e43fe0c38374a1fb011c04650fb8c9211542288e03218a383a87cc64b0c8e028c87bc0a506e9010e32686050bea010c0228550a1eb188c32d50f383fe430a878c64b0c92055a877c4690a150dbe30e863686db0dbc057836ca1db192c32382af0b9e02c41b84f918b6e199a0e9c617079a12da0e8c1d103a618427b0cf931ec215647c850eb8c5243a6309832f0c81439e30984cf0c7d43960cc8512a1c7187432e50e1890e02d286fc6130c8143760e58028a1b7189432e50d9833e0df286bc19b06f9435632386290ccd434e06a839285cb184c31f42d185ca0b4405a50d18046009429b50cf8c0a17dc32850cd854e0942865c2a504a5432631283510645431e18780e10219431623183a50855430e30c8329062543068608b4f969e15e42bf8b50969f2d6c2bd8b4ea1832d245a3857d168542fe16090bd8d4e42ee37786baa173191c32850b7814e02c40da46d58daa42d6374869aa1670bd418941cd815a00a20e5c1cb039a1842858c6290a0142be032863f0c560fc2856c46d016942ae07184a0a153060c28150a7819a42960bf81b4837b037408741b7837a028c0db464589a21912851c6130c894286323864b1559427e15185cc8a0b18640ff855288470e7c21145018a0a02c4280509d8306147c22f8506884710e422d8422a13708240fa8028a133188484bc4c90c71425620784d8a1270aa412a5091839e0942847c59f0ca1423620784dea11711cc24280b4a11303b40a850879776130c5b450858c4218e2841c499093600a2840c63920ff17a4181507d8b5216ac04f507b8572176a83cc2f306960cda83bc1cf054a087283ac2b904c9) (ReplayFast.packedGroup 6 0x275489ac3511b8944960d7838ea203192c12b8255004602bc8784641a24a0d24320833d05e60bb489a834d226e44044f551378bea1924304864b13d624ac1c6831502fa30fe06f81568c830cd41a485f50c121814323864d143e0d5c1a58b0b0c82430c4de9137065e31048a0817d071e0b8461f854d1856357e0f0857f1abd45063238609218626f488385f50c921814326864b02ae037c89e854d1856078465f8d18a27b08f41c4911b0ce632641308d4aa26f0e340be911b193a09846a746418c92191c2fa86090bfa192c0ed9139071a05f4320815702a6310406f81af062a305c89b89bca273076c3238329227944de2649080a26b191c52b51278af618da892c33b224a43f412d8c69220e340c8938ca1018a45a4884816719a2049c695512784c2097c6a8822d1b514496324864b21fa441c681910ba21634ac0be815701be44460948cd0a217441c0968d02a20f061488351098c92192c06f816902a94406194892aa1fb440487cc2af0542001a705c2f306ae0ce26ffc0c721f937b624785f09b6318142fe86471b3b15cc2e74d9188c202d26bfc289051635926bac0c522d1351e06f8d62997f32fc0938cf2994f30cc157910098df01840c5811e98670acc0034c2185da0c0a587c6ef0d6519ce339918519292a8e3248427194e10b4016807c92371bb4355490d99f2463c6624681818202f4623467384c6097c6a3466f8dda1a021f1c64918e64314637431f80b2027c8a3811c800f192c323836d07c645045878d770086246c6df866f1bfe35940388649218a35d422b85fd0c0a15dc8be8cf7063e19343258377070a34740b880070bc635fc11f85d30aae2a8a337c649218a35d422b8cf70c96191c8a4836d0302454c1bb80b3054e457c6b2915122f50f8e32483e32292454c059867307c62c3c6e643e380b60c7c5878dbf0086246c14791410c9a18142fe866f045e178c2b783e31a1a31cc70585d30ab204b469a9127054e36548ad917087c708bc32490c522f20f8c8b7867522690f8e32490c522f237fc619828f07c6174c367823f1b390f8e02d86471872456c2d88c5d1b2633e409681291a3e33141f18181224e0e1464a80a51b6119be18f8b0f12364504021864d0c0a17f42f1856f0cde35646af8dff0ba6156413f8d4722b645ba337c6050bea19342a682351bda19bc6ff827f121a174c2d28d9d04ba45ba486c90d04ba098c6c98c951b3a157c062803f1842024429f84411b2137fe32586490c8e37fa337c1c100b60a3c3268df91c1643e4108916f0ba61a9c13f866f054e1aec8a982c1018634d26f6c649218a382c2e98559184214fc1fb8deca1f3096c12e90f91b29350e06a8521037530ce06080bd0cea311a18fc64b0c8e0db418f8b0f2282010c32586490c8e18142fe8c33218a15dc6a18d651bff0a9c12c80270856362e05883749a8719246a180b30ce5350e32490c50c96191c1ba80b10856009c12c8d930abe2f2a619c64b226e365218fcb0f063e373418f914922a602cc3248673885600946b1431f80e22c3c6df891b2282010c32686490c0a17f41c285e30ade30cc8c391090ce605c470580c3063e431422b8dfe994f19248628427087a329a619c6491aee35fc86285d31aea155c6194d3f818603046294b0f923645040218d431b16442c2c48b0f018644441c28672961f010c8858589231a362c6a1845300e6246c1479141063e05bc0b88d3f04be19cc1c2864d0c0a17f42f1856f161e0ae46198559223632ba587c64715fe2c3c2d68b0a9a7f07143258647048e1acc33786bb224a0afa339c64d0c0a17f42f1856f221234fa18fc05b051e192c3239139013e097434786930cde19cc35d86ab22aa039418f836d06ee0ca416285ad227b0c0c4de510ba31a362c6a1805b0086114c039891b051e460487c913d2216347c0b8809f0d2619cc355812d18ba08bc6ce8d470ab20704108510b8086246c03984531a86362c8c69181227a442c87c8181224e0e1405281b32236059464a8cc504c6351c117918f8252317289ed0f9016e030c06080bd1a3e317464a8181070a00fc04884790375442e87c913d02e2442c68f513d80b60a3c89e9102a30346346c58d4300b6010c229807312360a3c326825b226a460413f822f1b3a31742e980c1220605bc0b8911b1a3d46366a180431b7e246c8a0864b231a44dc67c518d8b12461a8c5c6b52313453416051878c9a18142fe85e30ade3454884c5d30ab230ca6c5cdbf1a0245248a980b30302192c323836d1b1605e43248647221237426c5cdbf2292454c153864b0c8e0db41bb81810086114c48d8d8b22a2446c64e518584ba32328c1c64714ae294c2d68a4a9a8745046a18d6ca2bf192432381791af644268af91289a87450432586471a86442468e4d438086450448d8dbf2302359467b805908a601cc14780c302e235fc2e9910304ba350c117812d18b546063259136a2a7192c32391529bf335dc2af8df8a2ff1bc43445103a2060b028bec0bd22f719d464851798abe15646ff517780e2016c0e29155048e1aa437886b4a28b45143555175835e0e4a8b9c05b22a9456e325915b186545c66bb8c7322aa030485f516f8c8e242c48885a7121945b604f807d22d71a3c3778686a2d300fc04646cf8c96191c55385a715410f8e016867900d2084433e80110cde)) (q (ReplayFast.packedGroup 6 0x4b46984aa3825a3502399c71d06e205f40c48187220e05bc02b8cf719de340c6889111017e45c467c80710526027c34786930dde1bb433e86d3154634342c487331a2d2a8e05880af0152015c32490c5085634240138395221a0872399c0b1015e015c32385cf0ad215548a18d088e3b05f40c48187220e05bc05780570e662a8c6778d031a2202fc14b91710e3a45dc04f86930dda1aac057864b01ca083c8ac8cf88e3b441c0c38aa31a060a5c0be8cef017e1ccc1b88057071e33f41bc871d1abd2a8e0be806720fa2a8c05f8d3f1a452a8e399817d0312441c0b780b100ae1924325916b052e42ec0968cbb1a76442406f8c8902aa01bc0ac916f0d5e1b7c551516f815e192c072820f22b2347a83ec17d031245bc83e9179825a34ea8b7c17d017e02e46449109025232ea83ed16b052e1ccc1b8817d02de02c405780570c8e04b48b7873122f20b5c2e58a5b1a82169483e9145a28a084a8bcc6470c96276c880889f047e347a8b7c17d016202bc323865715fe35023a8c6490c8e192c519834d13991cce8b7837102fa061c88380570c8e192c6778d03017e0a5c8bc838f22be0de46af873306ae1d426afd10702fa33bc0c38d0306f20624688917102de02bc323864b013e4414347825b0dde440435d8cf9058a08fc2e88d5f14dd45e688381891a2245c40c38d03052e05f467780bf06e205bc05880af00ae1924323864b22ee027c34786ef0d0e45e4643802d217632dc06f815502b201f403d842d04b6109c8808d0d19f2162457f8d16a2f3441c0be8cef221204cc65b517780e201bc67c826f190d45c6324845108aa34348628d08a2df05f40c3832122d145ae0c3817d22d304b4695515f9b520c8467e515b8c8e192c8aac2a121fd44b6009809f225a19c235cc6df0d7145260e491488db31b1c36c426f8c9609bc12a5153a2d6027a8a8c3c521354526325826d04ad42ee09490ba8e7718142fe86470e75451e337868a97d72fac2078b42848b01c412251418b7218142fe845d0ad944e61a6837aa26f19343259135850a0a0c88ec29d04b1444632590a095471a54346809f08a211545518d34a17704cc67750a1839e0a9412c4e1d81ea03e441b4dd18dbe19da6afd1070c8e02c40c485cb1a22195c68b4ca1802e00fc0b6815495ff177c2e54aa1891e2a6626384ac94d7143c2748523177128b634a809e9167441c68146b3824e0c12320c2ed06090dc632486470c9619041b890fd220e22cc6d48d0300b21acc69580c302e22a6405780b10312378c5358d8d04b244740138d6f08560a2c6ee807308a2440c2e885cb145a37aa535c0c30c8e01c41448a6b1bd6172c2e785d10aaa440c8bb84551ade15a46ed4a6b88b229aa54cd1071166340c3598d2b02e201646d486490c96055c0a98023003a009406f816d1542363454c8aff1bd629ac226845308563772535c28900e2030c5354aff88c2032c05a4a999b52363414480710186192432380b30856377454c82ad1ade45dc0e28555048e171435a85d123112a666d48d8d051201c40618a991bd52a868838d0302e2030c02c86490c96440412c808b01660a1c15484271bd637740398a9988a629ae8818a2d8ba6379a359c8b3220e340c02c8da90c92191c325817d02ae054c88d8023004a037c0ac8ca119a201bc05e803500f61a2434386f10dde1a443598a2d04b202cc14382a9085637ac6ee8453013e42740bc8de2945b32840378da91b1a0a2412381c5038635bc6a882211b8927ae6d486490c960ddc1c7817d02ae054c88d802301be05646508cd100de02f401a807b0d121bc435e82bf050e0a2412c8d8c9167192430285fd0c8e193432589eb14d622cc1c5838f065e0ca40be815702a6446c01181af05020a1412c822103f602cc154856f0a0e178c54c8a2d137a0bb489c4a2d953219241ab8a2d14aa28e45218a4b230613ac2bd90729533192432590a1151a2aac5498a99154213ac2bd8e1c93d70ddc32589eb228e4282554c6b321760afa481c2ed067922ce3258902914f191c32588a7122e0d344594a6b8c8e192c55488a6920727ac53543718c8243f41b88647120627ac1698aa9922e0d5c44c49eb8c8e27ac1a58357161527ae3238a57069a27aa481caa90566379c1bd86050bea08ac326854d120608942fe864711662bdc16b82c7160e15e439d8afe92070b4c19782e11226240c2bf891495530dc43238aa905a6245c6af889895530dc43238aa913d62c2c6afc3571b892aa61b886471b8a0d341a58a5686e3192c85088a705ae0b4c1638a6b06e244dc3258aa9214217d430285fd0c8e1934112822b0a9a275454c83511bce15e4550873b8ade15cc23585ca86e3192c323818706e1190687e91110c8242843258d5f13aa1cec89a8a6a8e77192c39d8649151a42841c682cd05be05f40a980b5035e2a4c275845f1ba1357e15990a10bea1814326864b045615344ea8a99227a29ac197832905c22aac49e8d5f155144f61a8837aa2231904850864b21fa44446d4913d228e29aa89ec25b2202361c8838cfd1b524504325838f13aa05f489e8321044235a2888d1410c9619248888a6b065e0e3c4ea8aab02fa054c0d79099152544468a090a10c9644448a3c35113a9444612d9101220e340c6c6825d04be3544650822f221244446345141a142192c1c58a6b226f) (q (ReplayFast.packedGroup 6 0x277262dc05900b633da62bc371220e1a3c32486470c96316c6398c53189e016c14b807302e60c8457f8c7f08a6162462e9101229209bc14e825904b6315c6238023017600dc66190f1081e0624519865718f1047e0bf811e9bf305fc05a4dbb804e0f726d8c0c301763262551c46b154536862098e1e9b1b18942f84d418552173a4e3c647138e0d345014d1780b608424eac64d0c9644cc12a49c78c92192c4ea89cd081e271a671c64719c6460c2d785a514b5344606b8ceb88ba02d2671c6491456292c20789fa99b7035c66bc45f0169330e8a9807e8cab330c63443358caa0cd48d64cc384623712486c2cd01691d4616780b485271d4414982911add1d468cf8d8c8e3b1cec2e346cf81660dd2347c68f21f2192c38e91190d1d1a4e15083748d1f1a3c45986490c96442a347c68f0c921c743258157004a45f2347c6490c961c740ab80df220e336c486868f0c92192c38e815701be441c1b8911119c51a3e367871d0c92191c883868f02ee46648778d088d1f1924325871d02ae037c8838cdb121a43ec8b891070c92192c38e81570046037c66b8ceb0d1e11442298e188d1f4404324864b0e3a055c06f8dbb220e468c6888cc300e6015c04f86930dda1aac34786ef0d761a1c12d8371058244142d287511a3e084c207800303820c8403f8cf304e6321a688ccfd02523322675c6490c961c740ab80df220e46a48d146cf921a1b3c88891a499c732cc671858919d5338e0948cc49967350468b46cf8d9e466422f91788d9f2434324864b0e3a055c06f8023220e191c66b850b220e1924325871d02ae037c661890d22e243ec8838cb30c92192c38e815701b236ec1ef916719c63444880825b0d9d32ce2fe83df0c0a15dc0398e0f1bf21e12367c3df0bfa18142bb805719664414881855f0d9e0d2c8a24d119b6a457c67e8073063d338e8838dbb07be459c02b91431b32469c038911299af192c0598da0921b1c74324864b08c2243403182ad2252055c05a80df23392436230917908c21c7432486470a16441c38e86490c96055c06f8cc322e211846d891070e3a44a46dd86490c96055c00e80df23560aa40129187121a335c1f88cdb038a01c48b584511a2204a467151ab8e3a46aa66bcd090252335a8d6c4d70be136c6230871d0c92192c8948157003a037c6d882ad235702d48cec0d5019605b26d8c461220e45e48b88dbb0c92192c38e815701be36c4154914319b545e638e86490c8e142c8cc4dbb8e3a02fc0608dbb22f1450e1cd844f00e6461c324864b0e3a055c06f910700ae027c34886930de21bb433886ab22864674661ccf70252330a8cec6490c961c740ab80df01b2441c02b81c5002600bc65b832101c9450e324864b0e3a055c06f9107121936c61ef8db0991332248a18d86a2e345c438e86490c964674215802502ad467657f91710e3a467414e91a58c92192c38e815701be441c8d251a98c92192c38e815701be441c1b885891219469e324864b0e3a055c06f9107234532ce324864b0e3a055c06c91072332345c6c18321063e02fc05c8cb2a33b1924325919ca34301c418f517181661c748b88aff01661c74324864b220e055c01180df1b4309648d24d998bfa18141ef85771b3236848d051a586e224348d1858919b734340948cdaa347345c675c12919d52436033890c9a83162467c4cb39a82446c6594da19b42157c6b251a18c8e36846b28cf90cae0c84528519f852e35928ced12902ae007406f80b50192034c0b6519ba25e19f257fc46115fd46660bb817b220e3442545c573151542f602b90bc94c71d445314e1f86f2298a70cc71d0c92191c70f8507213a146c6a081391c3145a61cd9168a28b451404f5197852203928cac0d723212bfe32382a315fd464e36886dd8de21b728c8c29d01691b4e16e80b4800b027c34786930dde1bb433e86d3000a0f828c7c64908554636031829f01692a8e1568aa2a2d7015c8b54005800a01a2889cdf92225462622f850aa30f0a3414b8d68a30b0c8418f426f853a09ba8c0c47d016945c6324845b01ae45c42154deb808637aa8bec45b085545ee33786b6a2c703042279162a17b0b1485e80e4a2f3030405c8c98a2ef030422a855d22c545c601080b4a2d7155468f4d9d88c218142fe864722220aa46ce50bb80ae42ea1adc65706b545a62c484189547191c551516380ae458a8b3d1671c06113c70751598d1e027a8a1cc89051a3632889c1c51a3d2a3e057864b037e0714547510d8c92114422a8ddd218a376a87dd0fb05320a6c6b750fb9b060a5c6f550bb813e1a3c377867d00d1347e8898210951f096468f47518c92191c325875106960d445474a638c92191c32589e315d20d5c531507d8cde1afa69dc07100de01cc681cc950cea3652644c293051236a2399cc89221232ea38ec73302fa062438e9178954715a42e7471d8e661c740be8aa3025a3472551c73302fa02c405786471546116422a90fb1a06173a551c73302fa061c8b491110e6605f469d8aa30da61bb4349817d02de015c0338071052641f404f80bf1a7e0894691507d80ae0a4c69380bf013d34c61bc82c495472a8c399817d0162015c324812d1a6a43142158d31072a0f82551d1110e660dc40be8aa30b1234ee0968d1e95471ccc0be80b1015e191c55185cf00ae15548ab8d038ad2) (ReplayFast.packedGroup 6 0x91a1f2c05d07c901ee037807a87c301741f043e980ba0fa21f3c05d07cd085602d82148427016c109411d80b2047220bc073082d01f6037807c883301cc20c46e38dda1b8a352c6ed0d491b9637791588cdb1bbc33646db8dde1b6a363c6c70dcd1b3636386cc8dbf1b7c37546cb8dbe1b9234fc6e90d3d19c637886708d471bc4365467b8de21a8a009c67b002519c633880128cdb19b4009473b80b6465a399c62b21cd1b163238f908d770134863454d8c2a153218bc619062d0c6630c8318843b018c10e466b8c8e19aa333c6470ccd199632386648cd3191c33444b98c2e12e2273c64909cd048603081208a9718542a545538c2a154a2a7c6150a9d154630a8550897f185c25f44bb8c2e12ea25bc617096d12f630b84bc862b186418a431b8c320c6a189c6190625190e3098642868f192c1a3409f8812027a1f1c68f07c51ad631582e48d5f186485946ab80c641da353c68f18f11a663478c768d2b1a3c63946918d1e3182346c68f18b91a263478c528d031a3c62746778d1e31a220ac16b082919ce1578d908cab2aa4123463f82fe17d603091228b170374091c06102451056063808f211e023208fc061023d10462cf827e87e30a340618379057d0496030817f02490dc68a686b4866b060c28e81b484df01941f842118d321b12107c0d50375027e8ad80818102027c6e640e581ca08fc6e1409f813e02046e2409f813e05f48948165223601cc883808106e209bc1c5868114c6104c207820f22223224680805902ee084411186731a9e333464e803b017a330a108c26f01023692107d10701020dc4137838b013e1a040be911b0c9a277419a8d82813f02046e2826f010231fc03983710716298c209809f2222088c644820f19123694693817700b2030c1bc913f2209083e039910719de33f434883790b15027e883808106e209bc1c58a63082631fc039864b18b627748c38d99013e083c057816f042236942088d272262192c0618379220a271411f8127198910463269109066b10042254211a20e33bc67e80c31abd083e88383711b3232842fa86490c121814326864b2252055c01180df02da0c54045820b079e152a040c26f220e1a3c0408c731bba36d46868229045e461c02c8d771ab20c840e0820f0d5e1b7c346821102fa446c8948cab02b20a4e03780bd04c600dc03d421184de02043478c73045235dc1178d59038237748c391071a1a0164190820f0d4e1bbc35d8db506e2192c1c78d3501860de44e282bf047e096c8808d9481030dc488385f50c1219340398335045208bc62d841102fa446c0669129050a05640b2910106320a4c10880810ce610541bb81af13d601cc324864702ee18fc882844d08a2104c2838d7b0642224231fc6050bea19342a680bd192232bc64683210802225429f8ca2882b17d42fe81bb0662134431f4081852619341428c5b00e619246b48cc91932352c6c3915f007609840e0820f11221abc20786df0d1a0202108cc5b19ee33f468a8cf3190e32dc33981c1017a00d403d868b0d121bb437886a50d561af40f482110af20b02208d10718b60cd40398647013e22cc6b78d2b1b52379c6a881710516030c0e0841121e202bc05881891bc6443468f85550ab2173c6f5441183820a2c039837101b2037c668803b082a347c1088411114110562ae83fb1bb5027e1c7910718b601cc1b8918714c6104c20a840f0d2205dc3a580af0e76348c68e8d1906422a3c8b786af0dbe1a5433b809f017a1ccc06d86548e7705dc8c3910718b6229c884873a914f36c44ea88a706f219cc88248a79932352c6c38261006e330a3a5d10718b6461c34886490c96055c06c80df0e96347468c8cbb0642070401d820f1143004c6e886ae8e971924325815701be05dc8c3910718b61cee39d80c306f2441412d9101024e32fc12e8cc48e77049c6644691a20e33bc67e8cf302e6030c1bc910504b609748808cf8866b01cc1b891070d1e31a46308c4f0d020a3402c8177071e34fc629833506f2440412d8da122091a06039817d225205940ac911b220e1a3c324864718c2313c3408c4718960a3402c8177006a1cec03d86890de21a4404f8451213a31e239dc68f04b6097c8808c5c8b17444402e874b1a122a8c6594335a20e1a3c6308c4f18a60de419a812718950cd63478c5d18c21924323864d0c96442406f8c47050243c412f88a7115e062445b88a10b160cd463c426f8d1e09bc112822718c91c7601283dc8cab00ec009426f8d1e09bc32a86490c9605f40ab80231b26446c1b891070c8e193462b8c7f045a44dc38e8aff213a0fec6b284010896271c7078cab1ab2381c1308657223d1c76883837102fa192432581570046364c62b89dd003a034c16682e1016a1c7439d8dcd08de338c6eb4c578462315a6c9c64b2239360e70c8a6293bb27746804c7f8d1e319262bc68f18e631742c48aff18fd09be34786550c1217d4324864b18ae3284118822d0626360c137829d04b2008c0aa8d9302d9366670f8a629b07315c1188aff071a360a6c9c5f50c0e10040898405096d360e62b823106e2441c1fd8dcd0c92191c4e384790a0235942c48dd699430104324864b194135966cc8d92938f298c659840f138e0c846b285891b051c76323871c9c3f103c68089dd138d386620789c693bb0c846b649c7938e)))) (q (q (ReplayFast.packedGroup 6 0x145c393819f0efd1c9e31490e90e851c6e393819f0e35145e31491cf21d20cb426084cf0e92145c3b54f03856608d23a4c01d002a044c05480a103760194031871301f23c347898f030aba1d242ba806300c23c4477b8f030cc63c2419085130e4d1d263cf87492457067c28b522980ca018c2db8574a44f0d841c75225881e10ca3a0c76b033e1d027dec06500c2017c7bd8e85025a3ef2863c59d040a431c18952238b3a154a910c06500c614b42b9521f851622ca33cc6791a2d48760e0921b8532345a270c0b1014e06ea1adc4e102ad0a6e0bd829b06b548661c28346a42f0eb4308521585220852909c177023948461ed804d0aa130fe61f816ca41f119c1d684248e23188451046f78dee03d407c88328def1fcc07b89708de71c4437980f90ded1c4607b80f50e21483603c8162a41718a417252098c961942903c5b7240b18b43324c5798ae101a901c4cf03a548062948540a3ff179c25651fd8a8647ee2f28636a3f306048ad51f7a3d617ac2c651f58c3a18d28f9c5eb094e15128f8c52d0a9547be2938540a3db0be40818318a3d713ac26c51e98b4a479e295858ca3cb167c0458280a3c70f141ea80288e3b005c38e51e186a20df28efc04b012947760fb831aa3b70f4420351d9a0263bb412f9020a233166c88c51d78c4e14ac2f846c58c5a1b128eac3490ccd474e17991d186ae467a8e7c62921bd473631590dea3970ed42a051c98b2a19428e3c5030cd5471607c8304a38703bc8de51c1899612da896c6210c6d28b617586df81ea0c122dac2eb060910362da86df1459102e205840d225946fe2948542a37b130c6f351bb881e16328dcc4c5234d46de2078592a36b123c26291b381f212b28d8c02d1a97113c6a551af8c3219428d6c4eb09b546ae1a5837ca353130c84251a7891e12b28d2c04b0121468e2d790f4a33f08fc19b41d583aa075c308519d80e20a2451651938a12028c2454419889e0e6c1f491930831466606b848a88a7114c1cd855f07d1465e05e80c31c49462e0c38343029d461e0c080b4a307034c832c183016900d677680351e69401683890050abe41928bdc48f09b545e62bf8546a2ef14a42a251718d5608d28b7c2b906f545ae293852b148545a675b81311d41459e12e8244a2c70134089515f8ad208728aed14700f5456e15380b4a2b3111c04885990915455e12f82c0a2a70144014514f83860984122437185120afc1b88244848f0a240e1825d048d453622b855707d145260c28daca28b061c1a182a706d5450e1a190cca27f01e421b51378b1e44ce1a4823d068d44c6045816ca25332841c9509f88da427a891c5270a8544861968314a23f0cbc851511d83ee0c4a08bc0df029d044608b80170221446e2d3865aa2330f3c2a551138c16152a886c49703a5442e197838b21be0d2430d865aa213125c25b50fb8196122a87cc0cb012143be17285ff0a99433e1758302a18f18342a850bf892e12e285ec49709790cee1a6833aa167081418c50af85c2178a856c4c30c7142761e884bea0ef07fc18d4f9189d2196270fc5a70b2138660d7838c9c1f0ba41824e0789d613726ffc61d0c7137e617083929bcf12b46f1c5e70c7137760cf85189bb714c429780289baf125c2734dd18c02139a6e6c07300e21642369c2cb0da5370e2df80b4835b06b40d380b49b6b042418c4db18572099a6d4c0fb02c136960ff83129b430f4425b4d9986920df26cac2a91b2707241294d8780e601c46b74d838c3618e26bdc19b02bd35de22f8489016935be29485929ad3119c2e44d65891e137a6afc2a7068643fa6acc05b0dae458488b91650016345a372c07308a61b926a8c0c70169353e025808e9a970e6c69ac3e91a63466c03446eb8306035466b46d580b21bac36a811c9a5700cc693c0c100d1348e01f808e9a3f0a8c2ef8d1d88c2172268cc59f0895345627090889a23029c05285ca9a1b037c0be8165029d34260a7815301da139a627c25d0386313a680c5f30ca133f6018806884f3117c2844277871237fc0b5804704f209dc3398cf98c2e194267bc2a105cd33ce1d483a70c2133be221865099c716f43324cd18bfe437a664c18106d533161c1836a998701846fc4cbf815e06ca65dc5df05cd32de29385448bc317843284cb3831e0daa657c5970ca1328e1af80b499430a840c78cda993b063c64e4673821e045c07083128317062c0308672993b0abc8564c9985da0cda648c2f306713236309865099130a2c2ac85d3217e345a643c6b10db20f9263cc023041531de07f81ed005131ce0ac810c98bb31741b54c698396082a632c06922421cea630c6190c260cc262ec2af0cc9315e22e826e98a711ac05a4c4f8512462c1234c4b8cc61422623c663055e0dca073c02301ce0c541054aff879e166c867854a9553032c22280909547011c046c0cb01191956038825d03861952547d17b00d11ade1d183a10c2109ee13d86508d4b079c35286b694d702f401b8263138d27ae35690b502391056023841493bb084c4ead15d07d1039602d80e48cab0a2432a49c780de453a4e2c06f198522ce02d8d1e914f01cc8b148a1851645da3a5c28b21791bc62608a6a8cf3017433c46ef851a34c2376c07322d11bae22891568dd3184c85746e780ca3442322c6130c8901a602b806880ff01bc03f424780e2) (ReplayFast.packedGroup 6 0x462c93e8c8d0dea204e30a86508deb499c850823d0812253437a895324ee49ec93c881292a749d411e840912a649ec40980fb033632e24a9c1d504b214dc055861101d600a24a6c4c512a6253293ec66b0cd218b433c527b9206298293cc0fb03363c3a93bc3f90ae1255e92282d312ad49d600c801704b202bc0a75245814a028c12c8023029d327e3148668991f037c08a49c583362c32409c81310211bd62618903150d1bce0be81b880ab10f420e841f0c92096c0a68343049a19442f9866900aa49c401480d703f20a1202ac613085a005408a84390e264914032806300be015437a86f319c2333c6698cc119aa31240bd8039052e115405c89c48deb018c0308c9f1902321464780fb06421bd2922c7750ef249146ff5273933635bc4cf52718496052c05a526f94f249b64818a7f1c3e29ea8c5c2a72316061c00e80b494f3240c53c526b92e235bc4ba493d927a26f4705892a902b12b42f783049027240c4098e1f102920464818810a4d337fc43752678552172a4abd267071d254e4a9833d8b2617b4294833d1271254e49e833b137924c68428930929b25544a689570afe254a4abc95523ea255a933c17d0369491e0cd851898ef07f463b40e781ba039a4e3c0bd138d48e62bd9246a327117c8c946d582f21b523a5c0c10e9501fe01b807ea3ef016c91c51978b4e47da8afc1790239456606591588ddf030c37746ed889e1bb2283c1890a0d448e0609196a12315e48915077855a457a623c18f188d345619490768f7319243258155004a054c058842b030e02023d8c2f5068d0d6e0c4835a8f5b062468a4761854a42423adc427084a125c3acc39f09791d5e2f584de8e8f006c39fc45b08491ce603889028e6b11b415480b48e2b14ac2c947078c060d1a133c2670e291c061da843484cf1c041334705a1be0b942b7856d07ea08842a7470180e601bc219426780e601bc03887050b3a16542cd87590eb61c042c88e1f23d2164c2d187610f0a17b4316866704ce0d2415c873f233e1cd2382c70700de01c43ab859f0b2e1c143d887ad04ce0ae43a3807300e2164470f91e90b26168c3dc87850bda18b4333833d06c21ce2383d2690e0e167c933526980e201bc6c3c1e104d11c1e6c38706a4cf361c3ac47358e6a0d843b052658c5643a2931c4cf096e1804172526186c2199a92fc60d0ae549760608002a4b70e5c1f252598196024a92bc25d07e119e623382a90b91000e0018678a42b071490a52558afe15f460f5253876a45da928c3b5227d493e5cb83b516a10d6e076835a9a470314691524d8fb21f7c1da87da91ef23dc1da88cea497062408b52498a6a00a2865c1cf2195141e23284e30a0d171e0e3821c8b8b171405985c6a48f187c31b52458ec6130c3bf524385d617c290dc55f243546760b3808e8d73123c25546a98d52345a122c2450d724672920c4a10c2148fe1908724a47b1a1c03e523b85720e0291cc071038a19c291bc601097148d688984bc8f3f3e1c3cf523381520074878407f84c601fa918c59523e148be11f9078a45b16b4914c35121e9487e0e288b2a2e70a448b9507d8f960ae43a650698b321942833c01d002a186430b8112a08317a418245758a5a15320d0c1a1116515c62ba85ff0ae140d67bc812d1f75402600683e89ffb178411c4fcf8c3a19627d6c1c1243d3e1e31692289a6b02b401085970849000e00880031a693d9617591d69e9f16542a54f11877a1a8c33f4f0d85b60e4a71cc06100be38e2784c59d21713a762ce86509d3303e42584e9380ca017c74e855f1d25393683e82c08a2f393472f851705c939be031806100be39b47b1812d1f55397e05680a91e11393628b8f0d00be1dfc7378f111d3239343a180a90142017c0cf81bb1cbd3936030805f1c9a1c940978f87070a397a788cf0d065e3c42790c5cb0ae93c463bf87431e2202a40508061033e06ec7a74f118a2e1d0c3bf80a9014206ec0cf81311f9d39be030806300be400c73781311ec93c3628b8f0d00ca018c81a8ff30c8618ac3c1855d20813c3605680a90c863c2631485089e0f3a1c0978e449c7327ac71c8e3300c2017c77fc1271c8938e603089eb00be395a4f5c9eb025a04cc77d49eb9e0e04a47a3471b93d6085228bc517015a02a405084cf0a123c2438d8f0d065e06ea38dc0a9015a142400e80151c72044c195871a9c73018402f8eff1c9a049c71c4eff80c23c440998efe8e3702a405685091e4202ac030801d002a0dcc38d8f871e2204cc7d68efe9f0f018402f8e4d06423a32786c06100be397c7888f4e9e133c3426780a90a2e02b42848f2100ca018c02f91cd0f063c242ef82389e1b02a428b80ad0a123c347c391cd0f053e1e28b80a9015a1424786805f0d4e184c050806500c23ff47268f8f07fe122c7c38033065e06ec7a780bf1a963e5c803c43b0ca13ff628b80a9015a1424267805f003a00547888ffd0656044c71c876301f21c4a7fec0a9015a1424050805f003a00540dd8e5f024e3eb471c4f118152028400e8015025204b419781bb1e223eb619681129e4302a4050806300c2017c00e80151cde3d94094812d1fe63c847d68113065606ea786c0ad0156019403185550b9a3c248038ffd0aae4022784cf0920ce15648344f098aba157c839474986a2436a393c015003e166c2cf820a8a2f)) (q (ReplayFast.packedGroup 6 0x1f6435287de8e031f5c3dd84090e021fda461c60321d11c063f587f3095f0ed46b7843504c2494a14ac7bb00aa0a5425780fb0812239446180790e022f0a461c8c3168922fe1d59216895f10243dd8962852b1eec14a8055095e22fc07d8b4900f236a25a4c4091696453c59c8b43969249ec5a148bf81f6102445f86a51212241c8a7927b120122fe95d8409117e23244639115229e168c460918b075a1cfa257c4af08122a8447bc48311ed2d2e5a58b3983c20c2247bc0fb0f860c240f08b38917b2254352888a895f120c25787c3117912be07d87c3060a23dc2574295852a1eee3dd873ea29f14ac2d7858c8d4b0ed4218407780ee35ba14ac05508124b6c19992d9257201de1da9115052a10d4929807900ee070c352914ea5734b6420492bb12d24ae488a85a30ae2178c22d80d70296463296cc40925b14b6e6b792d992be2204550c0790865230e46189fd03c22a8296bc46701691bce3798252935301e41344963910a26a44b192d5876a4b4e03c8434a5a3012404752cf8566178a962c2b304fd4a5694a8de68b2316d451e405580aa051c2c892c4a59b076c2a952cb85ae4ac2964c0fb258f0c14257c5ef095d4b1616b827f050207e4961c0cb011d4b0631c85e70c3a18ec84084ab0a7e218a95cc95f12c24ade2d79114a4f71ad426088148b2301542c8824d08b61094010802523c6152c2a983ad040e00a2934c1db0605491611d87159a460a1220ec64b06c210722c8c23d028e10242c89245240e49a438a8d6f24f64ace5ce9239172549ee6b7927b250b21b437d8a54a4f7481c95b8d6f1bce48e493d4715a40e49a45e192850e2a2e22942c71510b61bec5205269a56649a46b79239136149a64d48715134d164611e84090b224ae45b145918c9632342c8823d00aa051c20492851ade49a45ea92b789064ada934cd6f24d203ec6f38b57256b0ed42585269a4d221b2942c591028e10242418bc3047a4a1495b8bc6a50b08f494280fb1bce4ad2942d285109d4afe07d8de68b23102402a823d257648242f985f7130a35bc2c889af0b4616bc2b689a6a57b130c6ff52bb874a118c21252b99ade2d9a95bc4c3177235bc5da52b597aa35bc5e352b3935a35bc4dd52b183f609fa383c7070cd14abe2d1911480ab015421e82d705014ab60378da8a55710e422d84b70932125c21552a9820200a2951c61724114a6e8428a38a52f066428c527d8332206a856c0b106e52ffe00d839f17e312f45f7c0df02190cf6686852280ab015419e881302ae264e011802504b202cc2154813815e02c494b433d80aa0cf43258813132608f4204927d25162fba550c2eb060d264e32592a513262a844098b8a95432e6c2bf86370c42283a4c9c64b1026264c9528aa117e12fee263863a97e742145294bf1a54a2fb45fd927d09ca2ffa19ec055047a1024946929b067a2fc45f990ad16c608f46b750ad88122ab46b7847f17692a8607c8aa097e710246b78bc897e34a3411e840917e22fcc8568d6f16e142b630e847f047a10246b790ad17bd2fce2048d6f17e52fc63258c8d081235bc5f8433d80aa4a6c20492a3067a2e7c703847f17014a9e0778304867b11fc20492a5067a2ab45dc52a58c9632345ea52a3a536192c6468b7517fe2ff430e90ad08fe2f8a950c5ef06054a7e16b8284a53b18941a8865aa4fb0d0c93e529b8c960d0c20e5299804a006c08949938c96204c4c9526b88b6152c1d6842a932708f4204926b081208f46b289931ade263a5f7cd6f17de387c5f9528b8eae164a3ddc3ad25151bce14e86f283af075c3dd529784b2009c215529589862ee2949c35114a94a461e791f0a51f17bc256528d8c96204a945c39f0a954a261b0927ca50f119c2e552859ade164c43085e521594a0e2bf863aa503410431b527f879e254a93dc0fb10c949d6296918aa4e7066c0b152718a4e15e42a0480f85a6203a936c48f248549163099208a31718ac2b64ce990d603ec5cd4ce189d62d7a647c5a70b5e26ca556c48f23d51f263148ce2883b3404334405580aa051c20e841f028a050404587c9050a2ab416a9190955b007c05582588f9307240fc87c894f302bc0dd494d869a2a12408c2d305091f2612c80ab00511f0e07d91bc8f7707242a6476f8c92194237dc0fb0b6915de07d84ac867b305c8d48a5680ab015419e857724ea323c3248409047a107423f9245231649cc93386fb0ca11bf643880fb17411bee30a86fb1ade1bf43dd876f01f649b23ddc903153d1bee40886fb0ede03ec53c476f99c2333c32b8ce88df7240c55645778686192432885f30cd20cf420e823d081212049388015191e11fc93386150ede018c2fb85f300ca15dc30a894d0df61f0c3e487bb01f616b467452798b5a43d2939c47f24f924f60be80b4867b102411e86490ca210749399245231617cc3348615067a24f2939c41d0e2612049384a9383b60c22272c57f06dd0156272864900aa204c549526f81f60c12549c409047a49cc9378903152549be6b789031521255e07d830892a707ec2a9494d9ade1edc70f87ae901f07ec14246fd9206203a37dc6fb1ade1bf23b7c7711ade1dba37ac19b02b9139602a84e5083a49148c5847b24fa08f4204926f12d5139602a9275191e1392379c2a90bc5139620e92452316139420f864908f6255c3798d01248a) (q (ReplayFast.packedGroup 6 0x49aa972c4eb0cb94b7e95c8a38a5b710c459552958b32482259dc39f0e7d248659d8853124223ea02ac05525b52ffe2758ba880ab01540a3849717fe4a5439f4bf187ae154c4698bf0a5b74a5403b52d983c2245a96aca3115ce0d4460252cd89d61d22960d2b914794ade29a8610a56713ac5de52af8b2e482294ac05524f7165c95150e18c3e2f42820c4c10c713d9625b84bd09822d2e07789bc922f0c1c48b8544969303bc2da4b4380f235ea4fcc53103de15324ded0410c71258e29881f30a99248603c843502c2245e1d880ef097924264af8079110123de0778e0e91a7125c02888bd809a12f2431c86311a921e65c5886383c2433c507485d86e60d1a41ec61f179520d62478bb09067165c646482f94063d945a948298a52490c44947e3937a245c62087e3182d205e1da84aa8ffb187c31c47ed8b5e188c32c47eba3e617c23f1c4c303c242023f0c0f91bcd1f7e22d847f084d1f6e12983468f9307848df47518be617dc2b6405580aa11ec03b47018c0618342b6407788b6109a02ac40900aa193c2cc85950b2e01dc38092070ea2051c3ed87c9106620d43ff87e310751f6e9598b8a8f93481c3e487db117a2e3a3edd2070fd62d2446987e311191f264b8897312421f8c4bc470180ee01542cb8599028e1c043e48b1d106e235403c8e1d02c11f263808055028e01dc3e48595106616643ed81e125811f26380807700aa165c2ca87c908122d223e4c5991a6a16542cb87c92576102446d9115255e168c87047c988122d24468470180aa16642cb814700ee21e44ac87ed00f2165c431895880ef01542cb85950b32193c2048077240e1d440a38701130a1f2442e886d247221923e4d29516ae30a496a89148e0301542cb8077028e193c3a887010f921f7c2cb859508121f8443084af10591f86903859708121f8425788290fc61ff23f0d2070b2a051c97247df8b321f7c0a387e68fbf1f7c90385992472051c3f047df8b2a16640a387de8f93193c2cb8751240e16542cc8409259a1f244b384af13591f263e484af102d1f260a387f28ea3192c3148c9f0f921994212920f07560d04308470180aa01dc2cb85950b32102438080fb0ea2485c59c89f88ea303ec96f8d6f047a1c1c1b0815d032e22b2380d2070b2e16542cc87010ea212bc40b883c8faf0d843834751905e4b6a380d2070b2a166438092d911111c062cc8595240e1c0203bc0550812051c03b88470b2e16542cc8bc325ce258a03bc4090ea21f5c25780550b2a051c47b8077100a0bac37b830491ef1f5c90b8750904f1b2c36b47d78ea201dc02a81470fae16542cb88271193078407c83088faf01dc3a880550b2e16543eb88ab01f610248a788f716851f5e2cb85950fad1f662f783068faf03ec5a547518ea2242402a85990b2e051c03b87d901f616d4445475180aa16640a380770fae16543ef80fb0ea249ec483475189061d423ebc4090fae2324484c3b5081210c2464c5970b32230495b88c88faf16542cc8909229e240203bc0550b2e051c2ca840900ee1f5c25792eaa1c315c40a5821b08b64382975c59712b51f5e4af87f300f210cc4af4077828e01542cc8409066616542cb87d7110201dc43b52e98c0219a2973c0fb167203ec2da8898a5b318a433285a3222a4b6a967c4c313394b363808888a583433c3ff52af91a24adc469528f85c20e2a893c6e322c932de25684b10bde0ec49668306963301d413548ab83c2255a415d28f060d015623d80548ea31f0c5da46a585520d1a14ac2e30ea1015602a81470f761a9414a87db0ffe20cc95c87ec883b18a4332429580aa0a543dd86a50812107446a8aa11639107620e8409105622ac5508ab29057102441548bda22a168c332862914264ae446c482b8fd644542d1866b06924b3c1bd47eb96322a8446847e38c4e449a352c055052a051c90388bd0fd61a9441587e310ca21741da81e1196d1a962048147240e4b6490392af0d4a4b043ec52af90b64abc43052d9a5ca1a9496c87d8a5cb216c402852b0c4e0bac921863925bb129418247eb828e10243f586a50fe54a5607d8483252922f602a829525ba102445e52e38c524b8626882e4a5bf16d444a49f98b6a27e245ec0fb0b6a22f459c8a1aa5bb26149038409105e481c41e86a525b7269c4d692af8a56493631486650b46163241ec96712be18a49578664905f1c04550881792c248e44af4701910248e44414295828e0a54380883d0fda205c3dd8832902f102441b914f106a4aec88a85a30ae208348578817105e1ffa380c055052a1c0446a8b1d242f01e4431c40908651c063dd829500aa1c023fbc04901291c0620492bb0e021fdc4318b4995422c640f0830305d627c2431d14f11a2234c88a85a30ae2218c85788aa90c70834446882f85d643223fbcb231542236a380c8791542256214ac147052a211c3dd8055028e0a5438084090fee1c042049217249a20bc257886310c2453c932885a905f209c4178b490ffa14a40f091f31b1b0bac6c6524da576102492684af10c6206c430914f08b6216c212862b075a15b440285a32539493695d8409105a209c417845b222a453c21285a310520eb48c5521788121f6492684308fef051c90b87f6a5b3209c960c7fd257307848675217a42e12bc4215217904e078459c92c1168b12a48bb47f7828e) (ReplayFast.packedGroup 6 0x4ba64c584eb12f94b9e1f68077075d4aa605080ad09154a966c18610a5370fb42b852918156094a944c4c912fd48d61c6822b071d3d964c6895d211a267a707c09102d90eae1e883aa94730c141758a2290df050c01444df85f60bf401443ab828e137c2748a392162145c1d5875724ea12f4083810108ca11a40e6886f075d0eae41b83ab1472137c3059235031e0d84281920b014e12cc0dd816d012201242a74a399eca20dc26f84e9075628e4246923506920d8486c929b16122b9c84a8abc89bf0eac3258d690c2a137c25e80ef0202041c9448629193e10743ab83672522383c308528989be3d9625e80ef1eca0c1283ec36107193d961758f6514451c2e83e870a89bf0eac51c848d0c02387494492e90692436456684df156a103c56a529b899242144f0517da2fa112a51cc147147212f40779284a51b0a7412952858b6a286293ac1890a0528e651c83ab246a0d849424a3994720eac94684bd01de192c6b49275193e164293ac34906c216d493a52918a5e14b40e685c8a51b0eac97483ab0c023874942c60b0692192c6b492a524eb28ec449916f13c928e60a38a38a4d70aa433352698c42286291ac60103124726281910b88da199a6f3c0b30a0528e66f3910b097e03bc5dc85b51471442e6f384c12536421451c4e1d86c219a24fbca27211a27da51cca27147227da6f3c59b251212f49358169089535a630a91c88757051c1d54ce98b4e189432c4cb7873e10925f6c5a71f9d2d2e2078e068eaf185432582fb0a621842283c40f232d0eae283875707562ecc1d88bd710d60f5c59743ab87562d2c5d98bed17ae130425b848d211a2cba5f6cbed17ae2484597840f17ba2f6c8f4926517a1306e11090de9243248428c4bed8c962a4c5ee4b4b8756166c3258c8d17b924860cf8ada87570f445eb83ab17661324597840f0a3210cc0c88075169605b21d5c59b0756112c3c880870b362482283c3d10a0d2c1e29585af226e43d2283cb0717da141c5d78bad0b4e2ec446e85d905660ae48858acc960f2c1c3ab4bf58bce136a5f6c75716ab13246ff4b3d83560e3a583c4eb11de136a578c4c1097d23be24685ef11dd1d5e3ab8bbe952716546464a399eca123484647578eae2e9a490c54b10df182c298852f255212f23abc92107ae2ee43ab850714720f5c59e886f1832103c8a79265181d24865dc8507075624845dd8a39964e169c207858d0bd642324fed2690a9d24862cd844b02d2166c91a475787a21d5a435c40f08611d662078e1f047a0d1c1a488088eaf37fc7b284c10c1612fc2a7855181de2a4a283c595251910fe94e8a268757141c18083aa8853166c94843ab80aa10fc2a881470eae051c973842907560e7c25e80ef0b6a28923abc409229e381c3ab85a725ce163421485250bda0eac1cf84bd01de47d41834757945e2fd417592e70a5a0c0c21481db073e153a2a8c055028e10fc43584090aa249943ab8c1b23d2304a3abd14f176d15462a88c1d147e18841758639060a1304077909c8aa310243ab82eb0aa21d62477d2a709791546175859b07ae4bbc93485508eaf28ec3ab8a2690d7051c204886f10d62b7457a87578b4e1d5c2c6486b8812051c43791e9218a23bc4358c130a5a18ac93a857308ce0ab42e5486b90d62022477c6150c9623bc32882eb0b361d66182842901de0eac3ac48ef8c2a192c328859b08520eac1cf8f65147921be60d8af114760c96175862506a20c94359837c90d70d4450c48098b4e16342f2865a887f239421f880910de21ac5e181e1124203ec18382eb143d21be404843f10d6051c204886f1aca23ba437c879081221ba43cc1e1219e287a437cd6517d921ae43c88d490cb182c2b74809a5e210fc20489fd079e202241bc6150b364822404c43f00aa1024978886f0fae2ee441b8a3910ca20243e18ad5081223940cd82b9196e327c1a4837e90132ee441b8409147221ac436841d241e4a94404486b898638746f34865922633a44358b55160e01e493948378fae166c6b48837250a130c95f859b0c72187c43248379736235441b8ac725ef0ae496d52a5a19e47d60ed854e90df4bc421f840910de27f651c8409108e03ec4fe8aa111c927f62da89fc996f24545508b569473235458e8aa1106d21be02a843f25e228e42cd886f25492e4e15c85d890df166c5c984c325ee32dc95f886e996f166c8fa8cb70afa03ec432d29110c94bde6748cb697272e6c97b8b9e94734bc421f8b8110a603ec2da8a3891ef235456388f717254bee0ed92f98a5a153a978c14725e14bde2cd836f1bfe15f4261929117254bc630a864b0ca2166c03b52db83360e02490d0cf101123de15c857d0bb510fe30b8055124223dc21f85a1241110fe30b843f241123de47b8497097a03bc5dc91eb11ee051c4234921881224841d883d725b5248647b8147092e248425e80ef108e47ae0cc815c97e3098c1844921892e1024490859b17e123de03b83cd25e2185c32591eb17aa18a420e846708560eac1d684bd11ee18428f5cbb923d612dc5d684c10a2213ac5eb51eb88122eb424691eaa5eb0e7c2144d69a3e235a2944c59b222535a63148c9f0cca0d9c6b447d7a5121f5a979c61d17ad47ae8f58bd6a5e34bc41cf83cd08514bc67b2849922f94bbe1d6917ca5db0f5c975c59b0a954b9e1eb926b8b36))))) (q (q (q (ReplayFast.packedGroup 6 0xae421a443f85ea07fc18c81df81de46e20d0c2f5075606845728ba083430bd42f58b150f964c4426288c30d7103ce41b81a103be18c407983ab087e2a4c3b587530f264c543d0443f8342077c31880f305ea1d645f18be917ca10fc8798adc887f169c21f4759875606843ac8b871682305a3acc1a1177206840ef863101e60bd41d5875f162e1d645c1475f83be1874390c4c70c71068641b81df0c6203cc1d581a105ea1d7c3908b75098637748798ae28ebf2e7c2618ddd21e62c2a390c2f509d64af48798ac7033e14520d0c3ab03be18c407982f50bd60684549801f00424a443d883490e421d9c2618dff0f391c86390875f262a1de2390c4eb21c506861d581df0c6203cc17a81a10e421e6c5bd84c31bba43cc574479b85ea169c95e88cd172643cc560472196ee4af460141a18756077c31880f305ea17ac0d0872116461de42079311118610c2390c2f521e6130c49041a1a57a13ac5f681a1163d077e0ef8bd5010e2c544c241df83be1c8407988f3180a1e6c58d8a9318012c6e17a85a7172643cc5734721810e2c544be41df906e077c39080f3167e1e9454982f5183a1d6460c47218756021c58a896f091e3d920efc8370756077c390931717491c8604383ab0e422c544bd4721810e123c58a896925d242520efc3ab03be03cc3908b210eea103c8cb8a9317411c8639081df810e0eac58a81df091e13ac84a895a962b0bd45724a9385ea17ac98885951e9e2a4c2a64ae5865a3692549c14322a1230e1d8889183fe153a417c029252202ac1b987b08bd704141048318810f051c04341d78032008c089408786022cc404390eb07560c045a881d716ce2eb48d68bd683af075c1d583011662021c5a888370bd62d7c2078e0726591b261978df88bd74c545d990e90c0618ac5838baa83af0eac1808b31010e2d44875883703ae2d6458e91ad1665075e41b92650bd6075c59b88c30d91075e24781d7105d17ae59181d7162906865d18b4b16ed021e0a38b31010e2d441d5920b098206842f58acd1122283e07c8814912310d45bb82b9119917ae44885ea93eb27844f1c2eb060a03e455f4891906e482c26083bd23662c4a2f5d20b098246cc5b341a183422cc404383ab16a204fc2f584750a06327c1a490d915991e5e58a874513e917ae41b83bd236a2c4a1dec40f211a13742f584e9249906865d683ab16a246d45b34087828e2d4459883ab141e2a4c0438555085206841de8a3316f61d1617591c4877b15540d0932c8577433c51241a18c6214e499381a10b4e37343cb88af13c61d143128ce90cb613c427785d50bb20d6415d83bc8f2f4a745c98890834328bc478879715ca0bac0d090ce810f2a4c5078b510756021c93193251636123c995931516a54cae99982eb26554cce8eb932b94b64c8c501526387564caa5fcc5a725392c6e6018bf911ea2ba42d28b9283af381c27591ad081e1fb458d40878b36021c09f83cf24c6152c0eb860d26220d1c0558372a663076c8674a939662192c549532f844215ca996cb2f262a2db2995d327142e2b3494e85af1755068694e8749219247840ee85b30b6213c40d053298c06437a993ce07235a13ac2078ab30e9227c2507cb5107562f5c50791ad1759283e5ba8ac7259a283a992cb2316f62e645d19323881e47a2990c5a5263f0ae42eb531d87aa153a98dc4e909b94bee207914e96a3051c1d58b5117724b765b0931b174d2d065a0931517d146ce24791b2a24f0a741a34b519662192c2cd8c8c9663051c0794aad8b4e196251cc465084903ce079898901e625fc1d5896b13fb130c9824959a10a24b2445c4e90a21077e4ac8b4b12f503ce41b80f303bd20f696e91d683bf077c5d843bda24e160a0efc1df077a2f54596840f086212a451c47218e422cb21dec1df0d7220f424783b11116288c8eb908d077a2d42445c2eb211a280241ec1df091e1ae41d88a5505d6433c8fa85250a5a17c43138c348e43103c5568bdc83bf0eac5b540f381e62e9c0ef84c3210a285a38fc5730446101a364cb0716610ef629689fc83bf0eac5d39099140d03f626387e081e720dc0ef931d0986123c84286b9076212b407980fd077a130c247908d0c72420497d883c877b14e4445871f0e42130c6b28399077a1b2433681dd21014c765dc931ba62a2c9a98cc4e90cd14c368428dff147d1da62ca857483bf0eac3b481df16ce103c50282eb0606076c43583b10a9e14942ff858d0b4613742748664970316542a941df8ed2077c1d58b67081e381c3b6d09914291da61d58b12886b067c1c041df875614e43b68769119e2e0458b840f14120bac18181df03ba42342f58493092a164c33682610d920efc21a4de39bc612aa5f3cb3f261a2f9c8468c14a62f46b46b28b5d081e310298ac48f211946b624791aca62708042a953118a6214bc43743d98c42187c50640878b36006c04383d922f94c3e2648b86a61b2f9c2478b848eaf008c2508756a617137c1a35309803e076412780b483af075c948d29110dd438630e90e0a4c714bc2a543ab87a20eaa38bc71710dd0eae93183aaa4eb18a41b08e1d21aa11b493a5307820212f21d5c3ab05ea0424981c1ff06310eae1d5930313120eac982d2f10c714c0e9448988a60314ac2d2858ea5ff268c97ed2690c714bc63108922a5df15cc2b6821b0b95) (ReplayFast.packedGroup 6 0x12bc2d5c13b1779135e5b084af828e186409d84d7255e16ac25746e597fa494c59a45ab8b5646a450b892113e516ae5d889211659135e257813b09ae46a426192831441135e56c819f17b248ec47444af8276281484c8b6a886b168432841e3967a02d209dc1e302760ef60438bb483c7078c09d8bb883c7051c294813b03c649d41de8435177e2e9c46f8a1912fe2c9c0f0862505d6103c2f884af091a245c5b04435877a078c309808705ea0cac18a816524120e4c17085a0877b04ec0a381e324ea0ef45df864b10662e9c2948a1912fe2eec31282eb0b4e33a42f884d722290ef63258833028e078c93a813b05ea0cac18a8165071a0d245df8a191776189488d41e38276237c09d81e312fe0aee0f090cf1431078e17a87050276051c96e813b11be04ec15d864b10662b3c1de87b1047a10b429481590eb2164c18e8bbb2476169c2d590751b6205cc3d381e301761b9491e43bd8c9620cc1a487588577051c09f8435069204ec15d88df0f360ef40f090cf060617bc4fb43bd931a0ef44ae479b8c9620cc5678759a2de2eea393c4cf24150aee0a3813f086a0d0438282ba886b327c41b8502857704ec21f8b61086a04ec0a38629010e0aec3ac848f23663d9221ac613087e192c3288147027e1e6c393879c85771304172413b810e0aec5e180870576051c09d8bc9110a2ffc5d4864b169619642d38b2910662f1215dc4350576051c475887911c923ae32588eb11ee2d2c4b68833117628ce95c89f292db239c95c8a2091d7237495c8a16857710d409d82bb11d51b260f09090886b10d409d864b12da1b240a392e9146620cc4c28a990fda49944c84a999696256a519c8770cb225264c285a7130d1b2621a8613010e0bd41958315028e05941c9920905661b244a48bac92db04ec4c5813b028e1b245d9495189d219724a5c40f1add22be0268c788d9304ec21a8613010e0bd4195831501de04240b29209071a0d244a588af0d91252e5eb84eb21b6287a457c64b10660e4c159838d0692252c27588af21b628824a5d1b916d925264a486c98d9216824a4c64b10662ebc457c5a70bb110d6043813b028e10d4457894917522f245598b2892932bdc57e8abb16962b7a457c4350276252c457894912a22acc475898b0577078415d495192922ab4597494995b62ad45a58ad4915f252c21a813b028e22bc4a888f5133207848678a32915f25245748ab715c622bc0f0875f0fda494c57087331581252e21a813b12962a644b64add881e12ba54cc2f515322ab4559c4eb0e922d2c50f4aad89d61d244f94a99965e2f5c475840f095e1c145b64a9381de076c18c49b9833e47824b6c94b0276051c5d98951833e478450b494b95aa252c09d843515b62d2c55a494b828e2b324a1c4eb068e0d245fa865c924313143a048f789d6169c5fa8658919b131450748c3865a190a43ec3b10a8910d60a388c3086a22b443e8749111d10d646181470c9620cc466843511aa1d2451048d589d62eba466c64b10662b5c3af8acd09b62b542f38aac9187192c419813b11d62b6c21a8bda91730d4452148858c4a286a43fc5a7063921f627588dc90ef1894491475f89d62b3209dc75f02751c160849120863b14a42c7413b90ee1c1430992092416133c2608597028e21f443f91b301f2067c86c813b060a0c7450b487fa3662b3243ecabf16d2067c1c082b9119521de09f814710ee1e6e059879a90ef10fc389879d0e0920de86a846d193d1c9e2cb805f00c6028439382e704691e7609f87928f370d9c2818c9e8f2f1194281479388de46023bcc06518a51dc601384a08ed7078418147678a2613a46cc8c9e8ebf051c93a47058ebe1c1421f80872416133c0a3896d119a2dc495c8a068ebf1c1421f8087241613040a38759894625f43cb8ba9076a3a623abc1e124a51c1621f80870e0a482c267896b11962d8c95c8a048e0b482c38284c1236a1ae41da89808e830ed435c47058982123c25680f912b510fe19691ce87570ffc7a74087828e021a0d0c37b05722f62043c8370c9635a404340f386c21ec43a08252810f0eac079808703422cc4382899f131a25744b789a1091e49d443f843f12951c1693a8705110a26e44a88b930b46482c20e84c111151c164b586290eae21f44ca89491726168c2d289910a5a1c123abc9870eae250c21a88768eaf123c4a3887b087f2e4c84a85a309d210720d0c43f177210fc17a85eb075603cc0d0876b16de2c5c5c19311081e07fc8f4831916fe03fc2a7862d23c60f143ab41a1887e2e9c0d082f5091e07fc18c80ef153110fe17a90f3087d1d0605982a9238d10fe0d082f50bd60eac07986150c961d043af843f11aa1dc45639311172623dc2d1862d0ade15b430882190eb11d7e1d58b9b09862fca3a0c1a105ea17ac1d580f30ef21d0421f8767119a2b049888b930b4616945b9862d03fe15bc18c854f043203fc8f147418ef206841d5875f0e8222e421a8ab28e830bd42f583ab081e07fc3c98741213222323c9d09913bd1d061d582b908620ec41c0854f0e824c423bcc3ab16d21d7e0d0843f85ea07fc8e183188343068417a83ab15ca2f9a0d0c2f521e606841d58b1516f210fc5734759874e21ba21fc4c51bb9068617a90f305ea0eac21f81a115ca23623a9c0b10915068621f81a105ea0eac5728ac9086b)) (q (ReplayFast.packedGroup 6 0x18745ed47598e2218e23abc48f15991d3648c81e1137d1d061d9874d16d6051c5d8874116591d360a3874d175a2d9c3a08b2a8e9b051c3a687570eb21d0445d8a3312b51d6658988cb12d60784950908c8eaf2d7c46e8b250eae25f23a6c087065a191238bc62514451c16195838c8e0718ac97046db865e191235cc35122dd1a1e1b385bf0ccd16ae241808689af0ef48468b20895f14a492143bd891e2daa1d9c479010d0dfe2bc85a509ad0bf61b3926b068d03ce24084710169021e079808707790aee6ff8bc882770bac1bf9084810f04ec04380f303bf13244fb413b810e245c079c13b01e60bd40ef899f25be23ea0efc13b01e60bf417d860f03be0aec26084b9096e041c1d884af07661c0c36d44af83be03cc30782bb098212e408384b702760bd417d83c30e2d0d3e2bf8a3a85770aec0ef8529027603cc174860f25b2237a15dc0f305ea04ec3ce82ba83bf1a1c1a781df0276051c25788cf112623b4310848f105112be2d584ae8d0f077c294813b01e60bd4174892512de18840a38ded13190d3e0ef896d261a04ee07982fd05f6183c09d834f0d721a1c26084b9096e041c26487c50db70f0c014468781e60d3c343870505d20c0c0f086da8e0b1a1c1a7813b122a1ae4079860f0bad1a1e1a780f305ea04ec34389ba8d730d3c07982f503be1ae4261886312e91ae60ef834f12da42146ff8a568d0f421449543b383c245da1bfc4c1254e12e21a7c37f069e0aec29480f305d2183c96c84c911090dfe15d80f305ea1324982434f869e0aec07982e90ed61a1c442434f92da0aec07982f50d7225ac6ff83b2857704ec47482bb03be14a407982e90c1e4b6215dc0f305ea0dfa079c34f11be03cc1a782ba8b6314cc92445ab83c220da257d2b9141103ce07985b1251212ba079c70502120c5419485b101e61c14084861d063204fc32981430c72130425c84990b551c162d8834f095e131c5b044af81e637fc2d840f381e616c4382928909820d3c08484bf07622efc91c81090632076c1a78143095e45e43ac40f3869e050c3b6899f0f42305c3a680f28edb1c142d8834f0eda04ec97f476d8a520d3c084831903b6150c2bd857f0eda2efa3ccc3c709791db60848319028612bc3acc79f0f451d3608484af06311c161a7896d177d16c61a7813b13460d3c09d81df02120c643d28143095d0d3e2d884c9069d16ce07785b28db7421444c434f869e23942d8434f8b6213242d8834f26091ae6262896a8d0f130c46545d783c20c2418180ef0bda21f425e45b3876212fa2d8c13b069e1d641bf44eda19e288a1a7c4ed069d16ae0f681fd105d13b6084831909da050c26490850e4a12ba278c621142d13b608483150652042418c81fd03da04ec0a184af00421d34948819f1b320d1a257c1fd03da105c84183c30979105e0f681fd0051104e0b28314869f077c5aa834e87730fbc2b9434f83be25b409d81470eda130c1a787e307721ae43a0896908f64a0c4e043b991ea23ac4cc43b392624214475889e869f1db45eb84c30c7615fc2eb9085140611ec52d426986e6099615782ab0ae1077e4ae813b04ca23f40ef92c113450996132813b11d1099638281df12da0994174813b04d21dac09d89bb125e14a431281471bda265a134c2e90ed6270a132c70503be04ec4b6814704d209948d68bfc84cb14a409d826902b20dfc0f0834f04ca08f44a18a3105d618943f5830684cb07848bb83b9076614a46b7858f1b0e09942d880bd00fa1a1c36d91ad082d0dfe09d8988869f2d2c92981e1132d09a64e191b51809077e2d5813b12da1c140ef814704d246b409d8147176109a617a8c0521860d3c3d881c904a60a74134831102ca0e421a7c13f12422d743e9835d0f2509a6194831483bf25b409d814703be247447988b5259a22720efc13b12da1c1451181df18822c241a884ae83bf051c0ac8aad0f6208f40ef8625069e0d446b7865d153246b403984f109de076c3cc929d04d209948bb92530b662aca1a7d1ad15cd077e17a81590fa21f545888c0515ba4a2c209917b09da0dfc1a781df0632076c134826522ee2ace05e803922d92ab60a3834906fe46b45d8437f9622301456e8b5d06fe11ec6214a9985ea0c6407790d923722b9a549d0cf142525b6079808712da2ed24fec621143525b64b6808701e62d8c261808713ef421450d420d86460dec1068f0292db03cc4aec087122f04ec5e348eb83c22ce45a2908090f315fc83d46b98986420435c853f0c750dfe15c837f0572123c0c888eb10f241ea47bc5b7240e32842f148eb8a1e45ea43cc4ad095603bc29f8b1902d91e6e2f285428baf0ed49298a930961135e8df85d704ba0c72257d0d916110916144824481e7135c0a380f310f216ac9348bb912fe28645d3852924d903ce257813f028e0d8426b879b098603cc4fe88eb210a287a475d085111e1f242bd857f143a1b14510479b827621e43cd44d789ae21e6257813f028e03ce1b082f50f6203cc0e490c28e0b04ec5b544af8e0a12bc15d88de895f12bc382897e8f3b421449247058e0a1e74261887911cb42040f08885a10a223a43cc4af0e0a27f43ce4837a2ee20ce25483088f4f0784474479d827612bc3cdc9890eb3288c95c88e88e0b12bc26bc96b09ae078446544d7a19e2812257c4af09ae1c1426392fc8e0b) (q (ReplayFast.packedGroup 6 0xb924a6cad7129a2f6a783cf071ffe41842af906a9e0f3c1c7fd855720013c1e2ae855920c51b0615785ca8d3f120c2d041a383461a7c3604e7f9e0e04e40968f7c9c87390c09c812d1ee9390e721812f1cfd4a9e011810ca5430aac11a4f01825a3c02948c4d502a14a2e12f8289057d49d61cd844f07d13be626584b89c6306240a74bad9df22eb4718526d8d861bba1b8c1c304ba0dc2354c2910d5119567558ea50caa3aa2935c8e900f22cb2932c1271d5921467f6832120512076428819f103948760bf81ba9ab301040894c07819a06ea459cc071712130c611446388c60e9413740118ab2487435886c70b0100366ac83e9001a00444594859833e066440c482390b22bd40cc882290b3067c0cb8858864f1654857405b80b2016c19346a9a3ee1aa2931c59904fd13ce279845b09cd497645d87b123220e2a926c0c11c9a01a2924c2ad0b8d48fe2db856ca47b0144105521b865a07fc8f8d329062547a62b891c787f608e23cdc57f0f35470e3248c8ca36b236426288fc919f132426388cea35b21f447451978b4e3f3c6748a3ca31f03340da5181a10612da8bdc23d193145b617087690bc6154c23085cf055a45462008234a2570e3c890c17d187d43ee2b48406a1db499419790e38d5608ca83dc2db071d2ba60288ae8a0bf10f487d4767a41613043b350378abe156481b505d85164972805c24b010d3f560be80d522953e660be814e9e73113c1cd83e09df304cc0968ef88a2f145c3c6872521321dfa28bc7130a2e133c3b180f90b6a1c9228bd20b0a2d3c7e7f88321205531ce1a493188ef72bfc954473781de42f2321c3d10b3a47c228bc5170c861e4430e90408c871e3469a90df0efe1e443c6832f0e863f6486c45179a6a1dfc39b85170ef6190c3c6477b80c2017c2648bf48a2f145c3c88dff1faa145e639877f0e6e1e3428b877b217e13143b14c738e6e018402f87130f1a145c3bd90bf0ec603e477e8ae70152028403181bb01f20e1479c923f1e3d1cde3c880ad015214243bf87370ef6145c3c690e30e4a13247cc473781de007400a871318e6190439b500389a62b9a39bc6f9028e1cda7ecc74306a21c924eac457038227527eac4c90efd3e66031806120060c847cc4f65815a02ac2cc85c89a6b1dfc69a84c91b050ce617683389a6b34d43c64e5f8aba3e6a69ac6012466145c3148e5f0ef6139c6468d3508764aa23bdc77f0f2213ac3bd4f4d80c6017c17082389e5f0f447a74f038982297a77fc0fb09613b9609481271cc13b7e17685f09daf0bcc1a583229d0f166416d85e29c97023c14244b38c2e184425983189c6f019403185709c0f1654701c3d123e11bc60c886f09a33022c68c4ded8b2a4c4a6e6c6471ad12fc62ce895280ff02f403f49638b3a258a570c64b15c1010e3248e0300864314040440b80e6102a072c24101c927562af89d524350b665f8838085930b6416480b49b8718a433282af193d36c60fd85749b33132c2914ce18c5a170c3334ca79a3e19aa651c59511ee1b12629c54b13f2478a61fc0d51b21305e17e80eb02a130160d88bfc8b7b16f46e14c0381ee12b2600c2a323052ff61b2836301692fd67998e8702523df25f9c4eb21b52fa605780b10b950316062809097cf14bc1e5854a975b04cc0938e42970f16545c1c3db26252dee895808096eb159c3084b71835e05b25b7c5bb04b12d660be815696a305b406f91629697013c089499993322c42165c283050a0b2c12c433b847e0cea4f5c9eb1cae3bfc7194b45994e1a425a0c07701012cf612e837a96730f2c24c84bc966f16542a64b33a022407c12f8eea96632cc48058ee504c23f62598cb3104ba098c76f4b319dae097c7ea4b25a0ba195c82f4255853a095253cca790b9d2c8e7ef8eeb04c6407a58ecee904c63f7258dc1c904ad2c6617a8314962f061c0ab4b15847e240a3d1cbb10f462f52574c39f00512b9e5738f0f1c6e04b477e4ae795ca392c0998f4c95cb049c0948e5c95c70a9c12c49bb93762222570c027004619240ab8d630162463c0404adda5662ec2560c47f21f12aee15785ce95672acc48e499995620d2c52e41cd89ce10940a281cc877b0ef45d848f591ea266255bd01f1fbe097480849bb928208fc4dd4ab3988208fc5584aad8a9a1834297853106322aa607f802895330bdc17c802894bf438431c4a5780962aa2519c0a5014e173a4e4c6510bc643b4040499f828209e24ccca6d06ae27b24cbcce116c126368f6831905ee00a24bacaab0b5e2a924b6c1090635226644c8ad892d3420c01481010971197e32f90f517ee13ac608495d94fe30844bd4943869a0d444e5493189862722495d02b203e0de47df4921869a0cda48bce811e5e04cc7dc48fb94be0d5c4ef48f586a20d344ec40e181c2038c30847178c3a1c5a476c2ed05d6273a475c34d24f123960d680b5010630fa45dc35d194522662638abe910b0054010805f00ca0f74203487d898e232a431cdff210a289241bc57b0afe26ca3f1c23d0fc520be30084b6905303bc18447eb860a26223f1c4090b251f4e05280a306e51d062d587408fa30f3425f47c582da012487c816c8e831d0404386170c961e9632884790b411e8e2078b2c8e8316ac3a047a1891e2eba3cfc3291bf11d063a0875925061d023cdc79b0c691e7620b83128edb) (ReplayFast.packedGroup 6 0x209e00e816f016e364239dc16f1b590b8e2b1856b0c2107a641381e91d7a0a3c39d41e988c2209c143801d004605bc05a8b7504b23aa41448eab05c607a49d642e385c617225bac287003a209c01280170046320c64084df01da08742b0c56116e9209e00e8ea705323af40b78461232909b61518d908427445c90a418d839209b4129416f82de3aac10993a11c4505be75d82131c46002c75188271d4e05bc14580c307f610047598eb10aba0e5c0068c870319084e75d8213017e398a109ccc3104e3a9c0b782131d6615740068297030e3aba890c1d504b1330e8908eb908aa3acc109c3f91985063604e88271d4e157422a82131d7206340c78ea106423aba890c18d03063a840968ea2904f398c413812d030a3a8275bc0c301823a8c0058e229cc705f47514cc39d6e45a409c817f1d4527761fc8eb2904f003c711473b9d561c6e1128eac8cf70ab423585c8842b3ac41cb88268017003c0054011855a4d82007c2291d59002e0058ea71d76033402f84011d6211841fd8eb3072e003c75491f905523abc3758cc31d723a8422a89dc801f3a9c75d83fb1d66157400584011d62017c89080af055e3abc9cc83210e761ac436c925a8017100475d8ea71d7a003c9cd800a801f3aec2e993a280173a947318010801305dc02c83210012459418f891b001e0852004c00900161c6a0f4c1e901a2388a0f4c1c303b615a47598ebb0aaa02dc053803100d2352c33f8eb501ae19ec755825d03d2398c1cf8439084933166628eaca75b3ab41108ea4a7574e6c75253a980be033c05a519585160a4475591951d51454e35b9152a74f157475d53a582f2452475053a39d564e861188eaca73f157468b539d8552119c33c8425004e096494a82528583097416048278aae398c8a688270b01487e038921e967710e459d539b845e3ab29cccdad1d414e5e0908ea0a72b088475643f18abe0e5c22b83e883470fc41bc817303453efe05a8e5788be338a32fc65b0c3a197a5bec4c709922df257eca7d098a2a52553c2f3233d0bc62cc82d705e129a65348aa70696294254fca4915fa0d2c54f4a679cae279c1ab8a669caf0d441a689d093a729a41a8834d13a526662e3823a92633efc72b81311e8d23d647a899891f723ec1a689cf06a224c247dc8fb09862794532c35714c93d5e5658af509862c4247fc91d11fe130c46d4ef7826204dc09c8ef69d833b04130825d1d893b06760825f1ead46d6564882101f62552467c8cf236940d681a8e82a7270e5c8a65391a49e308a700ce211bfa157c6be405180a20f72220c04b0c2a185c2204115809e0452220c39f088136ee30a8617003236ea6c0cdfb268633526b9cd730ab215747004d739b02155c6b9538f887a4aea9c6c187068d273e1a68351139d4e2e075814ea713285453f834b15952a265448a2506962b6a9c3c52b23754e16170823aa707078461053818a7a17c291fc60b0c0248fa9bfc1ff0ed126f607a89bca6fb0f4488991c0a6f7132c84e480f8b3a203a9bcc63106613c5e130825f1e2d4dde2cc82d70bc5466e016919b20d54dd619691cca6e700b42c3906b0d8e1a1274bcfb9025a3dda732c55d1d2d38a6306854e9c4f38a47328e2704ba38aa732c25f04c239929b8c5950bc5306e296862b0ae6306c2ba536f83b630829b6c2290ae5497e301925ea6d710148515369880212da73ac4052415398e752853f1d61277619089dc9c5338a473182631ce94d9e2cc8c8ca56f191c31692b69c6338c42735365a6ca09349855365829a00a29b1c2830192023a178c1f704fd03c617880f106094d769ae8978a6c311ac661535f906e269c2be89aa8e47185c30c872301f21c3a9aec3b512cd4d6e8c6856ea69f17b418141e38592078a9a1d34301f24d3a8fdd1fb0a814d3e3098619098e26229a1d3430c26185c2648b6aa687185c5b0934f2686184c30c81351ba634f40d78330a6b306bc291534f8c2e18649a784c7106203d44b5535783820a2c68b444188820f729aac4071a9f032c2228d4ea6a70fcc6f9534f8c2618649a753518c9e178a9a7c9890c26185c5b580fb10954d3642b80fb17092e3e30a86130c2e2e3a9a5c4c70c2a185c5b2857b16c54d2641d80f90ff52e3e5c78ba10af22e5a106c2eb0c4a0d4486781db04194d1e2df85e2a68b15f42bf88b29713185430b93450afa15fc5c453458c2a185c5c6857b17294d0e30986170c324d0c4c480f916d54d0e26386150c2e2d8c2bf8b6909064d062648b60a67f16ec2f1533d8c4a0d5c32d533b9fea3e04190902ea67315f431b533786524a3a962c34b20f20dec11e92c4a0eb08fc83a533581c200a2925d24b09cd47562d191d4a3fb07848fe5333808e0252996c1fb265716742a6532787ae12da600c46d180126c619882329277220c49d823f13614c961bc828d14d54c66013801f00324c2a98bc6170edd4c4620e8ca121a93f3e2758fce818b00fc062530d809243e28e5c52923954bfe02784b6a5fb0d5c1798336a5bf169c2c74db18b3a36c296ec46d0d814b662cd8552a59b10f402390f8987f0aa461f5029a05215747f452c1852e084a582c41f075d27762ae829713b929a65828a6906ae27a20dfc1bf04a53c460198399085e3c44835c0b900d1418e2e285c908da19a2830c2a904b140065fe86689fff03542914ffb899a)))) (q (q (ReplayFast.packedGroup 6 0x320631684f90b82199262ec3cf25b1314e1c6838b1802199a627c0751d823d541318f6898970064011810e97eb0aac6594b75814a32fa51cc10501fe16c24eec31122c524c60638092914f18b433448a198ba19a2413cd311e711fc611f93008f2f166498b4785840a26323bcc0df02a11d1e02392c28e77037c0be81508e37031c376c047011d1b7699483148dab250c4f046ad831e1b1234ecddb0a9d1a6e2cc81f9253d1a5e16793468cab314c4fc8ddb23c64c4a28ece2921e511962a7860d0631115e296931c88a7065c1be442b85aa08d2211c4c10c751066012801b02190fd607b80f90fe10fc61f880f701f21fe21f8c83901ea25da14cc29907cf131c9a0437180c60ab496b431f898e2d92160c46520c9015e02b8ee71db20974771429b90e203d44df4299977a13145b5429183121e5a136cbf504da3bec09b8e4484db04c40958e32842b0b6c1c542138af217520f4c291243d05e673f893082ef0be407f90b282df0f4425d860b1e9d048625c83ff097904760c78508816f2b7432c409b855e461a04bc15b2649015e02b900d04c23f6a02bc26304be3f5a007c2a31975002e21e874721f1000639d8ea1016e0002004c2f50631000e2618abe8003002c711873b22d22774004816f0006026c09080008007002c711800f1d6e0474753828b274e000a000c00f023a3a9c145800b1c463adc0b78ea100ae15540bb8ebd08c2000c22a8eb9012e147c0008c4b1d5d000619092c10d5a44ec85a867d242600046934177801e0474753828b1d6e05da02bc00f023a3a9c1458eb700ae3af40bbc45726c1015e750800f023a3a9c145800b1c4605bc75d855d0f0a229c4508eb51d72025c02b8ea922e644ec33e8d2b22d20ffc7584057987e19e4010847b1471001602b8004823b04741528ea9055a3af40078eb70016388c75d85d3272a3a9462780e50b121afc75a866f1676320a08ec06302de452c75a8177023a3aca0bbc06302de33aa08ec06302de047466b8eb8823b018c75d800f0016388c0b780b508c23af42ab828f274a229a072c2890581003e7558ebb16ea003c0b785590aba3af475982a30ef1003e0058e23001e01840318065023a3a9c7598ead04563a940e0803100d219f4897913b1a2e02741f3400f96ea003c75e800b1c4605bc14c80e523223aa40bb9173227619f40bc8eb308ae000a0bcc00b1c4601a4019873b1d620fd48b440e58532002c711816f0166113407280030dce3aca072c00b02ed003e0b7800c80174e8c9cd80e51d7a017c068816f02f2117405a8ea5001e3aec2e982871d6e002c75185590382345c644891b04ba1afc75486ef054e3aba072c05f01a205bc0bc845d016a3adc159800b1d46002415682a9055e3a9c7548eaf06f24e6c752865506e20394190939682f303440058ea300be05bc759817903d23af423080b5055a0aa41578ea71d523abc8b9891b0d7e495c9d541e99d663aec2e9939b080208520bcc0d11d76017c0b7855d0aae3a9c75e82ad1b2105de711873b023b02fc7518eb71d5605bc75683891a8645a2006c0d704d900260128c811d6600242268455089e3ae475a84e30855002639d8ea1003a05bc0bc8eb90012003475e846d016a02de06a80d1012f0a6c751400d99023acc18f8ea70abe05e475c8009016e1cec75081e9003a00340b886eb1d45002618f8ea719023acc39d8ea103d2106404b81771d7a157c0048eaf054e3aa48b986b10db2114c1f88eb508463ac204bc0b3063e3a9c0bc8eb919023acc39d8ea101b2025c75b8eab19860a8c14e811d1d7a3aa434e855f042505de18f8ea70e763a840f480d9055e0aa47578ea902ee0c848d04419863e3a9c0bc8eb90e763a840f480d909c63ad4039851d08323af41578eaf02ee461220cc51d02f23ae42718eb509aa0c7c7538c811d661cec75081e90abe002420c8eaf0b120a9c754451d816605e475c873b1d42036404b8eb71d56330c151829d023a3af475486970dba147218fc73b1d420c7c751812d24ca08a4711451d99023acc26a84e30dda3ad218fc00b1c460c7c39d80b3014a05e475c816f22d20cd428e81450a050c7e0bc8eb90e763a8400e816f0dd6117c75180b501a20a6e0968e22816f00740b780b719ad08462aa821c82f30844753873b1d4205e46408eb303d21c6c7558ead1d6e08a41108e231d4a00c40348685190e42ec36c85552011084610893991d45084692d8eab19023acc18f8ebd0abe0a6c39d8ea102de084490a86d506423314757429b8e763a8406c829d05423aa475783210d36457a108c31f1d7a496c755873b1d4203641998143104e0a847578321053608448af4827a4b63aac0698c811d660c7c75e855f0e763a840b792150daa0c847578ead070606ca18fd25b1d561cec750817903d203640b782a3104e465418f939906423a8c757838701a60dac0a181b2a32b0094011807100e63aa48ca8eb4a733496c755873b1d4204b493282311c454d862af800ca4b73adc90ac73b1d4205e46408eb303d24e9c006519588ce09640a6842a8dab3204759873b1d42036400e816f016e02d422f845b1d721b5475a4e63853e0872007c00f1d4d330e39d8ea1003a05bc65080d71d5e46341908ea6990f07a43558ea900e242ea641cd2b1d61320639d83f907f645a4711469b8d3648525bac71b1d4d) (q (ReplayFast.packedGroup 6 0x33e2251c4a309ca145c196870b0f19139638584e509a21e32385d31309cb019402f8787080e0ec4385874309ca18b43ba878924421e043b192008eeb1c2c3a184e524161e32272cf210f1a1e24032805f26121e44203931d09ca0f443c0470b8e161e0a3a1c70b0e863e1c3c147438e16128c032805f0eea1dfc3e08407090638dc2ef8b3b0e851dfe241877f0e1602b40328063004211ec3d98571084a177c3a1c0a9014206ec3bf870b0e86067c3db84c90f191ede032805f1cde39747e48fcd1f6e113c82e47b396aa1efa3bac483065a145a385c70b0eea120c69a47758e16482c3ba87430f661edc3d7922d0e511ece3d9870b241602ac2aa80ad0b9a1f2c905806300c240143e78e411ece157c7cf4e41815602a41b9805f02623a3c7ec87908f9f0194031806100be3a540988f608f971d0c2bc87cf23c21caa3d9c70b241602ac2aa80ad0b9a0194031806100be1ecc72f8f610272393c2ae8e408f6704bc0968e6c8e171dd4749874301560284030805f0f661f2c7d5819f0efe120c173870b1c851f2e02f84a30aaa018c3e5823503ee0cc23e5c2b305ae1f2c98b85da9f571ecc293805f0e86018c7d5823505660e027d5c7b300be019420383b103b615123bace930eea1e3272fc06500c601847b18e5f1f191dd63ba805f00ca101c1e780a1015a122c97085ff094602ac031832d265a0b9c11a81db0e26433c392477580ca017c20383d11d26120c69a80a9014206ec3bf874300ca018c3ba819f098a3eaa69acd3505c93a4e30f8e9326721e22749c7430152028403284830efe06ec264819f1d2639ba7d5cfab1d273f242ae8fd0967b0d2c59e90789cdb018c02f8e931cd91ea63de91790f514cd62be87a8a62f15fc2bc87be9e8f182c300806500c615ca3f0c08b0b3e0a123b1c57f24421e02387c1ff046d128e7a393170ec61e34030805f002a0074251811304da130499a87e10e1d4cd6030805f002a0074251811304da4ca626090848ec71d8c98b806100be4c9413680ef0e4a16d438953258996145a78fcf1f1ef94c5e7a3878d262e1c94842931d898e1d8a98bc0a90142018402f9317037606cc265810904d94c5e7a3878d00c2017c0bc931389824c268428724a5d3042425e92dd8c1e0c5281ac06100be40d296bc4d10a2d3d1e3a180ab01520284031806100be473c1b986450efe1c940dd819f19ae388c1908f469e4302b4055806500c618ac79052cb8b3246ba802c06500c640124d2c4c313494b0e24b9088a583188439252b197fa314a94fc2a71fad4a2e0ed8c5ca4ff16942ea4da18c02133c6d05265831e48141b6525ba14209fa90fd2e912fd48563328374a42708fc4d45203899612fa7cbd08309793e3e1f687009f173e5c7c584511f1d3e5e22a844f1f2d3f4e32486111f97127c24e80289f5f3f4c7e5855f1f5d47163348ea70a4546868438bd8a33b01a438d802f000146562338424838307049cf5191830e0d049c54e4d81823934695518786c20d1a02ac0551bad3cb602f804126693ca60008f2904be3cb28c2ca05098e288a78bcf17000145b661d8c430af230c28b4cba5098a3072714c90f123215e44834c018cce300433445ad8b5a38a28afc38b180a0e4a82fc59d20be258c8f14db58c1e126424d84171b691d6e6eb842508321d6a8a0c0a7016206ca894c4cb238212fc86ec49b021942d631192e498e7067c86c8c730a2542ce0fd82d71702353c142506b83022282716c12f1c594196691827ca0bf152c6ed82070aa540360f581f900513ffe7ff81b30a4540269a480f701ea25e2648c34b19213c4e17691c4958f3c4c7728f50958b2b142d78ac695df022408648538d5609f240fc81f15de065c42949c5983227144384fdb91da0c1254fd20f09cd299e5338a9e9faf180c2fd86090c1e448230ec6210c3a2892753c0d51d4d14760ff851c9ed302f49454b8f8b2a45b23a0c5390e8123de47b86c49713167c93f467b8ad219ea007c0d7001d198e33192dc96f72e245c7473b85b6498a38dc02d20d51bc622d905e8d1b119c93343e382d61c6a1efc1650e75010e30285fd0ada19341fd856f0c8e4504324847b084e120c28086a70bc62dec34483df07c6010c888868d0b120fe437886989eab0bec98442cb8b320b2a209c2f5082523de7c388f69df703046a540e7802e039a572c12b15c93b9e2ce92ca9333266411c44e3818e4672148c4e305213b8e02690dc9db30434088804f2211195e0c3915a881b05ec32b840c9d87041c08085b097eb481c5fa86c4903f06640cf881e9d83166467c4ebd9d52021a75dd2030c02439a75cc2df03560e4a671c4fd19c51d9e0cf87669d6f117c05185089d6b074411a4eb3899a12e2758c0dd01d212e2757d1291c313ab62cf8cf89d57442459d8dd69d53167c9044e9d8c2a3a72753c46101353a96266911e9d4707bc34e4ea1855a08e274bc3d7246139fe2ce82d3256138ce66286ab068d16b62d68c370b5e30f22d6c5a70b5a30d2714cc3b188616946204e239d2e3a02135c07904d5364624184d29a63131c5b642138b5a084a627cc4f1d823b0a675c0d30375335e7d48f5f025a39a2662c2ab04391aa60c38372838b07143544cc3883e375a65fc19702b9314e6298668997748b444e4c8985a20e3a643c2df0725320e331818f055e11b4285814706e9) (ReplayFast.packedGroup 6 0x375a751c4fb0e253a4e58b815709f619a2747c44716e13a166eb8b169d0713ec0ab47ab89f213ec1b187aa9cef042458c4e6f8b4242e2736c8a1030e19a272fc2a31d41397606a81b49c8b312c18c4e4388be19aa720c3612392387271cc2df12191d8e9ac84fb0ec502ae27a80aa819303240494e2780f23b4a00ac0151f2d1cd600a8734927b005449e4e0f802a4ac26edc0151fa5374600a8fca9b6b00548e24d77802a3b8a6a8c0151b69300600a8c009a6b00548064cef802a417a66dc0151d85328e00a8ea68caf005432b4ca1802a3aba629c01518a50a5600a82948f0b00543c2469d802a1a72160c015058116c600a85b09473005451c4c89802a322264ec015229531de00a915295d30054574400d802a003204dc015013530fe00a8fbe83c700540f14c05802a4d925fec0151bb5243600a890c96b300548004aad802a328a554c01526212a6600a918093ab005461f498d802a4c2a164c015059125a600a8bfc91cb005460248bb802a3f52442c01524b916f600a85bc8cab005432a486f802a44aa428c01515591f2e00a886e8f83005445d47bd802a25a23dbc015153103ce00a80f28f5f00544c647ab802a23923c9c0150f25105e00a841689bf005426f47a9802a478a3cec01523f11e3600a91828f1300548ad46d3802a1b4a3c1c0151aa106b600a81ac8dd700543754781802a31da3bdc01519391dc600a8ca08ec7005466d42d1802a0b423aac015213502d600a80b48e5b00548454029802a00a2395c01521051ca62cc88f68e4b005431692070d0e13ec6bb4723881e4452387cea907651be66e8811a8db300543168c8120011b5e3f091e503920a9e12c9061054e199a358c6470bb7165c8d745498c8e4b2a28ec59f2171145e30c908e8507167c04582828a171c4431b44a38c3242e2224c2f323ad0f960118770878f005495882df22bd0cde1da927084ef005427a91c5023713d433240ad802a1e72055ce1d0be618041b088a70cd61c1c27390b90fae165c9ce40a989ea148a050c0151d45019631688a70cca0d242d183370bda163a031cb5902d901860be81650365017e1e384b680430f8c0b5810d0222038c0e9401f802a0414554401d81ae463200ac4a3002a007400a84a3223e4b5c00a401d865647c42518015065e00540ed801d25ae128c00a91cd0f063d3490d878921221e0200ec015223e128a00ac065002a02a4010801d07ba007c833923319dd007625180150152007400f81130652018c02f870e803f128c37c854905a6028400a80611c1e018400f80650df248cc0b684490ca1018600f80a909461be40d780611a2a134c3b140618946018437c401f8df2128c30c801f00c306bc28b401f802a18642a484a305a6007c30a820b00c6017c0308383046d018602f806101561f0465c8d2906421c8a055c06300be09da032c0a909461be42a482e1246602b4031805f003a00540328329071208ac08980ab25524b640b685db22b21944030811b064209de68d812d18b1046e251854900ca0e241c1801501520074194811300be02ac37c816d246602b48ac86511a52333c0998c6680c3018402f8ced196a04cc62640ab8a92019400a80a9003a128c19481130df20b4c050847901222dc2032c54909460b4c055806500c6018402f801f02363dec7af8e451f023de41cb855d0066094c7b591730d6244ec36c867d07d20264034411b80ca017c28584a30a3a018c08d8e891d063a14734855d072e176c02f80631cd20194742854909460b4c00f832107ca3a0436b911722e6450c73b411b80ca017c2a4850b0946186437c82e12466018c03081290236335c7f68feb1e3a06bc13b80330ca24aa476d843b0172209c7f7411b8946142c28e80650a9204b42ed811b0c321be416982e10156018c030801f06421c9470c933b10a2409c9549029072e00cc75e83e504a21b448fb900e8e4b152425182d30156007c1c390351f7a3f0401983970aba0f9436891f704a63ec22edc54909460b84159872d0e521cac2bf85da8a170054054801d02261be42a484a305a60b84031805f003e08dc1058e39035e1dea054c4a30df202b405487250eaa4ba49928517096e44240d793590a1641f41ad47558e4a128c032805f06524c94203472587a21e342a482b30e4a176c2bf87808e4b128c2a482e10f111c4e2e4866a8df31d5439286f9145a1c4a3aac78d0a92128c19487a90636018c032831524be4b043aa86368f531e3400e8015021e128c19493090982152425182e100c6018402f81790e4a1e241c387b70f0215fc99d4795872e27523b1d23300ca017c2038cef11091d560ff84a305c21d8c3aa93350ec715ec2bf87bc8eab128c17081ff0f5d15263c68d352626145c032805f080e018c11a8021002a11e43aa83dd0c2a152471347558906019402f84070762018c11a81db003a005400f861707a248f471387cb0ec6043485f84b91e8e1ea47b292391e0e1d543ca840f0f551d8e251806500c64d648928c830ae21d8c3d44e3783221452713d2330ca134d6251806300be0ca411c4c4f8b2e33e23e7c70b06311f2e05680210b3e10923e0c12d024e31223dfc61721711ede032805f23b51ece17a91868f23042425e4787989e04b4713477f9ff6133491b47758b9219923b1d2390f011d0e26084ac8e17183c25e44e58b3a))) (q (ReplayFast.packedGroup 6 0x227e51f84c31429200e1f3880324621da41d881db03fe37fc6f19112900711ec401410586260c6c08287b6900737fc31c90850bce200c5244865803e1edc18a48238c621f6440bc29910c50b4616885b9215d200e501881714291f76170928f072606041ba85bb043647a23afc4e70c02219215ac0a50146029c0d58375191106e63ee937f0fba251415a81b9240e1b140c7862d0d0e417a0dcc4830b6e121c90386c5031e06e447b85970c5a18c45fa856f0ae2182c95d83fb07f2419c1018dbf24961cc614c8ae68e5f481c362818f0b6e2fd41b585710542471a15ac483056a213415a8aad16aa200a289c06d04690ad624189450fba0ad458585130e5e40047d884c914311cbe0db82f51bfe208c1be8349068e432c8a4815d01de00246c9822f0b7649dc5734513928a0ad44f286210c721304001847b0fba251428980ef001207b40fe8f468a2705740b0885911610ad64a2875f056a3ec4411837d0696426454b42b58ebe15542e882b508a6144c2648a3e8a2713244e742b5856a22da206c34b2712130c54b42b58c7237fc2f492f30e622924397889f13b628fc15a82b7047e467c0cd8513063a116420648b79bfe4b6c51f475f928a277c4f2862114ca18e445b90db098213a4755875e93cb27bc5aa89e48ebf1d7c5674a65a132299457a49df93be1884001863893bf27bc4f292bd13bd2c2e3578b190d52037c2dd821b2536105a537c23f1f6522de53789ef116e2a9c58546a98d520bd43578d93068d25164a287dc955b426442049458f3e4cdc0c08483090e06d2499c0af04a60d7a48fc2f71c890d7e1af87b090eb08cc3578f848fbb1f74214923107624d0443a891f090618845568e070c7225ec4a2491f8fba4d0491883c507aa11d43b48487064e16ec6c987c11c0e2ab42149231076221d419385a3090624cc310897b0c7121d648f87e9227e21d29a0c7dd0ed2076c9a090cf10014d063ee876903b648c41d884291c0e433c0ed8957111a44fc4f847dd8fba248c310863909064a223eed34110864d049b092b90fb94d864009341945a4d029a4c2eb0c420c0c29e93350be148fe3629207031e48fc24b83ef0a051f6636283650fb14d0650d888f03c24d029a3c58908650d761af835d20bd4d0607a830892f7130c4bf47d986c6417a2bbc0fb0fb215da4a2c97b128a143c4b7533f8c724cf63108a1ca62301e4988533985d6475c99ac48d027542ce2cc90b2a64f3c3413f532592d22aea607d08514992a7e2ff8a9e972b42145204867972a219c607531d818e0a0298bd09b217d143e3a483510a1e0df2032c23f09d201924a8c35112a14c4e4f3880521ae28d2988c0f700014c2e30a859b21714c26749814109ea2282960cbe906e9420684081db25814bfe0888000a5b3295c5b852c1a5824be296bc4b101f6248a960c3b11bc54ac61f98570926725ec99e8932a553069483d4a9ba3a62a6a92ec1af010d48e62d8856e9bcf02bc6f34a9f8c1613d454f811a93230df44c85237980e48ce062816ca443029c17347158e2a08d28fcc2a304710f261e492eaa3e3038408749918c7217a456a8a61233e22b24b0c985132a15f44b0840f132147161e891c4a3c707fc8a951bda2b646f425b51db83b6456a8e4c59b2082328a8e2c4cb2382456c8dec499093645e28c6c2d322e9460e07c91bc927f1834292858f047e2c1c49f499592ca2614207899490cf1f0c43351819bfe30e28bcc20103de00a28afc38d0ee2148a8adc54f0c1612da8a9c54f08ca14bc2988fd8a1a70294059848a964f4664869848a8f0b3f643c24ab989862c9a458c8b100f22ae2889d08112f5000e0018ace903b065c40e4f0da5a20a02651c3d722264c9a10acf0d1d0e328c10a50d1a1a203824e4c2d720d2166432487df1391452e2638b62921324243f94beb97d6307a3dec3c30f7944ae00b8090a22f2ed45ff865ca1ef03e44d740438c2e06941c785df0086178284dc49724950b46168933f0169422e30b8649092e1842833c56f0ae2182c29a85331fb2419a841c60b19b60482833d27720c70fcc25d505f88ea3f3e24380b495bf2bac7e78adea0bb127c7cc504d8c1614cc25c8fd982163f6281ac1890a1140a624480b4a04f4bfc25c500d898e25aa802c5b907de15c2800c4c9177d3fe62048dd69f9b125c7e6415581be05527f7c4c917753f6608180289fab148c27d872c83c711b40f14fd38b86170405a4fcd8c2e19244698c689f97076c840442b80da10aa7e4c85f171a1f0c4d54c878362321a7e1c2f521860ca47dfc1fd16323ef606f810e8f831f044c64fb785ea0ca488e4fb1832e47827d5c35717e53e5e99b879f1f0f060487b81b492a30df40c889509ef304247bc495192a2148a7c2c21b06e93de66a884b8994306bc65093589ed741548228ff91fca1e548264e8b9f0a3a2c0968fc29ecf185c94a4203a40e080c3624f659d82021a578c3b101de2bc23c1c78304f93d8683186669e9b052c27a8ffe9e8f1cac25c4db59b6a1992790c4e90692229a19ed0bf09ea0cf23e7c1972475080e0c78de706d507c625e87cf0936126410181f100510b5616382d501690926124827c999333243354ee3a2821722720c1af034a059425c86011c813b0e16992269d5f42fc25c849b00c53a161ad8e8498030e1c6004e859d0a19a2753c4f50876) (q (ReplayFast.packedGroup 6 0x233a47bc00310c636c415a48cf8ef212ea15ac2b5200122c657c8a45041a30ba432c06b080244a23adcdd708b61d6a40bcdb10f5f000c43186d3a29615fc4c380fd16d10f66508857f14150ad615a857f15ae28841068986856b2604568820d143507c623085ca8087421c2bf8b7c8007000c1ec82b5008604240f883d3078607dc3d740438006010c15a847b0e291a6e1e88b80856b000c241804307b2166423d848708ea1a6c3cb8e8700ee0ad451f8cf91576020215ac2b512d2205c369469b80060b5c02183d90b3218c4432869b13de07ac395812102020cc469a83c31532101463f8cf890cb0f6400186310b32010c16b847b116227bc0fc81eb0e56121c23a93270d56350483086d310ca34d41e193790472101408684ba91634ddc001482f8b32178a3f6c57124ee15bc1f9882e89470f4c02684be808711ec02142d1821a00a41e180148087000c1ec8599090e128c4ae87ed1d0e0b444588187008522c616b8599116223fc5b747ed80061ca431884a305ae0f642cc87ed0d36264430e81eb0e5604840808d350786410454c47ed8946000c24383d90c621fb40fc92d103d61cac24382d70b32251499390a10ae249dc1f984b68fdb0b5c2cc89908947000c7b383d988ea121c24188f70fda000c1ec859905ae07dc34d82f1119e1aac4e78233046a0ca420283fb0802297c25186ab1a820db47b58a670af605ba52fc9cf14d21e241b48a5e94ef2ffc5da4a698f6204fc80580b492bb166416b81f705e2257485083fb0ae236748d74a658c964b2a3f6c00312a6121c3f6495385ae16646d881fb12a63b9c35591508fdb000c1ec848308ea1fb447b89cf14be28fe369896925511fb624188f70fda28fc524c9730af6266c2618970947f000c24187ed11ee18c42cc82d713de076c5be857b219e276a3f6c8f70fd927be4d889e58d5609fa47bc8f709060f9a4e9d30f09862efa47bc0030e52218a34dc0850d35205e0be907a87b3000c2cc90b3102e23dc23d87150906273c1ec471585ae166438a82f087b3000c2cc90b3102e23dc24183d89323496c4d847158d5607dc38a4817890618c440b495da4b608d24a2c2d70b320a1414081eb16dd23fe00c81eb1c9522c62cc8f0d0e7521961b48149804a005c4c6824b029202d2369c5990da616f42f142b590ca3a1a0b7c9d314d1000e45882b50006120c4a2859507a2195424384750d2e141405a8149081a23fc820816f01de18e47ed928891ff000c47f4945800623fc5da857b176d24de15589b0922341048de48ff881a425a468c4ff1bad22c62418003081a18c414c8638913f000c44f914b0af60c7a32fc65f14ed227e00187ed881a18e21ecc3d90c71197e5058b8b11a248bc56143d98c42187c1ec89e5100e1f0c494440d8c3e4cf215ac4830fda0ad4447865f0c2a1654904800321c218c423d84870caa005c04888cf0c7223fc44f88b103b62e3c1b683311eae103458e837a911f165479783d11706182c9838bfc8cbf120c15a87ed0b2a197c44788fb8bd6233e0ff88508cbf11ec15a86150fda1654904800321c218c46ff88cf063e121c32a89f9002e051412b80910cbe0db419888fb0cb63ba4807855904be09847f4901d043e3f7232fc327171e168c0ed86310992197c47c90cf06ae24da47cc4c7141113ae5d584eb176d223e30682f705f21ea47a742b58906000c15a848712ba1fb44c88087128a130423d888f11f215ec6159339135d23e651f8910856b120c3f68991000643840438945098211ec15a8a4913de121c44788f914ca03bc85f9116911f042444742b593222514260847b0fda021c00182b5111e27bc077810911f22996264899b0c822a4247cc57b14ca132447c4a65a5722d544ce49a58652208a4c8c003134a26444a249a58906000c4e78dfe8a1f276c28789a494a34aec59d84069493299c2bd89d28fdb120c3f64a3f984a4ae44db4991932215ec501c4c7172126462638b988fdb000c87087ed200218e24aeca490af629423f6c9911bfe13043f688b987a246f2432c5cf157602bc43247ed9bfe000c4c8895d13de280c2bd88b9229e1fb42d7840909d24a746eb8ade9407280c2648aec94070d4440e837c8a1f143c106899c92bb000c6ff89ef12ba2644501857b0992213c516899a940727bc5e0895d09924d244ce49ef8992279651b857b1469273e18f857b16f922e64e788b915ed277e0ff80df001125ce967897293b728dc2618a0c939f4c4c604850f15ed269657684c3158926463188299128925763cf8329266e06048c788b6928b000c52f48b785c2228e11d82390b8e0aac1c54865836a32220dcd191030e045c18a40038372000c43285ab0fb216dc3168bf5210615ba432c4830372000c43184c11ef2000c43181b91c0e21948008087098218cc94488a30c82308407790bf0972123476f853d14ce445a451ca8313964ae445148658006218c260847b0372021c15a9001111e03bc944864110c9223e25f91a51d5d21969448e071506219424689cb219e14f46c648658276175c447482382124ba418a880387a60f0c3db4105820a07f40f688648ebf15c495d875e8007120c0dc808708f6208c40186470c5a23dc2db86c517ea193c1a49265200a15c42b7829507da0fec3058203046a05149868d7702da06444c8837d000522c64ae90cf1349) (ReplayFast.packedGroup 6 0x5be009846f08fa11e40018429041a0d643168b5909d21b4c8428511069d004e13b87ef04ee0774009857d077e260c2608359003a23dc0b786fb03b6256c4a3887b057209aa1dfd30504ef004c2be8277108a0d640ee83bf04ee2004260816f26621bea13bc3bf002615f418f83bf09820d640ee801d0c5a05bc13b86fb03b6255c86786cc8df714b431692f907e636d42b684fb0b861cb2366ca1f111a27c450384af80f248921dfc3bf210a20021dfc0130afe15f44fb90850eda28120eec1dd077e0f661ec897b12dd0f66261896a877f07741df90850fd10efe0ee9085252e24920eec1dd106228b450241dd83ba130c42084c301f64a120eec013257e07742be90852102201a0eec8170027007400183d90a72261c3888a2105d6433c2da805b0076212437d80f1163e235c3b98079227e0774219839900261b341df416f82de0d621ecc01d00060f621acc4af06b210a42cd87af1e06328a3d7c4af06b20f3c975852f0a4a31740ed800308f210a423e846f003a08043d7857d0aee26144db8883191e4b7c5c9823d12761f044a74577a19e201c50689db0aed1ebe0ed8721110e26144e089b3191e24fa390c721107221548d4880a8e43433c51d8a11098615da1acc4af06b218741e8891087e3421417584c123b60c0a1acc35912d61874390435987e218743d78a2d210a16d4867884d108e169c88d85d9253a0d645358831095210dc41247af944a18c48c28dfe8edb4b5c2bb83b103b64be450e43f1800628844c383f10b6912be257857f0f5e1db450d89810fcb421426089608edb1ebc00e84af0afe1db44c2892712be26bc4848ce9086613a4207875b131d1db6257857f126e286a257c7e5095e000c1e6876d1442261c5e282eb219e23bc9c047e5895e000c3b6801d0fca221c4c2896513561fe44e0913f00f214fc21989a9132a16247c8875a8fcb000c00e84af0eda1f9484285b5219e130407790bf10be14fc5e2485f90be4ae448988c510d623c242fcb47131a217a3f2c89b148a202c4ff8a5314b6078403c89a9086616242078659145e13a43ad44af800600741ec8479095d0f661ec87e5110e25944d5892d12ed1f9617590cf12ba078429f87e52592235a1ecca4511360f64405925113fd263689f890492c32d243e8492da4a21fe2407cca7071d0076496880f003925765c6926f10bd24b6496857f1436260449bca2d108524b60018a21130e28b442448f788e612144b486d909f63384396480f97e2353c40748cf8afe1e82458d0d306c23874375845f23320e3a432c0030085205e2bf86d28f87117c23092148da742143e144af8006010c09d401d803a12bc36986070b3a4df2303c7ed102e11e400186312182219430383b1116215f42bf8beb08611fb6265862d1b6a13ec39685c319c20aac3f685710c160fcc8e0481788f213d43ad46d3895e13dc36988b10afa205a458c00310cf2f342bd8bc48da71b4c2bf82b50f4313245da46d3803a000c5dd8ad71092066c86b8f210a2912be25784791712000c021820c895f0074001863102de36c45f8932d03f6353c2ff88cf058e347c257872d1ec2063c33244af9a3e17fc001919908be19920b7c16f081a18e400186d282df05bc257857f14362d8c4c086fb108512be31680030e2218e4260827700062f145b487a1130e28842578bd28f8728d450589270f8620123acc9a1098625da106c20d056b15fc31c8621146a279c9238804841b000c31c862107b224b451d87c3101505be0018043027615fc4fb413b80061d6200ec01d041a11e409d86171d520f345c482b502de074c24c8c5682df18c400184c1066205bc2bd857d178905be1b680030b8a46040b7857f24aa40c4287c5a718490ad620282b482772e248708631000618e4524934510ce15ec09d420d8a1e083427bc3d117e1083600e850f1162132c4328a510c0e0ec41e983c309ee000c31890c1041a10c227bc4cb0c62125c6eb90bf09ee037c925872d1a6a301416389368c0f132c62b849923810836001860712c22fac2bf8b011872083452648b190c6000c458857d1fdd22c65e688178afe2f02303c57b0afa22c44d5450f803a18c43d781fb17e2353c28788cf0566000c3038816919f09f435589b08a1f143c23984850f5e2fc400e89630f5216740fd8631029227bc1a482b3102f000c1bd8ad30afa2b5a287c7af17e2100400e859d0c2a000c904850f0c0f05bc2be894c8a1f000c8708639210e274c2be850f0cb504ee7e48c0a803b205c6d8801d056a101409d42b5879a167c0e987d1221a126424d8aef22f904ee23c861d00060ad431c401d902e233c43288cf08e6218c6d88003102e18c409d83ed07e6470490180ef003a0cc42c5895d0afe261c182864105d6275a00ec49b1a6a183c30386170c620cc411b823b003a4e3413886508277000c318813b0ae22fa40068331047104ee47b881710c6130420383d3119e36c4001863104321cac1688ef9066203bc06e895d0afe261c320813b13ad25761b68a67128b3ddc0988e8091ef205c43184c1080e0f0c1e988cf08e6000c47b85710d82499c4c648f7902e0f0c1e984df10c613044678473090a18c410d82190e5a1cac168938d1df2052406e83310f3a05e2467c8630982205c00191930eb623dc86981f100da01ac1fd8401091615c405882190e56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80c0fb85c123da18b432386190eb20c3408585b1096603f410c81d90ade0d6485c8db504e213ec28987348eb3000c90182768b83080c6d883b100060772257c5c11c1d080e101852d11220f4431944138c1e126c24c8417062d080e257820306520b843cf928f03021cbc43a81ed0fba104c7e192c31cba1d560ef91c08e5f481c1b186ea87cf18c489691848407080c24184ae8407080c1f3816e840712bc10183ce84ab09541194203800618ec31686470c32130491f820305ea4adc826861084071b14903818f0c5a080c5fa872f19c6442414a875522a10d3e1a78a108eab07b40fe83111e8d1c860948f9a8e233f6420b831a8df70a64269903c8da70da41b380b48d9b3efc3574633800618c42bd91850c75181e1b48189114d179683586688af7000c89644c390060bdc07e84ba815b0ca4307849b093202b2257c61906b211e42d090b9079f000c09d4359800609de31d82698c6e132493441ef876207720efc3d307863f643958ef883bb18dc2f286210a82286a0b7c0030c7504ee30e863681fb040c08591091fb21cac2d892e68087037c5b8401d84d20d1a009c21904ed000e09d857d0086000c00991c502de007450680fd1251007600e8043002605bc00191c503bd007600980030086471400e416f8006004c09d80430afa47140b78a0d098e4cfa0b7c0030086004c8e2816f003b18c48c24013827615f4001801303ba00745068a37230624a200ec00300260774021801d03bf18e49789081140907760018013003a04ec2be804303ba28dc0ff83c7218637744f441dd8026000c021801d02df14b444883b11bc62812009c13b0afa077c99f804307a24be40b780130c86021c701864d0a5a077c30a81dd03de1cac00a810105fe4a920efc1df008505be2578043827615fc50d80038c4218e409d8043119e05bc02184cb0c4204ec2be857f0006004c5e08bc30fda2f245f6911b09d20d449ac8ad0800704ec0b780430afa15fc2618bc100061fb44218bc91f622b42001c13b0afe010c0b780030afa2f041e7832906b22a0c7058bc88aef14cc1f683c1093a2c120b7c043210a05bc09d40438aee010c3188299210915de1e89329237908365cf8a7f159648bc46d40e18c5a0832021c0430026038431091c50c7213046d88631201a16d486780ef03b64be496c889912a21bec69840e1a38a15ea021c0e10aee07fc1e3831901fe17ac34e87a917fa43cc318857b04320764021908509822264698874909d2148c0d389d5256115ee09d857d063e4212070c577078e43cc0ff8615027618c4842857b0a5a36c40ee85750c9a0c6408780e113be226443e862d098218844a88a8922dd15ee09d857d063d15de1e8937b2382454c08184990ea90d3e5cd8ba311ae474c53d4201985e15ec61c413b800604ec0018a210402000c2bb834f09861c445e98bc5130e14a499a92428aef471410044c389963de21e3c60d05ee0be43d48890869f0f1c0098003095e1c442618003069e18e2261c003078e004c2578065210912be1e891e287e30ca41ac43c7800621240018a210006219c0018201078e0fc456b819723c21fb45ed447d9d62048a1f8c0031442000c4338003002608041e383cf06520d641f8445789964424886849709e64c5c1e1842487e32f6c7058a84879f132c194861924123edc35785a103da07f439581d2878f000c09dcfef02750efe012842486b318b464083c6869f131c50842098412115a15ac4f51bad09de12681d8841b170c2b742018006019409d41dd8402115a0b7c57f229501962638b68803b23e42618a048027007400991c506b2181c009401d80ca00740b7857d133a4264494416f8006261a00ec065002600740b784c10c6607742be820d07a2472488483f1100e27ec44b8a4b095e28aa106c57d0afe000c3188a4110b624043f285b5218203bc55090bf17d507760b784c10026007400181dd07a24424106859b194508361f8889b101627fc52984af145d0776001806510cd05be032801302de15f40ee83d107e226f440341dd8afe15f45ca416f80ca000c3fe8c0e80cb000c032842902de261c2bf898082df000c0328429002605bc2bf87e5143505be3f28a2080cb004c001816f00ca261c2bf81dd03bf130445c41dd83be266a032c3590c5a004c30b864700ca0f4429692f9040207bc00a80e105a10196001801d002605bc0ee857f130a0d6431682b513362204458851100ca24e20eec965110e1fe413b807909d21d6c4ca843282df004c0b784c111720074009816f03ba15fc42184c1041a0f4497c81db105212fa106ca1b098216d407790bf11c22f0c59484af17510776001801303ba0f441f88a2083bb007400181dd178a4ae447341dd800628820b7c01302de07742bf801d00060d6431682b51162421444a8a43146a2744032851083bb000c4de820c82df0f447e592f880874be41ff86fa8027000c009847903ba05bc02189730afa1d620b7c1dd002611f423c846f06b2000c0b78837069e15f44d3899d0fea14441e792eb248e13a42ff8b59129d0d3e001895884ef14444d0420da10a202a0eec01308f218c40ee8043041a15f42bf88b318ba076c2bb420d80061c849458864808711e4001842900850776009847902de07742be857f210a15dc9458a4083bb000c6078721210a15ec0ed8c5d1489) (ReplayFast.packedGroup 6 0x19cc2bb84348d2713ac48e4673867e07b40fb88f689d721cc426920d16b912be1da8ba0864320145bf8bf316e5027e19f81f7013e021c19f809f134a0b3411681ff03ee0ca430c86330642447c14c869902f20d7e0d283ea8643027c4d284d306420504686891286430ca419f809f134a134c86f81ff239a18cc10f90b106be12bc34984eb016e0c8450e8579143513ae4228321144112be4d284d3034a061c382435f86520cfc04f89a509a6437c2fe8633059a08b40ff81f70c320fac19481a506bd106e5fb91a7172d027e19f809f01be105a1afce891f8204b47c040b7816e06342bc8bff179106362758bd0816f02dc2bc8bb4816f13ac609409f867e08b418781fd0c32009408780ad078602dc88f809f080d02de19f82cd031a0cfc0fe8025021e133c16680ad0c320c3c116809f065213040ff81f7016e192c1af83eb8ca20ea63c985a0813f0fb423183a90c5e027c30840b7804a043c1e1821f059a08b4441862f07d607c484d841b000616b405b441b8a021f8c2d6876120e510562ec8bd887d70eb463f8610867f0ca430c86af06360c4c30486030c1a0bdc2578f2d067e0b8499b8233198a1f742db8f8e867f1864194831b06261824301860d05ee12bc796806d078e183c3578673067e314c1b18e0f07260fac478816b235e249c2d083c108360eba19fc67306520c6c18984150eb21f8419f476195ba2f723acc3290eb110561948673046624cc4d283130c06437c14c84d3095e0bdc42f83290d5e08cc3b0861906360c4c30486030c1a0bdc79690df07da1c0443a80fd0722105459888e892670ca433987598d5e217205bcbdd0e2e02da339c61906520c6c18986090c06183417b84af1e5a01b430786731c1e1d64492c42109fa139a3acc3eb0eb210041d74759883601da339c673134a0ca418984af0c320c6c30486030c1a0bdc796893321be134c14c903d00061d62339c3290626180c339919118a519ce19484af00d60c4c18d86731006183c25b83290626180c86f84af00d60c6c33988030c32182430682f71e5a24cc1e3860f07fa0ebc2048925000616b45ea9115178d24961948313095e186418d86090c06183417b8f2d1266437c26085c50fc62492499c3ed11dd12be1949385065212bc11d492d923230f45578a5923a6310a494c461233112be19482cd12220ca4189860321be12bc600819112520a6407e8519177912be16f82cd06520c4c3018911125a383c25783ef0e0124b619486331252134c0bc492986520b34488831305ee0be438883ed03e21c02493d12104f924164828a45185e2a6c613409f81021a5404f8b449227244c19549258b5a410a489c6930e092446189823705ee0872340c6470c9644943488875186505c60b891070d011c8679f87211d35242656381331e0114c62a784650a6214bc00f49018bc208ea47ccee51c9d075647b864b0c3207541af877891ef24cc3bc480f92d2203a442c25304ae029405780b311090cfe1c5839307c60cfc13e48f1a16e0e4a25dd2dd097523be113925e91cf18041d748db9fe204c47af48d791ae15642ae903891af3fb42ab8ff6918b231473585571ce5235638b865a86570cac1c948cf9fa23a6c0968f9a809f013c8f848c58ab23992190d02d1efe0c847f948b9804a006c08748b38ce60c6a458c0091137013c7de4897814a02bc0da488d8c320bd46ed488781e61682441c5330ae24a1c1d74881811e02948904875855e4b02432c23910bf33141c5485d87263e1c1c5485b88be148a422c8451775215630683ae90a316942d38bd0909b30740cc887290932ef40cc884a908f08fc46c484591aa2f6a367c0b31b1504760c786cf023906f61898315009a06f2104c2a30b9107d61e8820925f20c440fa47f9a0723fdc2ae90428eb316b43fc4205a18e08143ac831a9087126c7424839804a053a16ed1ff0c690b2e16e808f059520de1568666904b0ec421b41f583ea00520f7c1ef097d206e125872c9003180c830833f0ccd1d5e3ab8abe8c3b13d490245e785f609342d9d38d0ef107762bd816f0c6246142d9816f0af607744f084c9100228640cb937b01de05720eec16f0af6000c2648a190982077431b83b10bce186c30e91091b6a285c27484da8b6705bc2bd8631230a05bc260857b1ef216cc0018923213a03bc94045b382de13047bc857b0982000c49181dd0b664a021e5c3cb0f6d205e083810117f90b762cc80a505ba3f5c13f480b9b6207ec2ce90e304fd201e11f85af063920165048a0d142a42d450347fd984e307c9168c2a8cab165432a47f98b8a40fa3fac619241117ae2ce854d0c1a17aa32ac9df0ca91fb62ca85048bd717ac428417782ee33ba3f4c1ff0fcb0f1c18947919aa21e4209ec123027a36b23c2c59d17ce258c2a983db0f091db63b6819724fa2baa3f1c40d0c691e663258f64879314bc1e4433f867e4a7a24cc4990f311ebe0578c168f3f00cc41341a38186068a18fc31f179d1dce14187e31a311db640d819f109d1d6e07a88048eb3013c33946338b16048c17c83148b83013c203401da71a0072044c01b0112013c8be4513875e18042b941d984320762261c60709670bf43964423a71a21721acc2830fc20b1c12c4117a136109405881168407013c1ee40fd8c660f3c10186470a2e080c00180fd223a183c21184c281fb)) (q (ReplayFast.packedGroup 6 0x414a0bcd17717a900de0ee8ab300de23d41b6830106263f8c174853d006e09840e181790e1222740f386250d4217c4248866c90eb2a746168afb186223ac611486383ba16b447a880521ea31045d280b723962d7211bc23b1cc608da402c1dd0b5a30ec581929d149d077e3b085012032077c55947a5953a291c61482f30f491ede8e98c288f4b2a748cf890682f31e9446c405f80be1b340bc41bd80ca21e48a5417982f2017c32281bd03ee4774459806b013e0db43cd88f50b161b742908e228f37027c0ee41bd82f2120c0de470183ba2f7414fc41517b106f614f81ff01ce027c02f81db0e020db40de86dd045a088c3cd88991eee04bc1be479b86da3c7c81188630f6d06f602f809f053e076c0ff8701098206f4431822307fa2f7446a85a30ae22f6493c8bce837b027c14f81db03fe017c0bc870106da14840de470194ce23d43808899230a0d4469847018f3625321f8c1dd0b8a0fc205bc0b722d91b764a2902a853f027c02f88b300d605e411d823703720a7c396417982f2201402f87010db9219681e80ad20750c861908b98909b150c056865d21b6188c50e417982f2017c7df8804837b388c0de830f122d05e640281f7013e0db40ff81b700be21340738179053208b4111892b1e3e278242ec199032e2bca402c05f06360c4c40288b2909b017c269480580d6027c0db858b02f2180c34cd0df09a5145e14c902a80bf145c0f681fd00be12ee395875480bf145c02f81ed03fa1a6418a872b09751a66307830f0971017e20286990a2e07b417a864b013e017c0fb86190bc208e4719821b0d511a6640283150c1e1a62402c405109912ee7ec83c3096d017e402851703fa07b425d831502063f64395805f078644240a8875381461d4a25dc30f100612ea402c405100a0c54081809f0a2e07fc0fb81ed0c32217432586511fb2168435480af01661424661815090bb201418a884d8b16027c26781b706da077447a8e22900b200c28b830f0e151f8e16b85992489145e18988030626183c28b84b68f8715fc7f7451786260c6c26584cf0b161f0c28b82d70b3211ec9224517813e06dc357836d0c12145c0ee88f51c4640bc69183fd0fc64284113827c8fc7077492f85c50fc51f0e18986090c321014480823b01ae1f0a3f1c8d7179d1f0e04f823704760a7c17347b7913a27b415c8a588f6702bc0dc89988f4b2e748cf8a7c8ebf077447a471f91ea0fc62d69030867f20b4194ccbf1579039e0738122837302bc05182e6813f0ca404f81b9190e1e041f88473067d0d7e41a84ac867f25a41c582cd0ebd06e6194809f067e07dc0ff86470c3206e475c878106be1c7c1b183650f251e06947870588ea25a20dcc329013e06e4316833f03ee07b40ff86190e0a22dc32386510b42219416682df0ebe02c43c9475f92d202d4104838d030619aa0dcc09f0652314c1b28363067e07dc0f688850f6606e475c87c31c1d1c7e04f833f03ee07fc21ac6470c3210d20dcc329067e027c0fb81ed110a1ecc0dc8c528e0b01b411688f112d20e2a1afc38d07160b341af44158e2e08021d4d28d219608e2100d11b17a9047661885a7185102de100857d0afe3092056c0b71089027e0568483013d02b6194809f0c3202b468a91dd062a18243d240ad882a07fc0fb8329013e18640569175059a047409f83a924111c060fe8fbc8c670c7c20d41df8e2e1972056c41503fa027c0f68fbd03be02b48e04415813e0ca430c90c30d5e183c30486030c1a0bdc3aa811d23e201ac20a83290475105604f8329082a18cc1c3915e8c670b341c681a90e591056194809f0d5e1864861860d0c1e0bdc3aa86030c1204748f8806b059a0acc48883292186180c86f83f909821c042d188630829047670c915522e9027e194833f03da07dc0ff81fd013e0c5458c860321be047423d82e11bf24a3c7cb81ab219a208c3ee8091116e101414c903d113e2ccc474411d8652027c18a860321be0be419f81fd0f6e183c58c81ed0c661c14367811d0ebe33143c0882309a61c7c11c806d162e139c20f848a8f031c14194809f23220c523afc6cf0c1a180c1f692ee8e0b0ca404f8633062a180c86f833f0e0a208c269871f07151d66306860307da1c0423092ee8e0b0ca404f8633062a0be419f8b190e0a1c7c7cc83908e3f08b413647058652027c18a860321be183c2698699900612f22b0cc4116ba2e949298c308657140434c41d58ac2306204fc329013e37e40b28329013e4a3c6fc81811cb903f611f85af0b1d027e19f81f703aa021c19f81ed03aa007c07e809f061e07f419486190e0a19246e88d0d07220cac08e862f117e139a382c32903aa03fc04f8b170715143e2d2850e8ac32e1459f8c0d066e30421bac403047103f619f81d503ee021c19f81d50f02027c19480fd028215dc0b28391023a21d41ba82ab0ebd03f60ea89a50652473430c833f03fa0c3c07f87810532134c31985b1013e07dc28080fd125a1d84709902520da1c142e9860120de158443a87119e3e288a382c3ed0d6e1c7a0eac33f03fa07547de46998ec240ea339c2390ad6101a0eac33f03da0ca405681030e220f0c25b8673099e18bc081833f03da0ca438880ad013e0c3c0fb81d521160eb484d84e7029609e20eac1d510b919ce081833f03da0ca4388809f03fe07dc30c885d0c96) (q (ReplayFast.packedGroup 6 0x2b221edc7d319ed0f2e5008abd06a22d72173c0d719ee449c17343c5888616821e0d29316110eb605980ad0fb50e9e10c8234874b0dbc5e4411d823a30b21d0cbdd17b2387c5ea439d8ca2146c21d84e686eb227445a874912390d6648488f91c750d3e2f18ea113310c8620182368373027c6d68803082602bc0dc83170972171c1ba4315821612ea106c3db0795017e3858316806f00dc241805e820b0e9c53940e7820a018a02fc05f041a0bd488e86af013e039c0ff80370c8a07742d685c51cee410c05b8315063e22648c2922d17b10c563a08bc6843f40f47e0812f1f0108360738037013e0db40ee85c50c8a1c7a100c36d0e3d041604880a302ad039e02f809f01ce0bd4082911d0d52086c94d81df81661b0435240e780be04141f6809f006e4dd402f81dd11ea077c189911d062a04246d280e706da0834100857104461b72100c20117d2087c10d872c843f23d41b68711113246b45ec82b92039083604f81df223a017c1898201006e4dd46d280e703ba23d41b68619080a19dc11c821b1c46069c1f54201843e15c4688856683bf017c3ac8104806f017c01b82f5223a021a056c0b3215900de02f8105015a00dc0fb82d705e242841194037815a080402f81df1046121c04f836d069e00dc23d90a321be130430086030c3618ac189903103b608341908359076a12aa1accbc11786468c5e4432186422cac2d78b2e86432d344608a7113f6474c5a9420d804a048c013825706da083432e84e9132e139c0a08421037602d414a82b10446388a100c3c50fd900de02f809f06da077c056802704ae0d3c1d081dd090e145c01b83b1073e0e741e091a50402063419085270a8215142ab904b202e3bc42c48261122908061b6905b2036414455983590ab6196a01bc05f013e077c05681dd10460db41a7802704ae0e842438395003611ec1b6851701220e940c682010642149c1d383b50a8240542a28eef03b600da1d3cabd1402231c9178b56874b412480d924f21ea2aca1d0c823004a0fb47c785710626088c09184d30db90d665528321921e30d461d91d3149d08065ce8b970b5e2e920c6c975156102b610083c103be080402f802706b20f24190809f069e02b40c683a11209063604f81df0402017c1b6834f064202b40ee85ad031a0fe4851418d87920e94280818d209e415c82385570a7e14ec4268bd0831b21140c685a524f22f5a056c3c906da416c1d280ad0a0241621d2c41f093a267c27343a3973a211c53e43a18a1e2bdc3fe8a4286b307dc1ac43218402077c02f853307820fb42ee918b074d0c3e2e98bd88403009c04f836d04020c3c1a783a103ee0c841f843a184020c3c04f83fb0f66434c373899886430c84189434f813e1b52190c603046e0ff4461430f87da080601381df00be0c84100830f069e44740fb8603046e100c461434f8642080404f8401069d0c3e01280270f52208c04f81dd06da23d42d6830f03ee08dc20183a48403009401383210f520e8c02f8823013e07740ef918b1f1e15b447a911d0626186c49681db04021582190c05f10460e840ef83ad062607fc2ee85cd0642176c461432180be0e841d68313013e44740ef85dd104607fc2e6831501de076c26086d5064233441d7434fa1a619b44cc4321804e006c2468dd1095a0c8432f9091069d177629988e70ad9176e30085ff075d173604f81dd0b5a23d4013836d075a412488e939104ae24b480d927915650eb630788548743077c1d683a12316173403680770842122a2e6c45b2332434c4cc43a180be0e7c97483ad0812027c0ee81df06da23d444883a70b5a0e84824905b03ee4e4405b8fe7229e14fc61443a7873e4ba41d685711f1e15b418984d30446087c33943a5853241521d0c1dd061f23d443187a483bf017c082805f061e0e84235802720ee0e940ef90a321be18ac2e783fd23f1077e013906105e2027c0ee83a706da23d42e681de874b0c3c1f685c487430e94082430f813e0db418785dd0102176c1d04517953a30c452387b7120d12ae25891f309550e861d093750b890e8604f836d03ba2fa447a851700be17740828025074217340ab451780be4ba426985168bbb0c3c23d805f020a107c0128be902ad0c3e04f836d00be1824187921b2146437c30086030bfe18ac88e831301ce28cc08283af08061b5471184e114f11736273846d20690c3e187911d03ee0bdc2e682d705e22dbc87145cd813e017c34c8f79061e447430786030532477430681f706da18240408619265a17342ee8233055a249c0b5892b0d43077456c45dd8c1e23bc84f84e710c91736494823a8a2714cc289430f813e0c3c1b68609010218642ee430f8d320c3c20088788acf0a8c173430f813e0db4304808100be186420385cd14ae1184007848b0d4208ec06a8567020a1adc187816c90f3118443c45cd9cbe173491089988d33017c41184d28c13017c0828467241e027c30c8609062607fc34c861b0812168c36a865b110508361068a1491072f5c88a8bc88dab1b5454446998036009c6ed84268c13017c082839f08ce1864304869910f217762ee865090f3122c03684068d33180c02f8105073e4ba434c47358c4a196a36ac6d506ae250c5304709988e1cd41a346a18ae2003c11c466d81ae0b9a29ecba10b4e2e92248d36304fd079e7f290450a7e) (ReplayFast.packedGroup 6 0x7fc0ee88f5166e1834292859513f24dfc5c0836d04ae23ec05b847f23be067407e891d10e62acc5ae80791db903f60c681bd08a621b407e8868837b114c3f3418d93b2063494e419d83ba22d45818b09162203f453640b7806e0cb404f801300b616544fc804f04ae077447a836d016e0df40c9c19f032e215a05bc1b7116a2c2453680ed14dd016e04f805b009e00dc196875e80b70b5c04f804f06da004c02d859905c5016e3cd8037065a2f7401b832d009e1e6c05b805b13b2227419d8a5480b7004c01b832d0f3602dc2e8830b178e0df40c9819d05e618941bd865b0cba0a3c22c8ed700b64bf403881e9037a440a185c037009e0cb43cd8a8685c718648d7876f0fbe020216bc0b7013e00dc196804f03ba23d400982d7182a2a5451e8aa711fa07dc2cc92c485af02dc04f8037065a013c0ee88f521b106f629386250cb63b5c59e85590a85013e0278a650025013e00985ab009d04768d384b1076a2cd2027c013009e07fc5c0869b1161013e009804f05ea00dc196809f05ae11ec241811d01de00240f681bc823b0774349811d06e62c1c52a881f23c10b5e04f8037065a077400982e30012076c23d848305ae14ec1f59253161224544368b4318290b8e02782f5002600dc04f8311189638cc1d682e285af0f2c59f882d21ae2af20ecc1a10ef103b642e8820809f192c009861920d2004c2d58013009e07dc16b859900120a14243847b0dd9013e009937f05ea192c01b832d013e10ec02785bb0b72108c6c9823d04a60024171802701de313c212848303ba2f1c0768dd702963adc38440ed83ba1d841ba84eb0e2e0c2a027c01326fe120c04f82f5087615c41f681dd006e0cb40ec8311082e0534076812117ba0a6438b804e83b3027c01b832d03ba004c17a843b0ae22f1c1f783ed090e002407782e323da3f6408592390b6207647aa861b047a062423d84251bae1d841ba830b83ba13ac32e83c10796252c96a42e380120bd448f81a11f7a0a5428b41a1815e094c9c6404f8ec22b6432e851106a228f2009c037065a027c0ee8bd9013e07740098037065a013c47a82e30b8a16b46f581a102ef07fc62e86190b3a05dc5f8932d12c60f5430585ff226a220424842e38026027c01b832d03ba013c47a8db10ab60c2c171916f0e6a2272171c5a722de24520d0c1dd11ea0b8c2ad404f813e077401b832d002607fc17a80b7034231740bb83a10b5a013c61d8c41123a14ac89b916e809f077402790f507820d441e5814725f628c21d0c01303fe05dc22141f5847a4c020d0c01303fe06841e89152834307d400981ff00120bd448f8fbd1c660f540d041f5802607fc00482f5006e027c6d881f5087612aa1b9ca4f1f6221a2171d279100909c648787cf10d1068600981ff123e002417a809f0a0a16741ed40b7813e00dc19686a08027027c01b832d002607742d680b711ea068461b90f518850686009809f03ba00dc19685ad016e0db447a85c504e20684402427183ba21d20d0c57920b502de009809f03ba00dc19685ad016e09c411e81a1187a0c7461641a1813e00dc1968013016e09c411e81dd0b5a0684620831d1861068604f8037065a004c05b8271047a0bd40ee85ad03420b8c1b9809f03ba48b418e8a5486e70c7461a42e398522fe4523427183ee002417a809f08460294163841104fa05a437641a183ba04765848b07160502de0ee85ad016e30dc5868a592452310a05bc11d03ba068405b8c41187624749908b10834307742d681dd034215e40f3931f1975079e584837f1169077e483931f15f506865818c37009f293c35c890e803f15f44334013813e00dc19681dd17ba027c01b832d03ba004c0ef401d84624192009c1a103ee027c0ee8037065a0bd40048013009e007c1f6801d047a2f745e38bd5063a169c5ec404f834207dc17a8013006e002404f832d009e3f6408583f10e560fb429983af003a102411e81dd0741013e01b81a103ee002417a809f03ba0cb4027801d0496079c5ee8415078211e439683cb029615841f541e789a63ef403585c0802714d4009404f87da06840fb800901de00dc17a864b013e07741968619178e09c4112821b0cf615ac2b182e3009e47c424690ab008e0a142cf814b07d60dcc3d681e70e863ffa0f3c4d30532079c5ee83cb076a2c922b0d31525a909c61f783fb034207dc17a80090ac2186411a8271241110560ee841517b115869c68fbd05aa145a20ac1dd082914ee3b68a471862478457d430b83ba2c244f688b523a629b214fcb9d11b229f4509922f1591068604f8037065a07740d0855b03bf23d414f41a1806e14ec1858221045e0c440ed832d013e45242b381df0ae20fb420b814d01da050c2b88b7524ee418c08e81dd0ac20fac23c883503420f2c5ee86e5211a0f022b3cd93084515860db873083430684573455b83ba2ac45888a5d156641e22a0c9c506f914ee221809f006e0cb40ee88f50e01145e03582348a1f03dc46c411d83ba04745238c31253a2bea280c85d10b2215a255cc4b07b73ef40358235251a0f6c1a3449d893a04e40978e46893b39640988f488887027c17a844303be07c2221c43b0ae20b9c1fd82348877086c86584228827050405a41bd83fa1cac09041a1a35a22640de81a087d70fac5d243f187863f62032c06517b10fae41d8a131f62)))) (q (q (ReplayFast.packedGroup 6 0x3fc077805b041e048c2608e830a45083e4f68b0314da1d5c2248b0882470d7c50983a320f229f2081c3ad15b1016e0c8809f0f360cb456c83ad17b1013e00e8013065a1e6c04f804f03ee17ac004831905f2048c081805b0532134c1248bd9041e03240a08f9b1e7e1c8460381271fa109262cc82f10d2e3f5a107c79b065a040c00e804f03ee0c6417c805b0532027c00485eb09a6048c301801317b203247cd8f3f024e0b8c7e84103803a013c0fb831905f2180c0048013013e4c22027c01d009e051c00e804f013e040c1968249045e05140a0805b041e09c2124c01d009e027c0819149065a1e6c18c82f705f2050402d923709a60a645738ceb04a1040e027801d0026027c124800902060c62124c0130c3242e40efc1ff0d3d040e0a280938c064c22027c01d065a027c0498103045e45240ef813f009e0a64269820f15cd077e00e810303fa45243cd832d03fe08bc0ed8093178e092426981df02f20ec42438c570122009403141df89a60a645e381df0e42430406484ae84931e6c1968bc7003a1e441d8854522ee149c61a41df978e110c2a34103813e0cb4009801d0126002418c860305f2016c1e082e32465024e2418093001207fc073c4350025024e00e809303da07fc0fe822f01ce009425d83dd0f8a148462b409380260c6430182f91d250076196879b013e024c0fb871503be092408181b7058e0a9c00e88b90532134c19b820303263f147d28fd1074314fc5e3401d861a07dc009861902960ebc00e834706ce0efc7ec8e33085608d405a842107410efe013873f092e191c6eb83a10cc23ad21d7c49703ee004c355824b049a10ac05a89251fb10e866eb88d109fa0b52163c79b01261c54196809f0206004c3238177058e024c38a81df020609240fb909b022e009c21083a121a609621d0c747233209f2163c299066e0754923884a820709240ef830d012607dc009809f01be040c0a583a1123e043c7198041046a0b1c39643a19e9a052c27a8dd7080a1cfc22d802705aa38cc11a410380261c540fb809f08ae247c45c81030e7e1804925424983be03bc196879b013e092419fcad903260574425424983be03bc0498715065a1e6c04f833f04920ebc5e38633062b15e419d424983be024c12485e70629092600981df01261c540fb809f07420c546cc874709f613e439682d504910e865ba914107c6172466484fb0f1a02d413e80cd22e10cfe04981df054f07dc2ce8785113614120efc0930e2a0cb404981f700121e6c18c82f90246183499682f70c06004c04f8103036e2f64064835910020072081c2a7003a03a411a82c71ec20dac05884fb0ee903a610e8cc5106d024e07481df0206024c241809f0f360cb456c8311036e212c5968193178e23a403c913f1d9614fc76a420d95b20e8419f884b032e48320c6c193241903a60ef81030126027c196801301d20bd400481ed03fa08bc0d0820d077e05346e8818d036e09c20c6c4f509ce4aec574818c877f0544012871d1b22315a106c00903da08bc0fe9149065a1e6c04f8ad9097606dc25540e98f360cb40818093013e004c07480f7041a0a6426981b706530f1c596884b03263b4c78780790a1d08360a98d910151054e27a914120ba139c1df8f9881ef03dc0a9883a81ef03dc5ea84d716f1054e42580f781ee00041d08079065103a60a9812301d204820a9c20d0126054a255c193165a12ac425415382a6138685e83ff217d054e00984e1097a18040a944e18f360cb404f8ad910962cb40c981b700264bd427084b90c02210a270c403095723a403c8411800238940948ebe841b120c08141df80263734081c103082218642d0876e8207027c3cd832d02060834208833717b2004c0ef84ab09c10cde19b8b0c8823040c106879b065a0c34077809f0a2e13ac14c841101d9145e6258ad903b211962328bd889d7004c54f80df11220f54087420d813e1e6c1968093020608341e38bd90c32168427581970ede1382275c7e710da21a41bf886089c348ec463890f0fce23cc48388d91aca057c21792708957065c434857910c10f1e45a8821157a4c44564420d83fe0f1c18c410380261864737820d0216040c18883d10d3911961d6819710950836009820d0869110e0648bd8887700240a6841681932f1c2bc8bce81271fdc0648d750126025411a80a500320872106c1ff08ca08349814423827e206a20ac4c11fa910460c9851902ba215a0f3c1e716190fae0c9841107d62f62208c51911f9079e57d81e716050fae0c9923a87b7245490089068797424c887866687830b8c138433b97aa480493f939085c7138485485e484e3048c19d40ed81da22d2128c29909a62b9c0b381bb014a094459882e315b1077e5ec8337037a0d2406f8151031219ac2d1827103be4c7c8f788c7076a23620ded16f03790ebe4388cbf16190cde57d8b03157a0cdc56443ad86fa48ec454834b113903b64108abd01da48321d0c8b5197e1f9a1bac3d321790dce0db833b8532400a0a9c153030e0c2e0c4866885c722a4648889c85af2eb47828e5502523d1212bcaa322f907a678b8f14833b1adc920418d9b22101a07ec4c714e902de2bf886680b71e4408483c31006105c18c404f83fa07b43c883c30f95004e05b805b03fe004c59b8605009e05da05bc09f006e0cb4027801300b6) (ReplayFast.packedGroup 6 0x44ac021c04302ad001e1698006832719443028b36831b03ec94041798c3e188451b4177a25a224a0a9c16f02a6057600183e682ab2e042ca8769171e0b8434b89f9043a45420a9c16f09820322091c189016904761da88e0822f2f745438fab1445042e1f281d0806f00dc474410388c2390a07fc2910fad03de3238cae81db0684844409f847e024e8cf91d50b1d017e1b18ce080b7288c3138bce806f132446f401d86ca053a009c0af01620d947514009802610fc0044015970a0ed459f4009806e00540a38619006e192c00e80130c5a0bd400480151472184407f8109013e06742508cf300b607dc88e805f09a64db4203405f827e18b464082d505fa02d40d6808304fa4514334851b1fa9016e01b80870c3200dc17a801d0c5a04fc39290b905fa016c0ff888680b700dc17a801d0c5a0bf430c90b90e4a04fc97c8886802b027c3cd801300120054077833e802b0074316803705ea130a004c01d002618b401b82f50c96186458c800903da088402d80150286105c63b8cf3117e144a02dc037001207f40f6801d111a14cc21d4015813e00dc0048b19045e452400a8373006e002400e80130c5a0bd40fb81ed034212ca00ac619006e192c00e80130c5a0bd400481f703da068484486110a4a1e6c0ff81fd03b600541d88545178d00de00e93750f36027c56c8a871922288a00ec01d065a473c009401d803a016c30c92af00b6007401b859f0fe900de02d80370766007201bc05f0c3200dc009405f81da1e6c085809f0126079c02d84d30532040c07780f700bd042e23c801c81db027c3cd80930216079c07680f7869206f42a040ed8216007402d83cd01ee03bc02fc05b0f6208f404f879b00be057407687e68217004c02d82f5003a042c0f681171fb2076420f82b4822f024c08581fd03da004c395861921720f1425e410b8c32004c02d801d21723a9c0048013003a0bd42d981d9049e042c1b480f282171de405881890e25040e04f81b716320024117914915cd03de0048499097a126c20b4093803a4c2c009405f938a2074980881e80b7004c00e86190a3a1e6c00e86b117b223a45e78a870fe22f5201bc51d003b007401b801d00be0bd488e86af03fe016c30c80870d3e42e202fc01d006e10fc02d801d00be447417c81f712da03dc323879b013e05dc0498122812b370c2e4405f812a040c0ff81db0f36027c02d801d178e208c02f410382061e6c00e805b12da0c6c0778299023a0752081c6192172077c00e805b013e0c6c18980ff012503de124911c81db057491d887080b7007401b80ed003a1b3402d40ed887e007402d8b1905ea447435781ed01da068407b83f12212040c082c36720bd040e35781ed05ea44743d88405075103de07b801d00b62c6435781ed01da0fc488484c1013e0bd488e879b07d62b6207bc01d00b61abc0fe81ed097503b602d801d0d5e07b417a911d03b22c62064c3d122b5016e00e805b006d025600e91ce80bf05e408283b5053d016e21f8095003a1e6c04f80f700b60a6426980c900be07dc3f140c989a60a643cd801d013e2f6402f8205178e032419d405f836e03bc99980ed11d2212c59681931c4d016e04a809f01ee1e6c077805f0a92016a02fc79b003a025402f809f022e009c84d87e90842040c0fb911d0c0603a411982d5041213fc332410388ca079a07bc09500be007406f84571172105c0814095887e027c00e91dd00be1e6c07b81b709c20a6426983291aea025400b827081ef007402f809f02a602a4073c405229227aa02fc0e700be03dc21f80ef0f360a640c681d481ef017c073801d239e042c2c5809f036e00743cd818d01ee07dc88e82f705962f6456c80c90326087c2608519182249fc60a40f781de016a02fc0e700be10fc3cd829910962dac41a8c0280bf007407391cf003a477404f81b70f362b64474884b03262cb403c805f0fee3b3202fc3170c1e0bdc25c832100bd039e00e91cf0f36055400e809f01ee03bc625820d03ee039c45940f7813e1e6c0aa801d23ba496407b4155890600740aa911d0c1e0bdc3aa415582aa007490184cb03721004136418d83fe047600e87e48207312c06f810f01cf010411b405b81da23a4425818d1659013e46c8b2100f220ea00ec32d0f36007402780ef0622042402d80e70206051c14c8bc7023a2daa081c5eb010d039e02d801d009e0424186831101de004c196879b0c32039c2f59295041e051c081420f88460d1c0b283670829039e24180e700b600740a3801d009e0c4402d85310212195400980ff01de0cb43cd809f041e2f648d688990f5245bc1ef8349082a093c3d8420f97b20d7c5bc8b9d16424c8c5cb405b803a013c084831100260cb43cd809f00b617ac10785490245083e0278311003a016c009820f02ca02a42398405028205a416a825190a608d2107c79b065a016c00e804f062217ac5e3832d003a013c084879b01de0c4402d85eb0c32027c4e48103063e0c545ec410397b22f1c19d85790835016e00e804f02120c44077832d0f36016c14c810303ab2f1c59692b516d5048e14c83371bba0752081c2990f36027c00985311b9a0ec45ec84b102062b240cf8b8480b7007402781090622004c196861900b6048c0b280a91b2239ba091c0130a6205941ff80a880b7120c3cd832d003a013c0848013013e)) (q (ReplayFast.packedGroup 6 0x53e00e848512d1007600e84f5015602cc05380b108b611c40818461033a342200ec4f50156076400e84e708b60764164814e83b305040ec83630e590b261f3851c829f13d4055801d09ce1094012814f1f32028c36c880e803b180424f801d0cd107668928103059106e60dc84c10a3213ea0dcc4cf001226240c884cb099e13ec0cf81b910922b6430b851d1d862a1c176830501de05b43d181d9165906e626784cb1092133c27684cf03b60cf41e881b90a9d13ee26784cb17790b6616c9272867b1e9c5e34043867a4d6427d90f9008513fe1b0808724ba0e3c166876289f342f44698bee89e718ac7fd404d87a24dec265804d095507f60fe8d0889d7154c2a5852f22f10c6e798831b201113860ee898518422aaa26bd26b1095104e209892e87130e241df41c983921bca264c2991e65131e17082050725131697683d70371130e80492fe897713e44b4419da42a06740efc60103bd12d606283c48967011c06f8169021912362468282895f009c00d820a84ef4d7c13b42478182091c0188a8e88db13d408d82af0cd1105e26982991c290f667ac8e67025a3e8a1a1c61f082d0cd60338317a06e1fe2138c8f51f71074e05282a326b5059e1a18ae2821f0444087804d0d5d044e1ec827081a311b405a407d81ba0104089406780ce3ea40e98e690966059c76d81d31cd2019c7d480d100fa0cd41fc83ff1fda0c5c2578fea80fb05640338fa90a42059c76d81d31cd200b405c8d6b1ada0ffc7f58ffd07f21c6c7fa82391fda19f433f8397225e45fc8a6807d1fee10b449441d3880a10040e98f1d00820024255806702ca3ea2255c111021a038c25b41d39fe204ac255416780ce3ea40b380671f5203440e98e69096a06d42908ff1026e3c7423c83e2896b019c0be8fa883a7019c7d4803f1a46101400484791fe2074c08890a71e3a04ac7af44b39fe2236c09b863f1e39019e0338e69096a3d7c09784b2896b019c734858b1e3a04d4259c4051fe1044e0048112895f0e5c8cd83e080cf019c0c881331e3a162c66b44aba2923d7a068c0d101ae08e224ec629083a32cc333449999ce3394328448d847a240a232c21701d1115e37e89be82e305c434444498c96204c878443f832e10ee16c8162886b103c404443386fa0dec0c882b3226215443f0442b869219a433384e90b4614541bc85d8884730840ed837b19320acc11e9262884344e4159936f0fc105260a4815088371bdc0f19008882f189c3118a5c882b08ac8514413901a03ec50943e789ea17cc08d8669030e0abc07942dd896a2d2a13bc27707cd07a616e81e887e3006495343eb801226221f3c009130100de52c803714890b8e1718888835732240d580b487cb41fc31b4357898a31ca191c0f523d5081e312832283e7081c0f9802881fb0d5c07e8afc87bf274c8b443d3862641ea1e3cf4f0a5e1cfa02ec05d00e6113c8b243c582da037c6ac43c194ee2f221dfc00906610ebe09781311cc10eb690091bf0762076c3b943a9a4a6076c743873b0b4608f418e43a39d3a1814996437586da02021b9c04922b21dba1a0c34105fd0d7e0178d4a83970f940e5433f8302060c64f433b95ce3bdc19d8ae5026a38f219dcef71c5a38ba19bc49d1d150cb62ef8aa8834306840a843298542435212acb1b04a90c861448a6a8633008c00b820a862f3fb422a8ff2862b13046508298812b025420e4313a63a4c9a186cd3504f90bf680481111e510be6872887085ef051490f42f1841648f445e42e391b203ec3f342dd80023c5c1318f248597106424c42c791fa06643f34107820e0f4c25e42b5820e0dd2153c1e120e909de4df857913690236024808c84e3268c262897884932ae4589420f809a082a0fcc24d2631021605780b10b9d014e04281f900d60f4c083805283db1ef454c41d383a643743e841e3827607720ead1470e3504ee0048037800607b40f18617006e147409d40378276078c30b81ed031a1efc3878037088e092475384fb008500de31d863103aa00dc3e4928883c706340f6813b041e167c28e82690bf609c41b0813f05fa38740f1866684e3167c13486d71802167c045913101be09c2107c539041e18ea138cb510226006489a42698bfa3402124c1af09021b64238880e83db04ec31d818d098209a40f681ef85a606bc9ac91250152489c3d541ed835e4d6405484f909f638e4892922703da010a0cec19d02ad06360018009049207bc1248271225a06345024271a25a2fec3ff421f98f204320f7c63b23f62bc49404179891a3b7a0bbc1dd02a605dc0f780090f4218e42f4862104e21d6c1824177843e05e40bb872902de07bc3e181ef04ed05de0f7821f02de05e43ec87c302de07bc15384c902ed05e600181ef02de13240bc863682ef47f40bb42a780124a22138c7f3252e213c4de899a843f000c1b7816f200207be001815303ce087c241850b04e2054c94080ef250613040f7429f8012261a148c79d0f05087e0048153043e0a441f3928285231bdc9408971098e0b72138c00904934bc431b421f8906142a107c87d229647f480640a180320282106cda121cd081639786c483ff00246344021808e00820fec8390e7d07de0b680df162d07b687c8017162d079e4fe863683bf13cc20941d980ea10ca0eac4c9177106f668690bc8373182c40b84bc833b) (q (ReplayFast.packedGroup 6 0x109a0d4c07300de01c40b291011a0505960048164831b03bc3bf4183932606ca0b2c267191905860b0878f0efa447c26780731aca1d920b0c1610012184c133876e82c3002438c81610e721cf20b0c161028e1bfa0b0c16100121c620b0c06f03061c346d4877702c2059439b4183a55a1ddc0c187d500e601c43cb87cd1c3e1f1a0c1d0eb0f1d05961d8807300de01c46c387b525a60f5c3ae411f8012251a00ec01d06ba4a3a00ec01d098e1f7200ec8b705c2047c11984050039047e1bb82e102ca085408f847b018a060c036878104460fec23a833515764a3a0c1cbcf00064084776901323b20a247b488a512161afc35e8243123645fc68b806704463f84149815902ed05968e6936b116d047e8658254821f192c1ba40e38b2225fa06dc3bf036e3f04066c501031a1db2044c59f011103261b682708143166416d83d280b30c0c4bf4045919e00ee1d781e6806f07e40434035834a0e3a00ec229006a00741138393019a0e2c1558181042a02d41028477216e4974367401d806a038c11382290012088c00e821b080200dc1c981a90f2500de1c984bf25f2447c01b81a50f2500de20d84c8803b00d4071822704520024111911f0436086401b80c50076056465080450716450c00e83770276054c5be901f1fbe3bac1909010803b031414c8f331646007201dc03b044600d42ba821901c608a4004911f019200fe6658ccd0ca100ee11182270452002407180350436086401b85a108024be201bc0a1006e0114650911f007609fc142803f0532373c85c8d5f09c60e4201dc045194205640508555223e0e2c1c982671d72061c0018291089a01ac1f7813d05323ccc80f8fdf1efa40cc01d805901b6043c1ca83e90da245fc338829303863bac13a9010821f00a423081450dd6481419540379016447c691838b072609f402280cd0f3a106c79584611e6e174c4c385b5006d0286405911f1e6a0284064c0450835028688f8ca1008a1bea01ac0e3044e08a488f86ab021e008c05080351cfe0e4c08f80b71e6a40f40958f80814308a40b24035814208a41118035027605dc65081650f42007c81e403581421aac071822704520024111911f006a11ec3e880c91e6a3cac7938f1904ba38a2064c0b7003a3f84810825d202500d605086ab01c6089c11480090446447c1bb80c5019200d405b816582ca4a3a01ac0571dda4084809803511120a2407a89c682cb043c10b82291bf2060482f40c983d20acc2da88888143043c10b86ab01c6089c11480090446447c050815307160e4c1fb8bcf0302033405a80c902ca0c54804831b08c23cd42ab8f3682cb3ccc55b801c821f089c114885e808b12fc0228f4681a3060c06840e3844e08a41c980410012043c071816502190e763208a86821f08a49b4810e86e31c5c5ee436b91d204ec47043658f5a409c5f784b886c711a437441e79c9e04e47a8415d80a2315a026c017003610947184043879e00240f1800300861e840a981db07ca4a22021c04303c6000c0f3404382ba11e400486470982054c251804d1d3a077427f804286833e24748812d1f8d01d628a8511032213040b684bf00ea209205bc443003f02dc00f8bc0867f15fc5e7432985460ca219ec33f1a85043e06f8d0d02ca043a198cf4b1cb604a47854317a69e1512164c0f9258d0ace44a813b113909b6215837a83fb0a240e1916683f712ac25f41df86f6308415981db22f609fa0ecc351227a0df415e80e68367192422440eb81d60d020cec52d2655016e206805a8143008c05040ed8c1e03b20a7c26324e5046e96383b123ea0c22073c2eb253a1d2486790c908b205d47d640ab85a639fc0fd90ec815319642748ff90b19025630a8f08801b003427a861d0b86229c009c1870e59003627a800d0c52327c6e180130912061c61f4013801a13d408d8094801b003400480ab002602a419880e6823713d422d84610df102ae00980a90c9202ac23f8471023618042f9839c823711b42e4811a815702ac0ce811b08c2053a0cec4f50c02139c00484190e7d053e27a866908da046c0c390290b9102ae00980a909ea192405586010be6139c004845b073a10946cc9298815713d4334800d030e051c450401380260594009800901be148476c4025817245748ce401d911203e446c40138026003427a801d193e19a433586010b46139c2048463229205f406a837103ba2f3c29080250156019c2ae8f311ef604ac81940ab83ba2f3c99d8a1f22d61632012cc9f077d007606a8181001a0094157801d06d500960c080250556046c30084f5083a002400684e708c60cc403381dd062e2f3a012c4f5001a009405a40138906003427a801309ce05f430088a108da046c0a38ee2802713d4009841d001a19ac0ee8bcf08c6002419880250156033449e82ab066902ae00684f5002610740048331229214841364025816645040a38cc88027120c23385c908ce029423684f51b8600342ff80af0b4610249858cb7002600760a381b2802700340ee8bcf0012153c0ed91e709c1003600e84f5001a06bc05581a91a1223943348f99004a10942f98649200d003600e84f50156053c006866b06ca004c4b4400d829e02ac27a800d0146004e24081fc801b003400e8969071d003627a85df01ae003436c8012829f13d40a791250cd219ac15180d703bd) (ReplayFast.packedGroup 6 0xa5405a81d305390c8630983888637184c30b841684eb09d467f4315825a08c463d42f78bee17cc05981d28547185430986170c32106c65a429d8be617ec30982a1053a0a8c1a3866711ea16b46f4427598c604b469241df869a077a050c23d06920282037d22d00dd06c66d88e7f03ea2f3a0b0c52b013d02f605e8263057d05760e682d482a318a40388009131218a40388a230c5201c407b800d077a18b40d88bce821701c45b540f781ee042c6c140f782c203dc31485ff22322f1a07bc15d01ee09d40b081510c522f54314862d179e15e429382eb06fe23a493783ad109503de0b086290be60bdc07b8ba085ef05443a2827482c3058413ac6291445023e04792268493023c83e416182a20bac314862d179e042c2ff8b6b165a3a641d883b5178e0584253854f03b620aa0d8c2eb02c3475c5ea415d8c522daa0a8c62907d50526257815c821718a414c410384922cb2068c647021603a2047c36102c200340d781b1011e387433387af01a1023e0b081af21d601c40068361036205f4004860102a2005c047827509860b5c081814885af01c426b4275801a1de477c4161a1d601c40b0827502fa39720b0c17d06c2058433589d50e0d058627490eb00e2194c0b08147077a136c06b4275828e06e472041e797b223a43648bc6837306e426941cda21619a20c9c36110dd05d63d0816e829f38e41c740bb829e0c22022c045031202ec2ca86291cae1a5c7e740bb808a120c13c81890089017646281e6808b165430a81930b2a011402e822b21be17fc1d5405d882a43ba022c045080a01141fc804500ba11ec1ff83c680bb01142ca89f918360d3c31e832f098200242f1846112a618c424186150a72174405d85530a9637b40ed860b0a5e11ec267930d00ba48240e68275157613ac18a82d70daa05d407c82f685af002424182d700b20024184921f24550b5e3ab84ac84eb165430a92091cd9017624385950bc6017412b85bc80bb002402284cf0b2a306c1a7811112a602ec2a9847b261a178c19782750392118431884830a72174455d80850b9e36b414382d706362afc5b0819f06b20174208431b8b2a306c1a780bb0aa6178c022832f04ea133c4a9847b261a118455d80851b5a173c143800902220b5c24181c90c6214e42e8835900ba0004208885907e90b5e004811109060cbc02284c10c6214e42e8831505ae0d6489185870dc61b1c35f8685058a46746ee8e3501f225fa18acabf1bba2d8213acd43067a021205dc3ff008b16542f1846112a6120c2e890ef0d6a447c17290a3241608bc2ff8f4f14ae0fcc0e48abb010a28cc2e78b3b1b5a06ec14386310a720cdc02285870dc21b8c89786bf00ba02ec3778ec5025a38aa05dcecf1e723b4202ec5870dc61afc9b9805d1ca63954891915680bb1afc0b986ef017639f402e8e7a82eb3bcc746937320ad054e99388ff20c1039e0738bc10746054a073c31515a6039c5e88175176e078c3b38bce82eb039c5e892e30621030e94e874908b20d44175837b06fa433c86480c302ea09d2073c31515a628741a8800913060dec1be80c301cd054e47180091306054c50e431580120c4418a898321d6447c260832f003a2f3418d8bb70a322f2c2e286b310a245247c1431b8622002488f84cd16ca260c07c8305062b00244c182eb14390c461888bce82a70bac18192b90e8a076c5e08b6502a608345e7401d865e0072188c57b14390b0e0ee8bcf1446165418882c30762154c0ed800903ba433c4c44311856600240ee848316c207644bc88d9173a2b2459b852b0bfe027c53e808708f620ec0278d7a85870774241831506223bfc425808711d20b0c5ea4315801207744c443118b2a17fc998854c858714ac04f8a86856716543df41d983b60024549897880df01bc0ec40e780de039a002c06f00090a4603790ba84eb01bc7d6427180de0b0a133c06f220908fe5ab88c7047e29ca130cc2115010966356920684af061c0c48c9e837f184c323906881af2ecc06b81be84ab05f4913409f85da027a06bc00301ad06fe0df8bb0843300dc3e541bf8e4e18a48748acd0c524b845af862906ae2e9a06bc4f10c6d027604e826104c6361204ecd4504be352204cc38f18c101ce0bf89d48093452422a8459009208647ce404988a213a402480731f290126347845504b602647c68d071ef601247b985df0456401c90783ff0ca2153c2d0404984b6012204cc46301320274226825b09d215542b480d7005e0fe47b180690cfa44ec8b981bf05523dba0dfd1731a2e06fc7b740d78aca096c1fc8efd259a3b2406b8f7504be098c7b78d951eb9035e12d800f0546177c06b8b5903e1090e4ee8311115d08661fc8f9280e70fe47c5404980923db46ca800b1eb6098c763404984b6097c12e8ec71eb6012403942158ba208162aa80030b0907e6004898483d307a4202911e83d3473416988a283cf39c474a855f1d3d01664bf88ed00b106ce2cc91c28247117c09141a9a2962f1a0b2c08b16e1058644b86ea82bf0f5c2cd8553098a0f2427c825680df01bc038c003008618ea037c06f00e21ee40b2406f82c21d3c03886ff00de065c0af4183899607b2038c0710f1d059e07c8b6080e710f487c407183520594039806f00e2192c3248167192a060c655416795c21924325808b1a76059c12c80810166))))) (q (q (q (ReplayFast.packedGroup 6 0x386c22a83e0807317cc30985f90072116c230845f08e6139c3328e1500861d8470d40399c2a31ec012803b0072007c6de8d5d080e37f4060803100d219f489792751676382201cc03b18f600e4012801f07e636f46ae803d018201a433e867f227645fc9ab8d7d019e366c123867b012e38842c48e08819f007c32781cf0cae032c1429142812f007c6de8a51271e10b403f8cac807731ec01c8025003e193c2aa803b07e64d4c6de803d018201a433f86a308c609bc704801b072a025c24c84a9077610b42178cad019643e40c3878904fd025e30b8619253100ee01285550072101c00f8235198a0aac0118dbb0f2631bc0c0803a807f31d430985f908b6117c2378c7109ce010c3d1403998f600e401f8555003e17dc2f980cf07f20ffc2b98dfd0ea237cc6de82ad072e030467e867d0d0644bc36183e908aa386c37580971a79033e0128d5c807300946ae8c7b019e37f4018803f019e155400f85f70be604ac6de8de50ae61d44060828d00720ab403480e901aa19f470d912f058249d4704412b819e101a074c17b01d1049600f861900d204e405c8d21026e008466340cf804a033a08ec53d1739033e63d8e1526a60c6c6ae8031003e36f406080690cfe45fc23c864f2686126408e83e3019d04766ae801f1b7a185430b864f050a32b4131807f023a232a074c4550521037600f80c101720f8c9a18cc6807f17cc01f86690b8a009400f8c7b1b7a35746f28e1b1c420304018828d02f6116414840bd83aa01fa05cc01f018202e464b40a5803e08d201fc45f004a007c01f803d1be631ec6de8d5d0182029406a851f091610b4034867f22fe1a8c03f8cad0de238241cc83bb017a0fe43cf8dfc817b193c30c8e150952008424c40a5803e36f463d80251aba030401f803d1a7a01a434186c3046a025e00f8dbd1bca0de41469257017a366c65682a50196048a01ec17d18d600f462a403f87e6009400f8c7b1b7a35746f28dfd018200c401c86eb0a3e434c034842d088a19fc656917f00fd00e663d8031003e36f414686150c2e193c69e81730072113c7048441073e10e46568203012e126201ccc7b003e36f40608290804b00e401283f3007e009401c82210be617dc1f985730c2601c45e780510b8a11842e482af0cd20aa405283b1003e18543278c7b1b7a366c06e848b088a32b4140825f07b503761ff8e150a3e033e09c8d3c80a335cc7004039804a014401c803e80f715745e7403f807e0caa01cc039004a007c30a86130c2e0fe463a8db71bde030469586830d86033c66e8221048635e412d828b00f5033e30a86130c2e186420d813d0252343a01cc025019e31ac01c8c49025604d4626812518a100e600f8c5f0c2a184c30b861904422774121811118b2037412d8159051631340978c5102d6311401c8275138d033e00f86150c2e04c4074822113ba090c06e825b19f633d414580ce81d304e409b8131196a049465c40d9803e04dc66340cf819e1afc3378d2b02623412067c0c10c2601ee13a82be80a3009430b864f00a2126406f89dc80a301441fc8e15026e31ea028c0250c9e31ec6f98dfd00660e5c02884990252074a028c01f1b7a030430a86170c32088412181111afa277412d81591a4e036433f91f722fe366c03d8273195900fe2fb85f3265d00960128c631b8e033c6e983f31b9200fc2aa85572492375201fcdc707e6372400f8da30182185430b864f0c3203a4028839f1b960d7c94c803e81d3007c6d180c11b8e10e40c291b11b95033e00f8238805717cc30980e90b590096012801f0c2a193c30c8da318c6375414780330472374c0e385d31a56493433e825b225e083c9c9803f1b920fe409b8dce804b007c11c81c108c20ab4012802b044e1722015c3b10de2101c29080ce804b0ab40e381c1003e185430986170c9e1864115823104163654107802b1b46318c64d8d89007e097c0128159052f01c417142318762007c32782810d1a19e48308071080e155430384c11ba6007c30986170f261cb48ca83951b46318c6e48d2b0cfa1a0c89786cb07d2160c22a8511002908ae10e82278aaa007c6d18c631b92372c0198efa8383007c33d8238830b371c2228c9a82fb00cc0188d5281a72df45e340cf830a05f200fc6150c26185c30c80d3019e08941158231044e007c088841b197a330465c8c49006202fc096813900d20a8c66e867d1b7e44ec667829703820fe466a401f81a6033c1188227044a184c30b829d18a24524626812f18ea134c62c86150bee17cc30983f90906007c636429d81a6033c11382250c2a17dc2f986130c2e0a7468d914919da04c469b84d307f2120c697801f8ae6157400f8bce853b04b4099829d229232d214ec0d3019e04e409682270456184c30b8619253245246878cf109a6037c0b482dd190a11e4682853f1e221cfc685427586ee0efa113cd3d062a074e8a48d12819f034c06781d3030b061413a41d39ba617dc2f9822700ce0fec6e4855d0ae6039a067c6131ba6034c17b817d019e089c0338321179e0a740e943218006374a17bc0d302fa0bdc2fb85f3044e0ee49d4417d9a4a193c6318275026617d401f40d381a60c846e9817d0006074c19e83ef08c21d4219ec0d3064205f46e9800303a602cc82f832b8c2a184c05b429d8aba15646e4846b1ba9074e2fb85f31c72) (ReplayFast.packedGroup 6 0x10040024025800a130430b861919a6008403e8d2d025e3412000c01f197a331c1318000802b004400f8c830131004600285f70be6184c20283fb1ba6373c6e4801100ce15cc2ae934b179d00460028dd30802371c2028dcf0c2a184c30b82231a9a14fc0d44005800a0624012802d090e120c2de8278800b009430986171b2200940158015002200bc00f8e111b6e377c6fd80c1051a05ec22a8004805b007c9a88024802b009423a8487005e007c32785e30316026c0168d0f025a34da008c025003e193c2f18011055e061c82f4011804a00440158dde802300941f98011005637ba008c02f0022005470a81311a250056012847b0906007c30a86130c2e00546db80d302060ed40f18b6a802b00bc0198025002a05ec2f986690bf211ec24185d10c2a185c30c80c1051a34ac72682910d06096c22886cb042a05242318d5709ce14fc1e0401580563842008c025003e193c2f183f30906121c01785d1031600446dc8df11bc203041468d2b0d061b0c16286ef06ee487469c4011804a174401784870906007c32785e300760fcc23a85f30cd200446ec8da71a520304695817f214a1a0c0dd81ab0d860ddc14382c4802300942e8802f0072121c241801f0c9e178c01d811902f600f401980111b6e0304146924d00920a42008c025003e193c2f18483090e00e401785d10bf6184c30b80151a7a36f40bf807307be06ec90c8d9b01fa0ddc008874b1af900560178033004a007c32785e308f6120c24380390bf6184c30b80151a4205fc039801107be03640dd92191b0a359c07e83e30172319200ac03302f61744060828d1a560a4434186cb042a1854309861707be273c27780150b0d00f61f9801f0bf6184c30b8dab1bde34b40bf8073002206ec1ef92191b1e35c41bb80fd0e9500ee1f9803b027237ba01dc01f027236dc695818b0d0649b46ef4039804a00ac01286130c2e36446e7402f804a184c30b802d1b2231d2016c0250057184c30b84830531009600f8615004a00e4021802b005a317c09a8235005e43ec63e85d3178900be012801f007200ac0168c5f026a08d430a8613000630b42e980a518f900b602180390056101c012803d003e00b46db8d491b5614fc09286830d9608d4017801f1a9214fc22e86150c26185c327846304de034c6d9801b08f212147888c970d5609fc048402f8c2a185c2aa803a805b009400f8235005a0094015803d018200e403486830d96010c30a8617005e155487d82050ba635846fa853f0077452c2c1402f805a0094015803d00721854309861904ee2dec001802f0ba60a3c616924d03c200ea017c039004a184c30a8b7b0c3209dc016802b005e00ee4198d52806315e419f402f8072184c30a8b7b0c3209dc01680430056101c01780310cf637d2018c4a90c8100be012802b007a0304034867d161e07f435580a51b3d00b6012802b007a030401c80690d061b2c3618043080e356c6f7853f007600b401785d30cf6385a017c0e50d56365a016c55521f616042e98e168057010c0158b3b1c0a010c0158c75003e36dc0128d5b0062349c33e912f07e637ec01d803907363bec8a68555014a385a015c3f3003e00fc025802d1b7600bc01580bf01ba3482017c02507e6010c30a8617005a1c74025803f018200bc01888271b02185c30c8b4a805f03041f986170c323554413802f169632f2015c025007200ec015801f1b5e352401882111a9500b6025803f004a00e41f9803b0056007c30a86130c2e10b423c846f088a02e40168daf1a9200c46a591a10af2034a016c0b900fe3554645802d104d01fe0188d270cfe45fc03f8ca51df615542ab85c91961012e01f8025003e012c2168439088a355c6d980bd1951012e01f802500720fcc01d802b0086007c30a8617012e032c9aa8441009637dc6ab8db307ba00c469383950cfa44bc8a68e0d08c2122c0d681391a65025e30a86170e3a00fc012803907e600ec0158619012e04540bb8b3b0c9e007c14286130c2e18646ab8db31952336413182e2812f02e400f8159012e355c6d98ca919fa451c14940978c2a185c1cf8203012d00fe012803907e600ec01586150c2e00fc638839f088210e410180e9012f22ec0b6402b8bee17cc156856d005500fe04b801f18be010c1f9803f0256032c9aa8a57091602d40ac825b0a1a06b462885230346063c633412b804a315400f8c5f0c26185c3278285188a098c8d640e998aa007c62f8c4504c6193c14286150c2e1c743098619022a05dc1718c48812f0fcc636839b008600fc0128c55003e317c01d8039085a1114622807f0d1645848a6927518fa155415685c88087009400f864f0076010c04b8461055a03a4142827f019604ac0f8413598aa14fc635412b8be619a436990a081d300ec865803b012e0ab423085cb012e010c2f9861308c2009400f823b01d2032c5ac83be81d3027430980cf80e223a204ec01f013a325c645825d192502961568d1c812f0fe401d8025003e17dc2f9864f0ada2794012803907f200ec2f985f70ada010c332801f0c2a184c00190cb1c5216b404b402b8c26185400f864f054a085c13f80031c5200ac04bcdc11ac209746cf40438a36184c30b84d2807700940524039807231ec01283ff007a007c6de8d270cfa44bc30986170076146c269403b87f237f41ff8df3072e)) (q (ReplayFast.packedGroup 6 0x251c51689e0811300244a389e113c61314516881880ff30840ed848c80fb00244568947041a2b4495c89e0801b003400240018002034203dc00121a101ce000900680d700040e5406980020dca033c0010edd019600081fe80bf0004834405b800232ba02bc001211d0146000929480970004904404980021782023c00104f5010e000865080730004308402d9d7600e400480430852000c016805b098218d2021c479008e00e60048038805b166c01683cd096e1f440fd860b242100e6016847900922ef2016c479098a01c401c83cd008612fc01681b880730f3402184bf098200e401680050096045c5de404b83c60aea021c4c50086011e0f18174808704240778039150e19044c4403f800242e201dc0011d7900e6000870f08f201c49518597005a00e43b0803f098200ec3e8403f808600fc872884a807f30748cb8c1480774a8c01683cd0b3e12dc076800907e100e60388479001200b41e681b9096e1f440fd860f09360fc404481a0805b00041e68649221a42f48a484cb01de00b4214857700720024038862d007e051c1f8804b0c1a1aec7968047178e014401d898880a3052c02f87928097000401c8009079a42f4016803f028e0fc4886862d00e215dc21484cb2292125c324804b005235dc0208047178e01c402883bf0a0206dc7dd806507b101468c3805f04a500ee1df81b707b2078401d404b879a037c85e403f800200b401c862d0aee0f3485e84970c9200fc15a81010282336c01481d10ade170c3c9403f80e200b42148009079a42f4077909b0812011c1ce803e808f000428e803988f6012c0168429079a42f488684cb092e014401c909b037a10241e78047077e03340644047978e0dac00485d7007d00e61e690bd005a10a402580510072234c004821e80734434260816f079a42f40258051221a132c016842900ce0534004810d008e11bc01c806b046a086c2e590cb047603bc8a4805724320ba43f5405780e62f1c02b80691f4e0c3c7d040738f0e0b1a034c74d0a7e0d042e98f711f6a04b473c405780ae0daa033c1dd077e03340db8bc71f763e8c032c53f01b500e6028910d0996012c0168429079a42f4077846f001201941df80cd036e036c7dd8fa30a7e077401c4065829638e2028c6491d59012e0008649211e00b4214804b0006078c1d2404ba21a132c04383cd217a0424077804b150e382c511404b956219044e1402d805a1314028862f221a0024265847b0096021c7e6806500020f3485e8101056a443426584970c9211bc202814104f238e46eb8235083e074401440658b8a07741df820080970004324908e805b0004028862f00120f3485e864905960fc4032804b17e2167c868802d1a6a20441df823680970024033910d08f6016c260863900962f3a033c3cd0012057c85e4065801212cc85e4051879a01442cd90bd01be13aa028c0010a3a00240388bcf08f6012e0f3898880932624191884a80870be460c403f930a26b44dd8d6e807b262407a884a807723f445a86f50fcd00e600089ad120e30b46068afb25ee21843208ebd153900be79d8f231e7a3c6c3ca8f40805b112c20292aa8037006400d8536804b44e412e8920803f00040d7859f002a0594847808b15c2351c91a9134802317f48744005801225f40128005041a0042002c00912fa0094002911f099e2ea45af88c911ba0cbc0f44005959a00244be801f005e067c286802d119207848678c21140e001491d8a2e800b00143cc89cc803f00bc0cf80d723c200bc0cf802d004a48ec00f402f804a00e4017803b041a28a201dc02f0072035c012803b007a06342da403d804a2f7c5f08045245a2f9201dc0d7005e00e4012803b17be01145f28bf917c500ee2798024805f00e4012802f008a2ea2017c025005e1c0c06b803b16ee2dcc9168a06805f035c0178a2680771d1450b4039807200b40f0803b25720c2407c8a06807700b40f08025099a0b9430088291d6500e601681e1219e289a016c8dd0002001406b865306020ddc01c859f211e1c3c21082690c0a298c087836d005a102486286771b8a453c1148a8a8073009406b865306ee00e49b38077021d00e650b8baf00de035a019c34d084500be4dc874516c100b60028a8d08422612015c107030500960388bb08043078418b401f94520114517401580023aa2008ca170e8a2d7a002c00912fa285c516883e8003001400083fb0ea2007c32785e30022184c30b8065063e01441148dd51b46174c6e940118002007c32785e30002001430a85f70be6184c0088e151b9e08a42b780b68023001400a822f00210056000800507fa1d4430a8613016e374a008c00507fa100c00080150022388200ac001000a0ff43a8832a802300146fe8df31aba08a43ca8d7c80030014008822f000a101400093431c2a01c40088005002a00941148020804b005400880050bee17cc9b686150c2600ac05b401587f60012000c071002200140008229002a0fec010cd791c2a17dc2f986131bf615cc03d4015880a0012000c005003e184c30b864f0c320054142800102220f1414c91ad034e275404e40018c9e007c00a82850c26185c00091ac802b184c0388615005a00940178015074232f200ac4c10c26185c30c8111004200542918298805f001426086170c9e186424c802100fa34f40978d12805b) (q (ReplayFast.packedGroup 6 0x7a01cd0eb003d006e00f862921d2007c31482e5080a013400f80450c5200fc02c80831142338c14a801b007208d4232905e8073191c1ad80648037051400486470032006c17f835b0071016600f86290012020c17284c119c6120c1968405090e417c2de90d512d20aac11a81db00d201f492380588107095c00f40699082377403e403f8366007e03d800902e200fc067801f056601a2033c1e1006b0384181401f807e007c0a883cb00ce00d4034c1cb270601a201ac2e1090600242ca8697090e417c38282991b2200d40d5808d1a9e2e02033c03f019d007e01f80b5003e072c03382ed01061dac0654083816a019c00f803f0906020c084810d033e46aa033c009007e019a00fc0b5007e0134188852b00120acc0a8809f023e02f40d6801e813f0acc02683110a560024176809f0c4e036405082c281b30134188815102c1027e0a8809f0195028608a80a1094a17c205ac03f00120134188812501a6036417580b503960acc161883d01a100fe2cc803e81c30bb417580d2816b4ae406940698106034a033c11f024a02f4917812a809b1f642db806726e220bc033847b0d8a0d2490384e90c5a09642db84830012191c22f905f0d0e0aac13280e124ee0fec1f683630c1614d46f3823500ca083c026806902da06441be851502d5028605e85b50195019e3628771240d011e0af8141119a04da003c07b08f63a1c02382db0b3211d4243932520f6001c18981530496064c6a04007800e010a023c2db0e52120c743847b090e11d42dd80b50142011c0338035069200140d081bb0346425409b92e501f9028623d84830e5205cc05b83a3039614a41d181cb014200143cb813d0752042a050c4d502fe05640dd80e925ca02842c9405589d201540d0419b83360b62038c07126990476038811c839701c45e3403d80e200f20e3c07103b106c603881b0838301c411f404f80e2013a0dec071082506ee038837081c701c407141b980e2130a0dbc07108ad06b603889ba835701c417e41a980e21bf20d3c07126b9068e03883bc834301c43b0418f80e221220c6c0711389062e0389008830b01c414d418380e216b20c0c071236905fe03887a282fb01c4959417b80e21e2a0bcc07117b105de0388a2282eb01c4543417380e22ef20b8c071131105be0388a6c82d701c4579416580e22c320afc071164105260388a00828f01c4463414180e2259a09ec071165904ee0388abc827301c45ad413780e22cfa09ac071105904c60388856825f01c4438412d80e21f9a095c07112a904960388940823f01c4497411b80e225e208cc07113d9045e0388a12822b01c446c410f80e22462086c07111f9042603888b4820701c460c410180e228f207ec07116b903b60388ab081d301c45ee40e580e2297206ec0711749036e0388a7281b301c445440d780e22aba069c07113b103460388a7c819b01c44e140cb80e22272064c07114b103060388820817f01c443940bd80e2222205cc0710ff502de038884a813701c4406409380e220ea045c0711741020e03882eb0ed62f1a03dc07117a901de038800905c201dc1698083023a01ec4648bc6810701c448c89150b4e247203dc07105c2047403d85ad0a5a002408d807680f70b8400480f900ef01c44a489c280db05140024063892e0012029d0bd0009011e0038ec0805f139c002401f85e6024a003c0070c9a0b4c13f91110fc2007c1198649070a2d0200fc2d321fa0e3a003c01f045a08bc1c9838b1d72001c230809a803f31fc00f808105a6192403b86490c9600b404591e513262774031401f8c92192c12d8377070a07dc1c182211b7e05c4041808b04e61a4462d8d7f186634fc3bd86a7003e174403b827108a21a5200fcc5b0c8e0ddc360844d04cd000e1d181af05a644940018d990996014c0c781ef10b607b424291890f12008c01390bf02d20c32009d2a10169000e0d7800909060b4c0018681008e449411a82ab0025000e001840526b1000e036918d045208bc24182d3224a36fc197801f0cc6063c00384bb035e1004004807b0e5a0fec132802f2532356439f8145000a02dc001836f02762e4450191b3135d02de5e38bcf0b5a3c1c05b8faf1f3e04bc83840b780622d3c2078c3c805f06bc017407b835e0ff42b8862f00f600be05b8bc7179e16b4017803117b100be0178faf024e3e7a05bc00306de04ec01790f7172101ee03d8d588153065c07a843a814b051c002409d857209b2033c59900cd02665ac80cb16e1025e2da8a20808f011c5a84091894200e203ec09715ae11ec56a807d15a2025c56b8ab5013222b40048947013a039c35080a501222b6a052d2fb0366001204ec6a10e6627d204cc9e100fa2b4400492b9128d025e0448ab508f22b3c0448ab5005a2afc00488cd128d02263508089159e01f4568870309a2039c905821315b502260448adb00fa2b4400489470d42024690584cf0121022608f807d15a2022456a4091957e0ed416440898a52169c283800513c218943a2809880fb02243238091157e1a84272807c812327840048745128d02263508089156a00244a38ad515b6024440c80971b6218ac45689e105d6474453080871ff6278a04bc6a1008a2b5c56a8adb0b4e025c073409981522afa04bd2fb000a14ac311865909d2453c0a3840914c205e427340918012) (ReplayFast.packedGroup 6 0x102401784e90a22130404e80ef0c8205c2020c039001a04f4004801b00c610c41d88053096e03bc2608ddd0c8204aa01cc039001a14340048046807303dc044801b001a010c0a880f708560ce2006c00102f200e4020807b02e602540e5805f001a103c88a85a30b4a0c4498d920480bf04ec00d8009028205241a58338808300e4067804100f62c5400d4041801204ac00d8333035a41e408f4039801605ca00dc1750082092400d805f001a05d40208249001201dc0558001008600e4087812f019605940c280ba807301ec0ba8041049200e200dc07100be0034004807702ea02ac0008103021a038c00d816b01d648ea01cc077019e01f40ba805f001a02ac03b92f7007101c602f800d02ea02ac03b80010272051c09b80c7026901060ba805f0132018c00683bf011e0b7c0028041121a01c4017409982a201ec02f817500020264047836124c20b7c0e680051fa6082204cc00900ee05d402f800d0156006c04c80ff023102660ba805f001a02ac004804300ee00042da81b7052e0604091803880bf026405b80d909d2017c03d40d982ea0404188862d01b1040603d80f70b4a4e1c09e40f7800205e2065c00102ca06341c040c7a5ee04ea04cc043013201dc51680cb0152046204cc009001602644bf8a2d0201026603b800902e2066407a85b50132058a03bc175018e002403b404d80020132075c0ef00c6027425e84c1076210dc218815b081204c4445802e818f000c07b401b8012006a055c003010d007e002812700160024093801f05a6049c17d8003015603ac0da838e8157049c001834504fa031c8c8838e803f002400f8127000e05e200fc0ab00f6007c0ce81cb0a5206ec007401f80f6000c188801f0396167462e922307aa07d424840ab82e2000c055412780a2032600481710006049c03d80c902421b7a093c0bf025d03063a280dc817f02fc04d806f0181048e18085b525ee0602009c01301b904862f682e90bd20bac00780e482130bd49c69290820b4e0c0e540c9825e28b406440d98006021c09f80d90cd103fe04d8101037a026493940f3881e0702045c1770396022c95c804281c3000c1d9408b819e000e32580570005017e09e840f09b9000e001805f01160da406cc3670e59022e001805f06c20d2407081cb00f600240b8800104b60ccc052808b00fa05e40bd8177027a05cc1bd82bd219e103c1be9115038606542d4824480bf005402f807b01c202940e5823d011703646b7405f81c2072c03d852900060d1c052860300be479433385a3237604f202fc3470c0604fc0ae800380f600240b8808b06920294325810500be000c074807d02f210d4219813c81170414001808b0c96017c05280f302f203a403d85a701c2072c03e8493092a17bc0bb83bf06a239dc93c831d040e05c40e281e5219d03ce07081cb01e60d1c17481bb00f614a42f840f3814a192c02f80e1039608f403d8529002a0422045c121068e08f412580e10396192c082805f014a022c03d813f211a0c7407980fe811701ec24780dd10fe022a090c0a5020a000c325805f05ea05c4090848f01ba2afc045806f022d048607082f502e20d1417480a5039601ec2948303211a076c14180fd1b1a0522084c58f236e03fa082c0a500a205e401d80e901c2072c03d85a7020a1c8c09b410580f6141c09e40e18c963a72062c0df2521026606580790291020602e804280171b6c004800b00ef05dc2da8170807f00fc05e405d81c20c12026c5b50191010e0048170802f00240c54013819a03ec05f400b8012002c02686db0315002e0778b71001619d487e8080801703bc5b881af0006010c223930d018a4524005818713d60e0c950872c801703bc0018b71018a06bc8a4930d14ae38641c7832f044a0d6400585ff0a9e072c0098017024e396c29f8e50802f38fc29f8e48802703bc0998129066214fc7a1400b835e004c239935907f203bc166800b009a02642e5927706220174099812900ee3d4a009c1af0312004c22f814e802703bc0d790fd2292000c5b88013018a146c19d401381de3a3c021400b81de000c5b88ac10016005c00980491ac60202009c0ef16e2000c23f80c5261a11dc2449125030e004a07fc1390b4e03f2026c0ef2406013475280f7801200f206cc40f027902d6435807a815702fc51680e481471e6401a40a183d6094204fc0ef013b018c25c409182fa03a2046c063005d020e26a8156800b052c002407189fa0012035c14d000901a6324800480cb02ac0d84059808a071a026c00325b1010600080fe807f033403d812523a6047a01cc131025a2e4c2d283110c5a027409640318b3a48140e5801f862200c493f401b81c601c44bf400fa5be44cc88d40018002003c343905f06d20c2a007c00f009a1aac301801f020a0d1a007c00f04ae003c01c801b04aa0efc11c4039801e177c1b4866b014602bc091401f86d20624383401b801e120c202840106d2028c057801b024619a200dc601096e03da007c4830012417c05985bf0d0e0d9c30080f70cd6140c3cc8121059e0ac4007814d049e0104168400f8d0e17fc24180f71e5e014430085bf06ce0024158824f05e208d2000c01f037e016400f86290c8e00240268045003600fc0328001007208d4194800f0939019603584af06320bfc29b809080b339d400f403f8e4e)))) (q (q (ReplayFast.packedGroup 6 0x473c86f82790c02004459390d308b6118401780150106008c01240158006006c88f8405239a00740d7801121a626641c390df164e118430183f9068e1aac01040118006447c0f4801b21be18040d281af239e09e40088405239a002401d8aff00e600bc00a8082804b0874010401b87260b4c0018025028600348a491cd0062002425a89eb0036458c11b4025871a0e4c15080248063000c1c6839305421b6c01d80258006473c87f4021866a039a00ec01d0005007e00180090db625fc88f84c1252e1fbc19791cf03d2248c4c5887b130a021c8e989348037002400681d6802f059c4bf40118022000a00ac023063208da009cc9d0119003600184cf223d001e10680038006003427b8009000e01f4067801302e2000c006888f015202da009c015002605c200ac0170029004e0bc806f02ed00360048025001a022c0e58031019d003600f803300260d4c1aa8025039600d400b800d02f604f406780b7003600240b881e101e200841358303076e120c15b85ef05de024420584d8806b009406781cb0006018c2eb8042804b00d400f8033001200940b84035803e00cc003800d024e034c004832502e1006e00d801e80670034074401f800e01f200dc009000e003400d812f017e02e200dc197247602a44c34013800e01f422980b6801b004c00080090396001c03e817102ea05e400680cf054e01ea006c175001205c4006803d0c810036006800900fe05c2009c009001a03840bb8171007a16d2003c0030036002c009800702e603a47d58176800f001c0ba4013800e00240018063002601ec01f805d01de12f41d883d1039601048bb40138006018c01980ef097a0f0c1d8801f013e100c00986430396041c03d806d005245dc0ed82d3074d00ce0038080803f001c0048171016e03d402e400780f600240198171000e05e407480030376169c090865909d20244046806b003e10240ed9115060e072c0778b3903e500ce07480ab000e005c03d81bb000604f40bc85a7016e19642748091019e485c0464017805a000a003c0170026000c93d8e970396001c004803180ce05c200bc0e90006001c00b800900620b8403d803300aa06ec0e5803512fe04dc09881e100f219649a389a8806b19741a48e37071d00ce03d80310012005c0e58007027a05c40f0803301a6484c04d403380f6001c07491d302e900c60018009002e072c003817103c2028a00bc0031c0e004a003c007019d004e00b8007019e00cc01880170006001c000800b170e16540aa83270f762f9c0e4930d1466021423a8279111e1f04046809105ae004a019c0090016005c000831101d201ec0e5800300020d0c2d78659100e01540ba403188f6005e0018017003700b40064017801601ec188801700060244274808d0812453c074401781d2060c18883430cb1005600680e8802701ec77080f31de9000e02180030216006c05b80fb0071000e00a8033000605d4019807f006600d40ac807b0396005c2e8801306ee3c4c610811d0062057a01ac013002e019403d40338026002c019807b006a037408a91d3022d00d67898033815605d200bc01302f2001c00d8017015600d4019811501a230840ed81e102aa072a019c03501f200ca01ac009023e006c00b80ab001204940098179000e02f400080cd23a601ea019c00902f2006c019897f0236044c8dc84b100d235a402d81a7039500ce00d80170156017200bc009022200240c5801702f2006c269829919be016a00bc01b0066005c2698299031e3c3a019c01302f2001c498800902e200240098179000e006c0c581b905322054027401b8016004e0098033053e00d400d8013006606a432080d7009a032201ac013003600cc097829f021e02a40b24033801205c400a8032804b0d3419c401b802605e4012833301c2006c019c04300660304072403380f601f45fc8176804b00cc36a80250672010a019c01500850096021801301ae00540b780d300de03b2009c00902e200d4009803318420bb400080e9004a033a009c013008e05d2009c01302164b2405b403380260b240008127006a00cc0684035801204ac55f82c9002701f41d880090026011c01a80d1023600cc02981148067000401980dc80a70344082859500b2154a01ac0430002004c02380350b3211ec02983b50746072a029c0fd03be036a01ac013006a011c029848304c1014e1d881db1702072c020c1e1019d00d6067850d01560ec401a81db03c22e040e540138026014c24183b1019e002402b8171008202da02bc00912fe04c408688ab12ae072c0ed8b8080a7004c0048115012602a408d40138002049c0ba800902e21904000800902e216640ef8012808f192c6b4808a808303ec0cd40158082002c0048053031600340238015016e01f421f80ce808f0024029818b008e190406840538216003432380570766011e78981748083042c07c803985322052018c31d0baa1764120853f008d0036004800d021605c43a28176801b003405b800902e228b40bb400d801a04f40048171000205e401c83770c8e05643df80411d3a072c03d852902ee16d486780ef00ea13a401885a30baa17642c7853f0512011e53584368083006c0048171019e2c5403d40398082003409e80390036010c32080ef00fa377426084bf076202d2020c00d0072006c00480630082) (q (ReplayFast.packedGroup 4 0x94291800906c900160238039006612dc1e184b9204e00f4002802f002602c400582190189004e01c8033096e0f0c25c9027007a00b40038005005e037c01480130ea6122c94880410031004e0198039204e12e406f8005005e1e6494880af002604245f74013805e014432590cb1b26012411a4005800a0234017804d0c96004c039801d00121064212401d80722cec25e4005802600bc002801d0a110136052802e807318040198038805f007401b8033005e11f40268337008f00cc2008046806f00cc01b4047808e12da025c04b0b5e287a025c04b0b5e07e2025c325002900de01b84b9008f180401c403781aa011a013c7451431007e4668a048033009c00c801f009600dc24085a080071d9c0014053a5c6000a022c0450005002e00580ac809f002c173404d80161b52023c00b00c1010e7fd80028083002c3e9403f8e06000a01ed20b000500ee399800280730b9400140358c52000a019c4cf000500c60058abe805f002c1b64025899a000a011c6b5000500861a88922803f137c1268346802702c405380b308be004a00ec7270005006e8f08922802b002c03e40118efe000a006cb6900022db2005c003065e000c00f911f0982283c00680111062000c006800b16c2447c26092968023000c00d81a5035e007488f91cd07f2) (ReplayFast.packedGroup 3 0x1c00780f900062db4002800f000e03e45b48005001e001c07c803100162fe40028b66800f0024003800f80062614007898b10ee446c4c3400f9316008400a4007812e004400385b5143e3c4c18289cb0bda0ba42f4800e802316d4005c0051409001e2da8a25000700f426080070006002c00288150061002e00280530016009c5b04003802a0024029800312fd001e00280530012001c00b400b806a31ca003c0030029001601d80050016001c00280370906010c301802510b6148c017818905aa013a005c02d002205a43a34007800a120c0168007004a00e425b8401005e002c951802b01421682005c037000a))) (q (ReplayFast.packedGroup 2 0x32008c00516c1001e00180070002003c00980150022120c4668bbe802700140018007000200c40088b6c800f004c0038a1a8027000c0078013000a007c2418b608027004c23d8002802727cc1da82c9001d0046025929c801f000c000800f131600544bf819f0035003e2418002800f0114001c009000a) (q (ReplayFast.packedGroup 1 0x240078007007e008c2608a0f002100060038003000200fc0028bbe801b0024466800e800b002400780030ba22334002400781ce00240034005800a) (ReplayFast.packedGroup 0 0x18009002a000400780070aaa030c0054003801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34279 : (runProg 6 (evenMask 217) (s34279,get4 s34279 0) p34279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34279 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4957 u43 43) u91 91) u107 107),Z7622,(R u1 Z5 1)⟩,⟨(R u84 Z906 84),(R Z5462 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5835,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u121 Z2956 121),Z6650,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z272,Z5202,Z272,Z272⟩,⟨(R Z1126 u94 94),(R (R Z5552 u43 43) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2071 104),Z6030,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3353,(R Z6839 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z473,Z5298,Z473,Z473⟩,⟨Z1288,Z5644,Z1288,Z1288⟩,⟨(R Z2448 u107 107),(R Z6196 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z4211,(R Z7051 u116 116),Z4211,Z4211⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5384 u43 43) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5770 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6446,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨(R (R Z4598 u43 43) u107 107),(R (R Z7255 u28 28) u116 116),(R (R Z4598 u43 43) u107 107),(R (R Z4598 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4989,(R (R Z7695 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1908,Z5854,Z1908,Z1908⟩,⟨(R u57 Z3022 57),(R Z6710 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),Z5222,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5577 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),Z6068,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3488,Z6884,Z3488,Z3488⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5317 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1358,Z5715,Z1358,Z1358⟩,⟨(R u104 Z2498 104),Z6306,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R Z4327 u91 91),Z7104,(R Z4327 u91 91),(R Z4327 u91 91)⟩⟩,⟨⟨Z778,Z5400,Z778,Z778⟩,⟨(R u65 Z1694 65),Z5786,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2821 u117 117),Z6492,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4658 u117 117),Z7400,(R Z4658 u117 117),(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5022 u43 43) u107 107),(R (R Z7766 u28 28) u116 116),(R u65 Z63 65)⟩,⟨Z1038,(R Z5494 u91 91),Z1038,Z1038⟩,⟨Z1957,(R Z5871 u117 117),Z1957,Z1957⟩,⟨(R (R Z3119 u116 116) u128 128),Z6751,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z5263,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),Z5609,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2242,Z6118,Z2242,Z2242⟩,⟨Z3548,Z6903,Z3548,Z3548⟩⟩,⟨⟨(R u77 Z629 77),Z5338,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u77 Z1485 77),Z5737,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6348,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4430,(R Z7172 u116 116),Z4430,Z4430⟩⟩,⟨⟨(R u1 Z814 1),Z5416,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1739 100),(R (R Z5802 u43 43) u107 107),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2868,Z6530,Z2868,Z2868⟩,⟨Z4706,(R (R Z7451 u28 28) u116 116),Z4706,Z4706⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5045,(R Z7821 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z5512 u43 43) u107 107),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5988,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3256,(R Z6791 u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5279 u43 43) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1226 84),Z5627,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u77 Z2334 77),Z6158,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3793,Z6979,Z3793,Z3793⟩⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5368,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1583,(R (R Z5754 u43 43) u107 107),Z1583,Z1583⟩,⟨Z2652,Z6398,Z2652,Z2652⟩,⟨Z4551,Z7220,Z4551,Z4551⟩⟩,⟨⟨Z882,(R (R (R Z5434 u43 43) u91 91) u107 107),Z882,Z882⟩,⟨(R (R Z1787 u36 36) u43 43),Z5818,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u104 Z2920 104),Z6590,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨Z4932,(R (R Z7529 u28 28) u116 116),Z4932,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4962 u91 91) u117 117),Z7631,(R u1 Z12 1)⟩,⟨Z910,(R Z5466 u91 91),Z910,Z910⟩,⟨Z1871,(R Z5839 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2960 121),(R Z6666 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z292,Z5206,Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R Z5558 u43 43) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2076 104),Z6044,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3373,(R (R Z6846 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z485,Z5302,Z485,Z485⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5648 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2452 u107 107),Z6208,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z4245,Z7073,Z4245,Z4245⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R Z5388 u43 43) u107 107),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1649,Z5774,Z1649,Z1649⟩,⟨Z2735,(R Z6454 u28 28),Z2735,Z2735⟩,⟨(R (R Z4610 u43 43) u107 107),Z7271,(R (R Z4610 u43 43) u107 107),(R (R Z4610 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5007,(R Z7734 u28 28),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1004 84),(R Z5482 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5858 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z3045 121),Z6719,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z327 71),Z5233,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5581 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6078,Z2151,Z2151⟩,⟨Z3500,Z6889,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z548 12),(R Z5322 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u84 Z1431 84),(R (R Z5719 u43 43) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2512 57),Z6314,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4346 u91 91),Z7114,(R Z4346 u91 91),(R Z4346 u91 91)⟩⟩,⟨⟨Z794,(R Z5404 u117 117),Z794,Z794⟩,⟨(R u65 Z1701 65),(R (R Z5790 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2828,Z6500,Z2828,Z2828⟩,⟨Z4674,(R Z7413 u28 28),Z4674,Z4674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5026 u43 43) u107 107),Z7775,(R u65 Z67 65)⟩,⟨Z1050,(R Z5498 u91 91),Z1050,Z1050⟩,⟨Z1969,Z5958,Z1969,Z1969⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6756,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z5267,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,Z5615,Z1210,Z1210⟩,⟨(R u12 Z2261 12),Z6128,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3632,Z6913,Z3632,Z3632⟩⟩,⟨⟨(R u77 Z637 77),Z5344,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1553,Z5741,Z1553,Z1553⟩,⟨Z2605,Z6358,Z2605,Z2605⟩,⟨Z4450,Z7193,Z4450,Z4450⟩⟩,⟨⟨(R u65 Z843 65),(R Z5421 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R (R Z5806 u43 43) u107 107),Z1744,Z1744⟩,⟨(R Z2874 u117 117),(R Z6542 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4718 u117 117),Z7470,(R Z4718 u117 117),(R Z4718 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5049,Z7831,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5516,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),Z5996,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3260 u128 128),(R Z6808 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5283 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z5631,Z1235,Z1235⟩,⟨Z2401,Z6166,Z2401,Z2401⟩,⟨Z3823,(R Z6992 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u77 Z683 77),Z5372,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1595,(R (R Z5758 u43 43) u107 107),Z1595,Z1595⟩,⟨Z2658,Z6408,Z2658,Z2658⟩,⟨Z4561,Z7227,Z4561,Z4561⟩⟩,⟨⟨(R Z887 u20 20),(R Z5438 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1791 u43 43),Z5822,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2941 57),Z6598,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4937 u91 91),(R Z7588 u28 28),(R Z4937 u91 91),(R Z4937 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4975 u117 117),(R Z7648 u28 28),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R Z5470 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1883,Z5845,Z1883,Z1883⟩,⟨(R u121 Z2964 121),Z6690,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z296 u69 69),(R Z5214 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1141 7),Z5566,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z6052,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3384,Z6862,Z3384,Z3384⟩⟩,⟨⟨(R Z489 u76 76),Z5306,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1328,Z5652,Z1328,Z1328⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6224,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4274,Z7079,Z4274,Z4274⟩⟩,⟨⟨Z758,Z5392,Z758,Z758⟩,⟨(R Z1657 u128 128),Z5778,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6464,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4618 u43 43) u107 107),(R Z7276 u116 116),(R (R Z4618 u43 43) u107 107),(R (R Z4618 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5012 u43 43) u107 107),(R Z7740 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),(R Z5486 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z5862,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3071,Z6737,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),Z5240,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1177,Z5586,Z1177,Z1177⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6098,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3506,Z6893,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z555 12),(R Z5326 u91 91),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5727,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u121 Z2542 121),Z6324,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4367 u91 91),(R Z7130 u28 28),(R Z4367 u91 91),(R Z4367 u91 91)⟩⟩,⟨⟨Z804,(R Z5408 u117 117),Z804,Z804⟩,⟨Z1712,(R (R Z5794 u43 43) u107 107),Z1712,Z1712⟩,⟨Z2839,Z6508,Z2839,Z2839⟩,⟨Z4683,(R Z7424 u28 28),Z4683,Z4683⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5037,Z7781,(R u65 Z71 65)⟩,⟨(R Z1070 u69 69),(R Z5502 u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),Z5970,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6779,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5271,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1217,(R (R Z5619 u43 43) u107 107),Z1217,Z1217⟩,⟨(R u100 Z2285 100),Z6136,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3644,Z6940,Z3644,Z3644⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z5348 u117 117),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1560,Z5745,Z1560,Z1560⟩,⟨Z2611,Z6368,Z2611,Z2611⟩,⟨Z4467,(R Z7200 u116 116),Z4467,Z4467⟩⟩,⟨⟨(R u65 Z851 65),(R Z5425 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1752 100),(R (R Z5810 u43 43) u107 107),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2878,(R Z6560 u28 28),Z2878,Z2878⟩,⟨Z4729,(R Z7484 u116 116),Z4729,Z4729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5054,(R Z7851 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1106,Z5537,Z1106,Z1106⟩,⟨(R u104 Z2058 104),Z6006,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3319,(R Z6816 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z446,Z5289,Z446,Z446⟩,⟨(R u57 Z1245 57),Z5635,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2411,Z6178,Z2411,Z2411⟩,⟨Z3868,Z7002,Z3868,Z3868⟩⟩,⟨⟨(R u7 Z710 7),Z5376,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1603,Z5762,Z1603,Z1603⟩,⟨(R Z2662 u116 116),Z6418,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4574 u117 117),Z7240,(R Z4574 u117 117),(R Z4574 u117 117)⟩⟩,⟨⟨Z895,(R Z5454 u91 91),Z895,Z895⟩,⟨(R Z1817 u107 107),Z5826,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6618,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨Z4945,(R Z7593 u28 28),Z4945,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4982 u43 43) u107 107),Z7657,(R u65 Z22 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1897,Z5850,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6700,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5218 u91 91) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5573 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6060,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3425,Z6878,Z3425,Z3425⟩⟩,⟨⟨Z493,Z5310,Z493,Z493⟩,⟨(R Z1339 u94 94),Z5711,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6296,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4307,(R Z7085 u28 28),Z4307,Z4307⟩⟩,⟨⟨(R u12 Z771 12),Z5396,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u1 Z1666 1),Z5782,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2813 126),Z6484,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4641,Z7287,Z4641,Z4641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5018,(R Z7753 u28 28),(R u1 Z42 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5490 u91 91) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1951 104),Z5867,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6745,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z335 7),Z5258,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,Z5601,Z1197,Z1197⟩,⟨(R Z2185 u110 110),Z6110,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3524,Z6898,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z564 12),Z5334,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z5732,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2560,Z6338,Z2560,Z2560⟩,⟨Z4399,Z7141,Z4399,Z4399⟩⟩,⟨⟨Z808,(R Z5412 u117 117),Z808,Z808⟩,⟨Z1732,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1732,Z1732⟩,⟨Z2857,Z6522,Z2857,Z2857⟩,⟨Z4691,(R Z7444 u28 28),Z4691,Z4691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5041,Z7795,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5506 u91 91),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u7 Z1997 7),Z5978,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z6784,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z387,Z5275,Z387,Z387⟩,⟨Z1222,(R (R Z5623 u43 43) u107 107),Z1222,Z1222⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6146,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3651,(R Z6957 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z652,Z5363,Z652,Z652⟩,⟨Z1571,(R Z5749 u117 117),Z1571,Z1571⟩,⟨Z2620,Z6380,Z2620,Z2620⟩,⟨(R Z4539 u117 117),(R Z7205 u28 28),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩,⟨⟨Z859,(R Z5429 u91 91),Z859,Z859⟩,⟨Z1757,(R (R Z5814 u43 43) u107 107),Z1757,Z1757⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6570,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨Z4926,Z7518,Z4926,Z4926⟩⟩⟩,⟨⟨⟨Z267,Z5198,Z267,Z267⟩,⟨Z1118,(R Z5547 u117 117),Z1118,Z1118⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6020,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z3326,Z6831,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z456 12),Z5293,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1271 121),Z5640,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2435,Z6188,Z2435,Z2435⟩,⟨(R (R Z4086 u43 43) u107 107),Z7042,(R (R Z4086 u43 43) u107 107),(R (R Z4086 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z723 7),Z5380,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z5766,Z1614,Z1614⟩,⟨Z2667,Z6434,Z2667,Z2667⟩,⟨Z4586,(R Z7249 u28 28),Z4586,Z4586⟩⟩,⟨⟨(R u84 Z902 84),(R Z5458 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5831,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u121 Z2952 121),Z6632,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4949,Z7601,Z4949,Z4949⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4959 u91 91),Z7627,(R u1 Z6 1)⟩,⟨Z907,(R Z5463 u91 91),Z907,Z907⟩,⟨(R u100 Z1859 100),Z5836,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2957 121),Z6652,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,Z5203,Z287,Z287⟩,⟨(R Z1127 u94 94),(R (R Z5553 u43 43) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6032,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3357,(R Z6840 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z476,(R Z5299 u117 117),Z476,Z476⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5645,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2449 u107 107),Z6200,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z4226,Z7069,Z4226,Z4226⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5385 u43 43) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1637,Z5771,Z1637,Z1637⟩,⟨(R (R Z2690 u20 20) u36 36),Z6448,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨(R (R Z4602 u43 43) u107 107),(R Z7256 u28 28),(R (R Z4602 u43 43) u107 107),(R (R Z4602 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4990,Z7701,(R u65 Z31 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5479 u43 43) u91 91) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1919 u69 69),Z5855,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z3029 57),Z6713,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5226 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z5578,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6072,Z2136,Z2136⟩,⟨Z3489,Z6886,Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z5318 u43 43) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5716,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6308,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R Z4330 u91 91),(R Z7105 u116 116),(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩,⟨⟨Z782,Z5401,Z782,Z782⟩,⟨(R u65 Z1695 65),Z5787,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,(R Z6494 u28 28),Z2825,Z2825⟩,⟨Z4662,(R Z7401 u28 28),Z4662,Z4662⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5023 u43 43) u107 107),(R (R Z7768 u28 28) u116 116),(R u65 Z64 65)⟩,⟨Z1041,(R (R Z5495 u91 91) u117 117),Z1041,Z1041⟩,⟨(R u104 Z1962 104),Z5872,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3120 u128 128),Z6753,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5264 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1206,Z5611,Z1206,Z1206⟩,⟨Z2254,Z6120,Z2254,Z2254⟩,⟨Z3550,Z6905,Z3550,Z3550⟩⟩,⟨⟨(R u77 Z631 77),Z5341,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R u77 Z1487 77),Z5738,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6352,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4434 u43 43) u107 107),Z7188,(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z817 1),Z5417,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1740 100),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2869,Z6532,Z2869,Z2869⟩,⟨(R Z4710 u117 117),Z7457,(R Z4710 u117 117),(R Z4710 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5046,Z7822,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,Z5513,Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z5990 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3257,Z6794,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5280 u43 43) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),(R Z5628 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u77 Z2336 77),Z6160,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3795,(R Z6980 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5369 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1588,(R (R Z5755 u43 43) u107 107),Z1588,Z1588⟩,⟨Z2655,Z6400,Z2655,Z2655⟩,⟨(R (R Z4554 u43 43) u107 107),Z7223,(R (R Z4554 u43 43) u107 107),(R (R Z4554 u43 43) u107 107)⟩⟩,⟨⟨Z883,(R Z5435 u91 91),Z883,Z883⟩,⟨(R Z1788 u36 36),(R Z5819 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6592,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4933 u117 117),Z7531,(R Z4933 u117 117),(R Z4933 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4963 u91 91),Z7639,(R u1 Z13 1)⟩,⟨Z915,(R Z5467 u91 91),Z915,Z915⟩,⟨Z1873,Z5840,Z1873,Z1873⟩,⟨(R u121 Z2961 121),(R Z6668 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z293,(R Z5211 u91 91),Z293,Z293⟩,⟨(R u7 Z1135 7),Z5561,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2080 104),Z6046,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3375,Z6852,Z3375,Z3375⟩⟩,⟨⟨Z486,(R Z5303 u117 117),Z486,Z486⟩,⟨Z1316,(R Z5649 u117 117),Z1316,Z1316⟩,⟨(R Z2453 u107 107),Z6210,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z4246,Z7074,Z4246,Z4246⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5389 u43 43) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5775 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2738,(R Z6456 u28 28),Z2738,Z2738⟩,⟨(R (R Z4613 u43 43) u107 107),Z7272,(R (R Z4613 u43 43) u107 107),(R (R Z4613 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z35,(R Z5008 u117 117),(R Z7737 u28 28),Z35⟩,⟨(R u84 Z1007 84),(R Z5483 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5859 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z3046 121),Z6720,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z328 71),Z5237,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5582 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6080,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3501,Z6890,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5323 u91 91) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1433,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1433,Z1433⟩,⟨(R u57 Z2518 57),Z6316,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4358 u91 91),(R Z7118 u28 28),(R Z4358 u91 91),(R Z4358 u91 91)⟩⟩,⟨⟨Z798,Z5405,Z798,Z798⟩,⟨(R u65 Z1703 65),(R (R Z5791 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2829,Z6502,Z2829,Z2829⟩,⟨(R Z4678 u117 117),Z7419,(R Z4678 u117 117),(R Z4678 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5027 u43 43) u107 107),Z7776,(R u65 Z68 65)⟩,⟨Z1051,(R (R Z5499 u91 91) u117 117),Z1051,Z1051⟩,⟨(R Z1975 u110 110),Z5960,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6760,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5268 u43 43) u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1212,Z5616,Z1212,Z1212⟩,⟨(R u100 Z2279 100),(R Z6130 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3633,Z6932,Z3633,Z3633⟩⟩,⟨⟨(R u77 Z641 77),Z5345,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1554,Z5742,Z1554,Z1554⟩,⟨(R Z2607 u116 116),Z6360,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4453 u117 117),Z7194,(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5422 u43 43) u91 91) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1746,Z1746⟩,⟨(R Z2875 u117 117),(R Z6546 u28 28),(R Z2875 u117 117),(R Z2875 u117 117)⟩,⟨Z4722,(R Z7472 u116 116),Z4722,Z4722⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5051 u117 117),(R Z7842 u116 116),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5517 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),Z5998,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3261 u128 128),Z6811,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z5284 u43 43) u107 107),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1239 57),Z5632,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2404,Z6168,Z2404,Z2404⟩,⟨Z3824,(R Z6997 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z689,(R (R Z5373 u43 43) u107 107),Z689,Z689⟩,⟨(R Z1600 u91 91),(R (R Z5759 u43 43) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2659,(R Z6410 u28 28),Z2659,Z2659⟩,⟨Z4562,(R Z7228 u28 28),Z4562,Z4562⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5439 u91 91) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1792 100),Z5823,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2945 57),Z6600,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4941,(R Z7589 u28 28),Z4941,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4976,(R (R Z7650 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z5471 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1885,Z5846,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6692,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z297 u69 69),(R Z5215 u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1143 7),(R Z5568 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),Z6054,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3385,Z6865,Z3385,Z3385⟩⟩,⟨⟨(R Z490 u76 76),(R Z5307 u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1336 u94 94),(R (R Z5708 u43 43) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6226 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R (R Z4278 u43 43) u107 107),(R Z7080 u116 116),(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩,⟨⟨(R u12 Z764 12),(R Z5393 u117 117),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5779 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6468,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4622,Z7277,Z4622,Z4622⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5015,(R Z7750 u28 28),(R u1 Z39 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5487 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z5863 u117 117),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3079,(R Z6738 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u71 Z332 71),(R Z5243 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,Z5598,Z1182,Z1182⟩,⟨Z2166,Z6100,Z2166,Z2166⟩,⟨Z3517,Z6894,Z3517,Z3517⟩⟩,⟨⟨(R u12 Z557 12),Z5330,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1447,(R Z5728 u117 117),Z1447,Z1447⟩,⟨(R u121 Z2547 121),Z6326,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4371,(R Z7133 u28 28),Z4371,Z4371⟩⟩,⟨⟨(R Z805 u76 76),Z5409,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1720,(R (R Z5795 u43 43) u107 107),Z1720,Z1720⟩,⟨Z2840,Z6510,Z2840,Z2840⟩,⟨Z4686,Z7425,Z4686,Z4686⟩⟩⟩,⟨⟨⟨Z87,(R Z5038 u117 117),(R Z7792 u116 116),Z87⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5503 u91 91) u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1993 7),Z5972,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,Z6781,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z368 71),Z5272,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),(R (R Z5620 u43 43) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6138,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3645,Z6942,Z3645,Z3645⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5349,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1562,Z5746,Z1562,Z1562⟩,⟨(R Z2612 u116 116),Z6370,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4526,Z7201,Z4526,Z4526⟩⟩,⟨⟨(R u65 Z853 65),(R Z5426 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1753 100),(R (R (R Z5811 u43 43) u107 107) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2885,(R (R Z6562 u28 28) u116 116),Z2885,Z2885⟩,⟨Z4730,(R Z7488 u116 116),Z4730,Z4730⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5056,(R Z7852 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5540,Z1108,Z1108⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6008,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z3322,Z6817,Z3322,Z3322⟩⟩,⟨⟨Z450,Z5290,Z450,Z450⟩,⟨(R u57 Z1248 57),Z5636,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2429,Z6180,Z2429,Z2429⟩,⟨Z4058,Z7006,Z4058,Z4058⟩⟩,⟨⟨(R u7 Z713 7),Z5377,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1604 u91 91),Z5763,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2663 u116 116),Z6422,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4579,Z7241,Z4579,Z4579⟩⟩,⟨⟨Z897,(R (R (R Z5455 u43 43) u91 91) u107 107),Z897,Z897⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5827,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u121 Z2949 121),(R Z6622 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4946,(R Z7594 u28 28),Z4946,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4985,Z7659,(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1898,Z5851,Z1898,Z1898⟩,⟨Z3018,(R Z6702 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),(R Z5219 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5574,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z6062 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3427,(R Z6879 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z496 12),Z5311,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1340 u94 94),Z5712,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u104 Z2485 104),Z6298,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨(R Z4318 u91 91),(R Z7093 u116 116),(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩,⟨⟨Z774,Z5397,Z774,Z774⟩,⟨(R u1 Z1672 1),(R Z5783 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2815 126),(R Z6486 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4642,(R Z7288 u116 116),Z4642,Z4642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5019,(R Z7763 u28 28),(R u1 Z43 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5491 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1953 104),Z5868,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6746 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5259 u43 43) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1198,Z5602,Z1198,Z1198⟩,⟨Z2186,Z6112,Z2186,Z2186⟩,⟨Z3545,(R Z6899 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5335,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R Z5734 u117 117),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2563,Z6340,Z2563,Z2563⟩,⟨(R Z4406 u117 117),(R Z7150 u116 116),(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩,⟨⟨(R Z809 u76 76),(R Z5413 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1734 u36 36),(R (R Z5799 u43 43) u107 107),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2858,Z6524,Z2858,Z2858⟩,⟨(R Z4694 u117 117),(R Z7445 u28 28),(R Z4694 u117 117),(R Z4694 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5042,(R Z7796 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5507 u91 91),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5980,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6785,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z389 1),Z5276,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,(R (R Z5624 u43 43) u107 107),Z1223,Z1223⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6148,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3661,(R Z6961 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z663,(R (R Z5364 u43 43) u107 107),Z663,Z663⟩,⟨Z1579,Z5750,Z1579,Z1579⟩,⟨Z2621,Z6386,Z2621,Z2621⟩,⟨Z4543,Z7208,Z4543,Z4543⟩⟩,⟨⟨Z864,(R Z5430 u91 91),Z864,Z864⟩,⟨Z1758,(R (R Z5815 u43 43) u107 107),Z1758,Z1758⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6576,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨Z4927,(R Z7520 u116 116),Z4927,Z4927⟩⟩⟩,⟨⟨⟨Z268,(R (R Z5199 u43 43) u107 107),Z268,Z268⟩,⟨Z1121,Z5548,Z1121,Z1121⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6022 u116 116),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z3327,Z6832,Z3327,Z3327⟩⟩,⟨⟨Z459,(R Z5294 u117 117),Z459,Z459⟩,⟨(R u121 Z1279 121),Z5641,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2437,Z6190,Z2437,Z2437⟩,⟨Z4098,(R Z7043 u28 28),Z4098,Z4098⟩⟩,⟨⟨(R u7 Z725 7),Z5381,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5767,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2668,Z6440,Z2668,Z2668⟩,⟨(R (R Z4590 u43 43) u107 107),(R Z7250 u28 28),(R (R Z4590 u43 43) u107 107),(R (R Z4590 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z903 84),(R Z5459 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5832 u117 117),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 Z2953 121),Z6638,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4950,Z7612,Z4950,Z4950⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4960 u91 91),(R Z7628 u116 116),(R u1 Z7 1)⟩,⟨Z908,(R (R (R Z5464 u43 43) u91 91) u107 107),Z908,Z908⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5837,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u121 Z2958 121),Z6658,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z290,(R Z5204 u117 117),Z290,Z290⟩,⟨(R Z1128 u94 94),(R (R Z5556 u43 43) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6034,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3359,(R Z6841 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z483,Z5300,Z483,Z483⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5646,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2450 u107 107),Z6202,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z4231,Z7071,Z4231,Z4231⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1638,Z5772,Z1638,Z1638⟩,⟨(R (R Z2691 u20 20) u36 36),Z6450,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨(R (R Z4603 u43 43) u107 107),Z7261,(R (R Z4603 u43 43) u107 107),(R (R Z4603 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5003 u43 43) u107 107),Z7727,(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z5480 u43 43) u91 91) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5856,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z3031 57),Z6716,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),Z5230,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5579,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2140,Z6074,Z2140,Z2140⟩,⟨Z3491,Z6887,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5320 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5717 u43 43) u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2507,(R Z6310 u28 28),Z2507,Z2507⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),Z7107,(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩,⟨⟨Z787,Z5402,Z787,Z787⟩,⟨(R u65 Z1698 65),Z5788,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2826,(R Z6496 u28 28),Z2826,Z2826⟩,⟨Z4666,Z7407,Z4666,Z4666⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5024 u43 43) u107 107),Z7772,(R u65 Z65 65)⟩,⟨Z1044,(R Z5496 u91 91),Z1044,Z1044⟩,⟨(R u104 Z1963 104),Z5954,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6754 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z5265,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u20 20),Z5612,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u12 Z2255 12),Z6124,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3609,Z6906,Z3609,Z3609⟩⟩,⟨⟨(R u77 Z632 77),Z5342,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u77 Z1490 77),(R Z5739 u117 117),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6354,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4437,Z7191,Z4437,Z4437⟩⟩,⟨⟨(R u1 Z823 1),(R Z5418 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1741 100),(R (R Z5804 u43 43) u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2872 u117 117),(R Z6536 u28 28),(R Z2872 u117 117),(R Z2872 u117 117)⟩,⟨(R Z4714 u117 117),Z7464,(R Z4714 u117 117),(R Z4714 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5047 u117 117),(R Z7828 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5514,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),(R Z5992 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3258 u128 128),Z6795,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1228,Z5629,Z1228,Z1228⟩,⟨(R u77 Z2339 77),(R Z6162 u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3799,Z6988,Z3799,Z3799⟩⟩,⟨⟨(R u77 Z679 77),Z5370,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1589,(R (R Z5756 u43 43) u107 107),Z1589,Z1589⟩,⟨Z2656,Z6404,Z2656,Z2656⟩,⟨(R (R Z4555 u43 43) u107 107),Z7224,(R (R Z4555 u43 43) u107 107),(R (R Z4555 u43 43) u107 107)⟩⟩,⟨⟨Z884,(R Z5436 u91 91),Z884,Z884⟩,⟨(R (R Z1789 u36 36) u43 43),Z5820,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u57 Z2939 57),(R Z6594 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4934,Z7535,Z4934,Z4934⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4964 u91 91),(R Z7641 u116 116),(R u1 Z14 1)⟩,⟨Z917,(R Z5468 u91 91),Z917,Z917⟩,⟨Z1876,Z5841,Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z6670,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z294 u69 69),(R Z5212 u91 91),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1137 7),(R Z5562 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z6048,Z2083,Z2083⟩,⟨Z3378,Z6853,Z3378,Z3378⟩⟩,⟨⟨(R Z487 u76 76),Z5304,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1317,Z5650,Z1317,Z1317⟩,⟨Z2454,Z6212,Z2454,Z2454⟩,⟨Z4247,Z7075,Z4247,Z4247⟩⟩,⟨⟨(R u71 Z749 71),Z5390,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5776,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6460,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4614 u43 43) u107 107),Z7274,(R (R Z4614 u43 43) u107 107),(R (R Z4614 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5010,(R Z7738 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z1008 84),(R (R Z5484 u91 91) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z5860,Z1924,Z1924⟩,⟨(R u121 Z3055 121),Z6731,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5238 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5583 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6094 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3503,(R Z6891 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z551 12),(R Z5324 u91 91),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u84 Z1435 84),(R (R Z5723 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2535 121),Z6318,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4362 u91 91),Z7124,(R Z4362 u91 91),(R Z4362 u91 91)⟩⟩,⟨⟨Z799,Z5406,Z799,Z799⟩,⟨(R u65 Z1704 65),(R (R (R Z5792 u43 43) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2830,Z6504,Z2830,Z2830⟩,⟨(R Z4679 u117 117),Z7420,(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5028 u43 43) u107 107),Z7778,(R u65 Z69 65)⟩,⟨Z1054,(R Z5500 u91 91),Z1054,Z1054⟩,⟨Z1977,Z5962,Z1977,Z1977⟩,⟨(R u126 Z3197 126),Z6761,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z365 71),Z5269,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1213 84),(R (R Z5617 u43 43) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2280,(R Z6132 u28 28),Z2280,Z2280⟩,⟨Z3641,(R Z6936 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u77 Z644 77),Z5346,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1557,(R Z5743 u117 117),Z1557,Z1557⟩,⟨(R Z2608 u116 116),(R Z6362 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4462,Z7198,Z4462,Z4462⟩⟩,⟨⟨(R u65 Z847 65),(R Z5423 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1749 100),(R (R Z5808 u43 43) u107 107),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2876,(R Z6548 u28 28),Z2876,Z2876⟩,⟨Z4723,Z7475,Z4723,Z4723⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z5052 u117 117),(R Z7849 u116 116),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1103,Z5519,Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6002,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,Z6814,Z3317,Z3317⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5285,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 Z1242 57),Z5633,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2405,Z6174,Z2405,Z2405⟩,⟨Z3854,(R (R Z6999 u28 28) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5374,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1601 u91 91),(R (R Z5760 u43 43) u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2660 u116 116),(R Z6412 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4563,Z7231,Z4563,Z4563⟩⟩,⟨⟨(R u84 Z892 84),(R Z5441 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1794 100),(R Z5824 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2946 57),Z6608,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4942,(R Z7590 u28 28),Z4942,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4978,Z7652,(R u65 Z19 65)⟩,⟨Z943,(R Z5472 u91 91),Z943,Z943⟩,⟨Z1888,(R Z5848 u117 117),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6694 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),(R Z5216 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1145 7),Z5570,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),Z6056,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3388,(R Z6867 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z491,(R Z5308 u117 117),Z491,Z491⟩,⟨(R Z1337 u94 94),Z5709,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6228 u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4279 u43 43) u107 107),Z7083,(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩,⟨⟨Z768,Z5394,Z768,Z768⟩,⟨Z1659,Z5780,Z1659,Z1659⟩,⟨(R u126 Z2809 126),Z6472,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4626,Z7279,Z4626,Z4626⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5016,(R Z7751 u28 28),(R u1 Z40 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5488 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5864 u117 117),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6739,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5245,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1184,(R (R Z5599 u43 43) u107 107),Z1184,Z1184⟩,⟨Z2177,Z6102,Z2177,Z2177⟩,⟨Z3519,Z6895,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5331 u43 43) u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1458,Z5730,Z1458,Z1458⟩,⟨(R u121 Z2548 121),Z6328,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4379,(R (R Z7135 u28 28) u116 116),Z4379,Z4379⟩⟩,⟨⟨(R Z806 u76 76),Z5410,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1729,(R (R Z5796 u43 43) u107 107),Z1729,Z1729⟩,⟨Z2850,Z6512,Z2850,Z2850⟩,⟨Z4687,Z7436,Z4687,Z4687⟩⟩⟩,⟨⟨⟨Z88,Z5039,Z7793,Z88⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5504 u91 91) u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z5974,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3230,Z6782,Z3230,Z3230⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5273 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1220 84),(R (R (R Z5621 u43 43) u107 107) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2295,Z6142,Z2295,Z2295⟩,⟨Z3647,(R Z6944 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5350,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1563,(R Z5747 u117 117),Z1563,Z1563⟩,⟨Z2613,Z6374,Z2613,Z2613⟩,⟨Z4530,Z7203,Z4530,Z4530⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5427 u91 91) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1754 100),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6566 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨Z4731,Z7508,Z4731,Z4731⟩⟩⟩,⟨⟨⟨Z247,(R Z5193 u91 91),Z247,Z247⟩,⟨Z1112,(R (R Z5542 u43 43) u107 107),Z1112,Z1112⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6014,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3324,Z6818,Z3324,Z3324⟩⟩,⟨⟨(R u12 Z452 12),Z5291,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1268 121),Z5637,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2430,Z6182,Z2430,Z2430⟩,⟨(R Z4062 u91 91),Z7024,(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩,⟨⟨(R u7 Z714 7),(R Z5378 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1605 u91 91),(R Z5764 u117 117),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2664 u116 116),Z6424,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4582,Z7244,Z4582,Z4582⟩⟩,⟨⟨Z899,(R Z5456 u91 91),Z899,Z899⟩,⟨(R u100 Z1846 100),Z5829,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2950 121),Z6626,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4947,(R (R Z7595 u28 28) u116 116),Z4947,Z4947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4986,(R Z7688 u28 28),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5476 u43 43) u91 91) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1899,Z5852,Z1899,Z1899⟩,⟨(R u57 Z3019 57),(R Z6704 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5220 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5575,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z6064 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,Z6880,Z3428,Z3428⟩⟩,⟨⟨(R Z519 u43 43),Z5312,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1353,(R Z5713 u117 117),Z1353,Z1353⟩,⟨Z2487,Z6300,Z2487,Z2487⟩,⟨(R Z4319 u91 91),(R Z7097 u28 28),(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩,⟨⟨(R u12 Z775 12),Z5398,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1689 65),(R Z5784 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2816 126),(R Z6488 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4646,Z7289,Z4646,Z4646⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5020,(R (R Z7764 u28 28) u116 116),(R u1 Z45 1)⟩,⟨Z1023,(R Z5492 u91 91),Z1023,Z1023⟩,⟨(R u104 Z1954 104),(R Z5869 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3107,Z6749,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),Z5261,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1202,Z5606,Z1202,Z1202⟩,⟨(R Z2187 u110 110),Z6114,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3546,Z6900,Z3546,Z3546⟩⟩,⟨⟨(R u77 Z626 77),(R Z5336 u117 117),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z5735,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2564,(R Z6342 u116 116),Z2564,Z2564⟩,⟨Z4415,(R Z7156 u116 116),Z4415,Z4415⟩⟩,⟨⟨(R Z810 u76 76),(R Z5414 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1735 u36 36),(R (R Z5800 u43 43) u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2859,(R Z6526 u116 116),Z2859,Z2859⟩,⟨Z4698,(R Z7446 u28 28),Z4698,Z4698⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5043 u117 117),Z7812,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5508 u91 91),Z1077,Z1077⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5984,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6789,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5277 u43 43) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,Z5625,Z1224,Z1224⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),Z6154,(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3663,Z6973,Z3663,Z3663⟩⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z5366,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1581,Z5752,Z1581,Z1581⟩,⟨Z2623,(R Z6394 u116 116),Z2623,Z2623⟩,⟨Z4547,Z7211,Z4547,Z4547⟩⟩,⟨⟨Z869,(R Z5432 u91 91),Z869,Z869⟩,⟨Z1763,(R (R Z5816 u43 43) u107 107),Z1763,Z1763⟩,⟨(R u104 Z2907 104),Z6580,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z4928 u43 43) u107 107),(R Z7522 u28 28),(R (R Z4928 u43 43) u107 107),(R (R Z4928 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z269,Z5200,Z269,Z269⟩,⟨(R Z1123 u94 94),Z5549,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6026,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z3351,Z6833,Z3351,Z3351⟩⟩,⟨⟨Z460,Z5296,Z460,Z460⟩,⟨(R u121 Z1280 121),Z5642,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2441,Z6192,Z2441,Z2441⟩,⟨(R Z4106 u117 117),Z7049,(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R (R Z5382 u43 43) u107 107),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5768,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2671,(R Z6442 u116 116),Z2671,Z2671⟩,⟨(R (R Z4591 u43 43) u107 107),(R Z7253 u28 28),(R (R Z4591 u43 43) u107 107),(R (R Z4591 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5460 u91 91) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1853 100),(R Z5833 u117 117),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2954 121),(R Z6646 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4955 u91 91),Z7615,(R Z4955 u91 91),(R Z4955 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4961 u91 91),(R Z7630 u116 116),(R u1 Z10 1)⟩,⟨Z909,(R Z5465 u91 91),Z909,Z909⟩,⟨(R (R u100 Z1868 100) u116 116),Z5838,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u121 Z2959 121),Z6664,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z291,Z5205,Z291,Z291⟩,⟨Z1129,(R (R Z5557 u43 43) u107 107),Z1129,Z1129⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6036,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3372,(R Z6844 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z484,Z5301,Z484,Z484⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5647 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2451,Z6206,Z2451,Z2451⟩,⟨(R Z4239 u117 117),(R Z7072 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R Z5387 u43 43) u107 107),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1640,Z5773,Z1640,Z1640⟩,⟨(R (R Z2692 u20 20) u36 36),Z6452,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨(R (R (R Z4606 u43 43) u107 107) u117 117),Z7269,(R (R (R Z4606 u43 43) u107 107) u117 117),(R (R (R Z4606 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5006,(R Z7733 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),(R Z5481 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5857 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z3033 57),Z6717,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5231 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5580,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,Z6076,Z2145,Z2145⟩,⟨Z3498,Z6888,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z547 12),(R Z5321 u91 91),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5718 u43 43) u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u57 Z2509 57),(R Z6312 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4342 u91 91),(R Z7108 u28 28),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩,⟨⟨Z788,Z5403,Z788,Z788⟩,⟨(R u65 Z1700 65),(R (R Z5789 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2827,Z6498,Z2827,Z2827⟩,⟨Z4669,Z7410,Z4669,Z4669⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5025 u43 43) u107 107) u117 117),Z7773,(R u65 Z66 65)⟩,⟨Z1046,(R Z5497 u91 91),Z1046,Z1046⟩,⟨(R u104 Z1966 104),Z5956,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6755,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z5266,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),(R Z5613 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u12 Z2258 12),Z6126,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3613,Z6910,Z3613,Z3613⟩⟩,⟨⟨(R u77 Z635 77),(R (R Z5343 u43 43) u107 107),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R Z1495 u94 94),Z5740,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6356,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4447,(R Z7192 u28 28),Z4447,Z4447⟩⟩,⟨⟨(R u65 Z840 65),(R Z5420 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R (R Z5805 u43 43) u107 107),Z1743,Z1743⟩,⟨(R Z2873 u117 117),(R Z6538 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨(R Z4715 u117 117),Z7467,(R Z4715 u117 117),(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z5048,(R Z7830 u116 116),Z141⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5515,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),Z5994,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3259 u128 128),(R Z6796 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5282 u43 43) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1232,Z5630,Z1232,Z1232⟩,⟨(R Z2342 u110 110),(R Z6164 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3800,(R Z6990 u116 116),Z3800,Z3800⟩⟩,⟨⟨(R u77 Z680 77),Z5371,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1594,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1594,Z1594⟩,⟨Z2657,Z6406,Z2657,Z2657⟩,⟨Z4558,(R Z7225 u116 116),Z4558,Z4558⟩⟩,⟨⟨(R Z885 u20 20),(R Z5437 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5821,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u57 Z2940 57),(R Z6596 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4935,Z7538,Z4935,Z4935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4973,(R Z7643 u28 28),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R (R Z5469 u91 91) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1879,Z5844,Z1879,Z1879⟩,⟨(R u121 Z2963 121),Z6672,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z5213 u43 43) u91 91) u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1139 7),Z5565,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z6050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,(R Z6854 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z488 u76 76),Z5305,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1322,Z5651,Z1322,Z1322⟩,⟨Z2461,Z6218,Z2461,Z2461⟩,⟨(R Z4254 u91 91),Z7078,(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩,⟨⟨(R u71 Z751 71),Z5391,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5777,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6462,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4615 u43 43) u107 107),Z7275,(R (R Z4615 u43 43) u107 107),(R (R Z4615 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5011,(R (R Z7739 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R u84 Z1010 84),(R Z5485 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1931,Z5861,Z1931,Z1931⟩,⟨(R (R Z3069 u91 91) u107 107),Z6733,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z330 71),Z5239,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5584,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6096 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z553 12),(R Z5325 u91 91),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u84 Z1438 84),(R (R Z5724 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2541 121),Z6322,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4365 u91 91),(R Z7128 u28 28),(R Z4365 u91 91),(R Z4365 u91 91)⟩⟩,⟨⟨Z800,Z5407,Z800,Z800⟩,⟨Z1706,(R (R Z5793 u43 43) u107 107),Z1706,Z1706⟩,⟨Z2836,Z6506,Z2836,Z2836⟩,⟨Z4682,(R Z7421 u116 116),Z4682,Z4682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5036,Z7779,(R u65 Z70 65)⟩,⟨Z1060,(R Z5501 u91 91),Z1060,Z1060⟩,⟨(R u7 Z1990 7),Z5964,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),(R Z6762 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),Z5270,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),(R (R Z5618 u43 43) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u100 Z2282 100),Z6134,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3642,Z6939,Z3642,Z3642⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5347,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1558,Z5744,Z1558,Z1558⟩,⟨(R Z2610 u116 116),(R Z6364 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4463,Z7199,Z4463,Z4463⟩⟩,⟨⟨(R u65 Z849 65),(R Z5424 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1750 100),(R (R Z5809 u43 43) u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2877 u117 117),(R Z6554 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z4726,Z7483,Z4726,Z4726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5053 u117 117),Z7850,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5520,Z1105,Z1105⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6004,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z3318,Z6815,Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z5288 u117 117),Z440,Z440⟩,⟨(R u57 Z1244 57),(R Z5634 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2409,Z6176,Z2409,Z2409⟩,⟨Z3866,Z7001,Z3866,Z3866⟩⟩,⟨⟨Z705,Z5375,Z705,Z705⟩,⟨(R Z1602 u91 91),Z5761,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2661 u116 116),Z6416,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4566,Z7234,Z4566,Z4566⟩⟩,⟨⟨(R u84 Z894 84),(R Z5442 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1797 100),Z5825,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2947 57),Z6614,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4943 u43 43) u107 107),(R Z7591 u28 28),(R (R Z4943 u43 43) u107 107),(R (R Z4943 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4981,Z7653,(R u65 Z21 65)⟩,⟨(R u84 Z944 84),(R (R (R Z5473 u43 43) u91 91) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1893,(R Z5849 u117 117),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6698,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5217 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z5571,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6058,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3424,Z6868,Z3424,Z3424⟩⟩,⟨⟨(R Z492 u76 76),(R Z5309 u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1338,Z5710,Z1338,Z1338⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z6232,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,⟨Z4286,Z7084,Z4286,Z4286⟩⟩,⟨⟨(R u12 Z770 12),Z5395,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u1 Z1663 1),Z5781,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2812 126),Z6478,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4639,Z7280,Z4639,Z4639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5017 u117 117),(R (R Z7752 u28 28) u116 116),(R u1 Z41 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5489 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5866,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6744,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z334,Z5246,Z334,Z334⟩,⟨Z1196,Z5600,Z1196,Z1196⟩,⟨(R Z2183 u110 110),Z6104,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3521,Z6897,Z3521,Z3521⟩⟩,⟨⟨(R u12 Z561 12),Z5333,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5731,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2556 u117 117),Z6334,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z4386 u43 43) u107 107),(R Z7136 u28 28),(R (R Z4386 u43 43) u107 107),(R (R Z4386 u43 43) u107 107)⟩⟩,⟨⟨(R Z807 u76 76),Z5411,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1731,(R (R Z5797 u43 43) u107 107),Z1731,Z1731⟩,⟨Z2856,Z6518,Z2856,Z2856⟩,⟨Z4690,Z7440,Z4690,Z4690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5040,(R Z7794 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5505 u91 91) u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1996 7),Z5976,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R Z6783 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5274,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1221 84),(R (R Z5622 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2306,Z6144,Z2306,Z2306⟩,⟨Z3649,Z6955,Z3649,Z3649⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5351,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1566,(R Z5748 u117 117),Z1566,Z1566⟩,⟨Z2619,Z6378,Z2619,Z2619⟩,⟨Z4531,Z7204,Z4531,Z4531⟩⟩,⟨⟨(R u65 Z856 65),(R Z5428 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R (R (R Z5813 u43 43) u107 107) u117 117),Z1755,Z1755⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6568 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨Z4921,(R Z7510 u116 116),Z4921,Z4921⟩⟩⟩,⟨⟨⟨Z265,Z5197,Z265,Z265⟩,⟨Z1114,Z5545,Z1114,Z1114⟩,⟨(R u104 Z2064 104),Z6016,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3325,(R Z6819 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z453 12),Z5292,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1270 121),(R Z5639 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2431,Z6184,Z2431,Z2431⟩,⟨Z4082,Z7038,Z4082,Z4082⟩⟩,⟨⟨(R u7 Z722 7),Z5379,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,Z5765,Z1606,Z1606⟩,⟨Z2665,Z6428,Z2665,Z2665⟩,⟨Z4583,(R Z7248 u28 28),Z4583,Z4583⟩⟩,⟨⟨(R u84 Z901 84),(R Z5457 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1848 100),Z5830,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2951 121),Z6630,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4948 u117 117),(R Z7596 u28 28),(R Z4948 u117 117),(R Z4948 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4987 u117 117),(R Z7693 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1902,(R Z5853 u117 117),Z1902,Z1902⟩,⟨(R u57 Z3020 57),Z6708,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5221 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5576,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6066,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3472,(R Z6883 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5316 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1355,Z5714,Z1355,Z1355⟩,⟨(R u104 Z2489 104),Z6304,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨(R Z4325 u91 91),Z7103,(R Z4325 u91 91),(R Z4325 u91 91)⟩⟩,⟨⟨(R u12 Z777 12),(R Z5399 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1692 65),(R Z5785 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2818 126),Z6490,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4654,(R Z7292 u116 116),Z4654,Z4654⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5021 u43 43) u107 107),(R Z7765 u28 28),(R u65 Z62 65)⟩,⟨Z1032,(R Z5493 u91 91),Z1032,Z1032⟩,⟨Z1956,(R Z5870 u117 117),Z1956,Z1956⟩,⟨(R (R Z3118 u116 116) u128 128),Z6750,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z5262,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R (R Z5608 u43 43) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2188 u110 110),Z6116,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3547,Z6902,Z3547,Z3547⟩⟩,⟨⟨(R u77 Z628 77),Z5337,(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1484,Z5736,Z1484,Z1484⟩,⟨Z2576,(R Z6344 u116 116),Z2576,Z2576⟩,⟨Z4427,(R Z7168 u116 116),Z4427,Z4427⟩⟩,⟨⟨Z811,Z5415,Z811,Z811⟩,⟨(R Z1736 u36 36),(R (R Z5801 u43 43) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2860,(R Z6528 u116 116),Z2860,Z2860⟩,⟨Z4702,(R Z7449 u28 28),Z4702,Z4702⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5044,Z7814,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z5511,Z1079,Z1079⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5986,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z6790,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5278 u43 43) u107 107),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u84 Z1225 84),Z5626,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z6156,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3756,Z6978,Z3756,Z3756⟩⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),Z5367,(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1582,(R (R Z5753 u43 43) u107 107),Z1582,Z1582⟩,⟨Z2632,(R Z6396 u116 116),Z2632,Z2632⟩,⟨Z4550,(R Z7217 u28 28),Z4550,Z4550⟩⟩,⟨⟨Z881,(R Z5433 u91 91),Z881,Z881⟩,⟨Z1765,Z5817,Z1765,Z1765⟩,⟨(R u104 Z2914 104),Z6586,(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨Z4931,(R Z7527 u28 28),Z4931,Z4931⟩⟩⟩,⟨⟨⟨Z270,Z5201,Z270,Z270⟩,⟨(R Z1124 u94 94),Z5550,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2070 104),Z6028,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3352,Z6835,Z3352,Z3352⟩⟩,⟨⟨Z472,Z5297,Z472,Z472⟩,⟨(R Z1282 u91 91),(R Z5643 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2443,(R Z6194 u28 28),Z2443,Z2443⟩,⟨Z4115,Z7050,Z4115,Z4115⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5383 u43 43) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5769,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2677,(R Z6444 u116 116),Z2677,Z2677⟩,⟨(R (R Z4594 u43 43) u107 107),(R Z7254 u28 28),(R (R Z4594 u43 43) u107 107),(R (R Z4594 u43 43) u107 107)⟩⟩,⟨⟨(R u84 Z905 84),(R Z5461 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5834 u117 117),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u121 Z2955 121),(R Z6648 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4956 u91 91),(R Z7621 u116 116),(R Z4956 u91 91),(R Z4956 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34279 ok34279)
