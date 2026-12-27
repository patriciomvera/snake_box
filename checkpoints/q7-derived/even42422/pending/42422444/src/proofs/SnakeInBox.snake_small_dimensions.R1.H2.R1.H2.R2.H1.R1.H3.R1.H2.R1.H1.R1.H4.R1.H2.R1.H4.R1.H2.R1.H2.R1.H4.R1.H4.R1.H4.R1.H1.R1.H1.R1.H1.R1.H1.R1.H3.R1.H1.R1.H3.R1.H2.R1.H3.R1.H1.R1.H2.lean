import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s35380 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359067) (lf 828743704692031500) (lf 155653)) (node (lf 6778298403) (lf 1035913683047514136) (lf 6778298403) (lf 6778298403)) (node (lf 57730333745221) (lf 100062672371766) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076604459) (lf 1130507970007253012) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 109960827576454) (lf 100064618266648) (lf 7674611227969055965204) (lf 109960827576454)) (node (lf 95119232770189) (lf 125351037157400) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448521) (lf 109964048269376) (lf 14027448521) (lf 14027448521)) (node (lf 2007269) (lf 1130512369530224682) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 94565113888779) (lf 6272640672762163413028) (lf 10403094675)) (node (lf 135802505322647) (lf 954848888681562140) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691900403601361141784) (lf 1117002666804592712) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195139) (lf 138004682096744) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 14630871130) (lf 7305793455477668479024) (lf 1286173)) (node (lf 5033730115) (lf 8043735273822407524396) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 1144034160576118874) (lf 6778806339) (lf 6778806339)) (node (lf 3375405) (lf 828753600028393480) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204363) (lf 3539301) (lf 6493992581253686394892) (lf 1204363)) (node (lf 6912532515) (lf 954863182198259736) (lf 6912532515) (lf 6912532515)) (node (lf 119310502109321) (lf 954868679756480570) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076833839) (lf 1130514567211335702) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887652997285959254020) (lf 125353654517784) (lf 7674737328758622568468) (lf 9887652997285959254020)) (node (lf 4228259887) (lf 774704901707366428) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 8043735284817523802176) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 134703329247300) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108525670547) (lf 1116992772475125814) (lf 972878685588357156) (lf 117108525670547)) (node (lf 34638576050203) (lf 1026906484061798428) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584816600607743361050) (lf 125358956118106) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326217) (lf 828743704423596040) (lf 3326217) (lf 3326217))) (node (node (lf 14832345237) (lf 1035944471588290644) (lf 108864000032838) (lf 14832345237)) (node (lf 55531042021381) (lf 1116987273641803820) (lf 55531042021381) (lf 55531042021381)) (node (lf 13134568226422340206628) (lf 1103489669972656136) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3391803) (lf 828759097586614280) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 972854492306014220) (lf 4630683653)) (node (lf 7046832165) (lf 12885426200) (lf 7046832165) (lf 7046832165)) (node (lf 113263322349706) (lf 14227767354) (lf 113263322349706) (lf 113263322349706)) (node (lf 15973843120) (lf 137999044902938) (lf 15973843120) (lf 15973843120))) (node (node (lf 1695889) (lf 10469212171) (lf 828753600967917590) (lf 1695889)) (node (lf 105564995944592) (lf 864776894657544220) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307530389) (lf 9372062987713613070400) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007675) (lf 1130522266477199422) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546408279781031942) (lf 125353654517818) (lf 891813892429758502) (lf 84023517546408279781031942)) (node (lf 69823216705591) (lf 8486322023603420708908) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853149) (lf 1026937269984608340) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 7305586267904576503816) (lf 3277077) (lf 3277077))) (node (node (lf 12819095707) (lf 119856096428122) (lf 7969930296323065118788) (lf 12819095707)) (node (lf 1026937276495052932) (lf 7822284278442500816950) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798918) (lf 1103466580496564236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195205) (lf 8191210127429340741640) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3441021) (lf 7453223277486374420500) (lf 319495)) (node (lf 11544125578) (lf 14227767320) (lf 11544125578) (lf 11544125578)) (node (lf 14027448519) (lf 125351037157434) (lf 14027448519) (lf 14027448519)) (node (lf 2056437) (lf 134702523793446) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 94561892663307) (lf 972859989864153110) (lf 11879456909)) (node (lf 34638307581975) (lf 109961632350236) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 1026930672914841672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1126034063100707004) (lf 1103512763877933126) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1269787) (lf 105562445267008) (lf 8781559997477323096102) (lf 1269787)) (node (lf 139650796011678) (lf 900814489246040108) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202699612319) (lf 1035947767908483158) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375389) (lf 7969687068957837836296) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 1144040758518464614) (lf 972891875701358672) (lf 2886000675)) (node (lf 1035941177416278150) (lf 119858981978166) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755045) (lf 1130517865075179532) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342667) (lf 7969903241739952013320) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 7453151215494289850380) (lf 548883)) (node (lf 3020201989) (lf 900814488306286616) (lf 3020201989) (lf 3020201989)) (node (lf 48933703852041) (lf 8486484158687564480566) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288167125515646877738) (lf 1130525562193559572) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 221195) (lf 109960223064088) (lf 7969786154746709934100) (lf 221195)) (node (lf 103915728511117) (lf 139646433148952) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399313) (lf 8412616123096857378880) (lf 14027399313) (lf 14027399313)) (node (lf 8121147479) (lf 1130525563669954602) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 100064886734902) (lf 7453232293481722200100) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 954848890023739420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885001) (lf 119860995244116) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 6051162634893771505672) (lf 3293443) (lf 3293443))) (node (node (lf 1279072873654468628) (lf 15436177510) (lf 972874283515314224) (lf 1279072873654468628)) (node (lf 13624713411) (lf 981879282807259180) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1144050653250650218) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 7453232278088559411208) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3309929) (lf 828753600296828940) (lf 1597587)) (node (lf 100066766635142) (lf 1116992771199516696) (lf 100066766635142) (lf 100066766635142)) (node (lf 936859236700815496) (lf 105560230330426) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503584176538181550126) (lf 1130534358420930582) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 702640716170477700) (lf 136348502523928) (lf 936830093333495828) (lf 702640716170477700)) (node (lf 7449468971) (lf 8412490002516081475612) (lf 7449468971) (lf 7449468971)) (node (lf 981901281160872082) (lf 9371900858127027437632) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161192) (lf 138002669437008) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 116558702747794) (lf 109960491499578) (lf 7969885242734605287460) (lf 116558702747794)) (node (lf 11585104749883086422042) (lf 9150620974244193681436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245001371) (lf 139652607492186) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 7453151213295266594824) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 119856096297046) (lf 999913478834339920) (lf 1302559)) (node (lf 11953940565910847266820) (lf 900819985864540214) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 130307497435301) (lf 1130514566271811592) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522875) (lf 792708308187611144) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 6272568606372032331796) (lf 11074084997)) (node (lf 1333122666856742920) (lf 1026926274868150296) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1695823) (lf 15435874362) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 1130500274499485732) (lf 1007735) (lf 1007735))) (node (node (lf 1695879) (lf 954848892238331932) (lf 7674593214670058078230) (lf 1695879)) (node (lf 417827) (lf 85767678803996) (lf 417827) (lf 417827)) (node (lf 121510330671253) (lf 125357748158536) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007709) (lf 1103490773510832196) (lf 1007709) (lf 1007709))) (node (node (lf 100065692762246) (lf 7114014731) (lf 999900283486847014) (lf 100065692762246)) (node (lf 96111964126363120197550110) (lf 1026915279751823404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 1144030862041071700) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 8191029983444245594120) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 1144034160575987723) (lf 972885278631592004) (lf 14966841503)) (node (lf 56630687883331) (lf 864791191127326774) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143526567) (lf 1103475376589717516) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 7453367386077380771848) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3359103) (lf 738671709728833556) (lf 1368199)) (node (lf 26941055131685) (lf 15435874328) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1035947767908483130) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 1103490771497566246) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 900814492802809900) (lf 7010510430214329516058) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 8412616103305648078876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 1144024264971305032) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826438225983) (lf 1130525565817438282) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738740763) (lf 954873081225707592) (lf 7010555475006696325162) (lf 50031738740763)) (node (lf 21475369008) (lf 900814490588217388) (lf 21475369008) (lf 21475369008)) (node (lf 1827037) (lf 1035953265466703958) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 6272631650169745866760) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 139647305891946) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 136351656640566) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032807) (lf 137998105378828) (lf 8121032807) (lf 8121032807)) (node (lf 3342673) (lf 8191291192222633558024) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 666609717644263436) (lf 1138821)) (node (lf 125905692565637) (lf 981879282806915096) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 9150611981338590085174) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742765) (lf 1130494776001740822) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269899) (lf 1138712) (lf 936849887495585812) (lf 1269899)) (node (lf 6936768500368374268044) (lf 1035953265466703896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 116561118134336) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 1130507971886301232) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 954863185621057590) (lf 7969759141945038684196) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 1035913683047989276) (lf 12886417590) (lf 12886417590)) (node (lf 52233044189211) (lf 136353669906516) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 7305541231908302716936) (lf 3449251) (lf 3449251))) (node (node (lf 10537361557) (lf 16643981323) (lf 104465953521726) (lf 10537361557)) (node (lf 14161600707) (lf 8486484153190006341676) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 1130488177992351752) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 747672311913824264) (lf 3473717) (lf 3473717)))) (node (node (node (lf 872488965) (lf 3457387) (lf 6494019602851450667020) (lf 872488965)) (node (lf 1035927981061849222) (lf 475160) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 954873077803057210) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 1130500273828397082) (lf 17114718415) (lf 17114718415))) (node (node (lf 253969) (lf 774704907143184412) (lf 828747003898052630) (lf 253969)) (node (lf 1450033) (lf 7379517370382741323804) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 1116998268757917760) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905708437720) (lf 138003608961118) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237015) (lf 116557561364538) (lf 828755801064947750) (lf 1237015)) (node (lf 105565801250972) (lf 819749694074175532) (lf 105565801250972) (lf 105565801250972)) (node (lf 9224362949183415074970) (lf 139653278580836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 666607518621007880) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 126453166162006) (lf 130854232637544) (lf 4228112407)) (node (lf 125908377215173) (lf 981884780365168694) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 1130522262853320712) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309887) (lf 909828288926007304) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 675621314945531924) (lf 13221601413)) (node (lf 58827831877675) (lf 1144019866924613656) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 116554004594746) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 1130512369127571492) (lf 1007715) (lf 1007715))) (node (node (lf 1140957193) (lf 1026906483658555403) (lf 828759098526138390) (lf 1140957193)) (node (lf 12282388627) (lf 1116978477548388380) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 139651399532616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056413) (lf 134703328591940) (lf 2056413) (lf 2056413))) (node (node (lf 48929945346069) (lf 139647037456442) (lf 7453340380972290916390) (lf 48929945346069)) (node (lf 106115691372703) (lf 1144008871808286764) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357382577569822) (lf 9150566961834990714964) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3424537) (lf 6125012661583527231496) (lf 3424537) (lf 3424537))) (node (node (lf 12953297041) (lf 1117018059967332363) (lf 7969930297422576746566) (lf 12953297041)) (node (lf 98531217821732469624815622) (lf 900819986804178998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 138001058463756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 882780300735184904) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1677860873) (lf 3539327) (lf 7010510426915794632724) (lf 1677860873)) (node (lf 59926403964941) (lf 116554004594712) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 125351439925306) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1130525563401519142) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 954857684640038923) (lf 828755800259641370) (lf 1204243)) (node (lf 105015777091751) (lf 116558702215196) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882073) (lf 9150566955237920948296) (lf 66526426882073) (lf 66526426882073)) (node (lf 140204310388959) (lf 134704133898320) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590957989897410068490) (lf 1026930675263766600) (lf 855785095679164458) (lf 85232590957989897410068490)) (node (lf 12953575601) (lf 11543429164) (lf 12953575601) (lf 12953575601)) (node (lf 14832836817) (lf 1144040757645852758) (lf 14832836817) (lf 14832836817)) (node (lf 3309863) (lf 7231862342004387381256) (lf 3309863) (lf 3309863))) (node (node (lf 11476983971) (lf 85765799510040) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 8412670160794827784246) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 1130488178797658132) (lf 7047258185) (lf 7047258185)) (node (lf 3424597) (lf 999873891047030792) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 6272568601973985820684) (lf 1138823)) (node (lf 125355399856260) (lf 100059450884120) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614601) (lf 1144014369366818870) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 138001058545686) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957921293) (lf 9328836632) (lf 7969849205141493235732) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 136347495776280) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586627) (lf 126456722931776) (lf 6107586627) (lf 6107586627)) (node (lf 17114800375) (lf 1130525564072607792) (lf 17114800375) (lf 17114800375))) (node (node (lf 46731190542357) (lf 981884783653765174) (lf 7453277329477995986980) (lf 46731190542357)) (node (lf 136352328261814) (lf 8412697168098940895260) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 15435874390) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 6051198663690790535176) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 116554004594699) (lf 107764488405060) (lf 86322065875085)) (node (lf 1613893) (lf 9371972904725949218860) (lf 1613893) (lf 1613893)) (node (lf 59930430971973) (lf 1130500272620437512) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408183) (lf 7010528434717234380808) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 7969786150348663422988) (lf 1409392645)) (node (lf 3288653833) (lf 125351036928024) (lf 3288653833) (lf 3288653833)) (node (lf 12175328513094792527882) (lf 1035937872303685690) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960177) (lf 1130512368456482842) (lf 16040960177) (lf 16040960177))) (node (node (lf 81605370723245044590002182) (lf 864776894657298443) (lf 6125057705276382412822) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 8412535038512355262492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429731860) (lf 8486529200181396406336) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2056315) (lf 1130511271360757822) (lf 2056315) (lf 2056315))) (node (node (lf 47832447000599) (lf 119852807700491) (lf 7969786164642314584102) (lf 47832447000599)) (node (lf 35738356244511) (lf 7822239236948668891180) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241869853) (lf 16643981418) (lf 6241869853) (lf 6241869853)) (node (lf 3326223) (lf 6272568599774962565128) (lf 3326223) (lf 3326223))) (node (node (lf 1302679) (lf 139647305891926) (lf 8191246189211708604484) (lf 1302679)) (node (lf 1026937276696404162) (lf 1116992771199549494) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029942616103) (lf 1130534357481406472) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440961) (lf 101164197412872) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 6493992585651732906004) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 981894675969933336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 116555346772026) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 137999715991588) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 1116978478823964700) (lf 972878684648833046) (lf 5435957257)) (node (lf 20669825044) (lf 864776896133988380) (lf 20669825044) (lf 20669825044)) (node (lf 48934106488855) (lf 8486457146985404858440) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007229) (lf 1130517868967493702) (lf 2007229) (lf 2007229))) (node (node (lf 1261056275853262868) (lf 981890281211904064) (lf 7453376409769309945894) (lf 1261056275853262868)) (node (lf 105565935550622) (lf 864785693569187884) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967070879) (lf 9371981933915436531796) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 7010456377123196321800) (lf 3244315) (lf 3244315))) (node (node (lf 105563720745104) (lf 126453166194790) (lf 972886378143219782) (lf 105563720745104)) (node (lf 127007486189767) (lf 9150485880549023481910) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071983720075411622) (lf 1130512367516958732) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3195211) (lf 8191246156226359771144) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79174032212100) (lf 85763786211339) (lf 7674593213570546450452) (lf 79174032212100)) (node (lf 97318390292645) (lf 116555346771992) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513254010252492816) (lf 1144040757645852730) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859763) (lf 1130500274902138922) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 981879282806915083) (lf 882790196339834906) (lf 1812127763)) (node (lf 105015642841255) (lf 126454307012636) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426767385) (lf 9371972920119112007752) (lf 66526426767385) (lf 66526426767385)) (node (lf 1148555360443678910) (lf 134704670769240) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8043492070650799079562) (lf 14227767307) (lf 855785096081817648) (lf 8043492070650799079562)) (node (lf 12953526449) (lf 11543593004) (lf 12953526449) (lf 12953526449)) (node (lf 122060556402896) (lf 9371972930014716657754) (lf 122060556402896) (lf 122060556402896)) (node (lf 3244331) (lf 8191093033839028895752) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 954848888546885656) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 9371900852629469298742) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084331) (lf 1130496974890811412) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359063) (lf 6051198665889813790732) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 7010429357724455305228) (lf 286725)) (node (lf 368677) (lf 85769020735512) (lf 368677) (lf 368677)) (node (lf 48933166948361) (lf 1116992771199778870) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830516477995) (lf 1130512368053829652) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 109960827576452) (lf 100064886702104) (lf 828759098391920660) (lf 109960827576452)) (node (lf 130303739125901) (lf 126450683002904) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712335) (lf 7822320312737077985344) (lf 1712335) (lf 1712335)) (node (lf 2007253) (lf 1130514568553513002) (lf 2007253) (lf 2007253))) (node (node (lf 12013707411) (lf 94567328989228) (lf 6494001601647080685604) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8043735265026314502172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 1144024264971468872) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 5460866824533992112136) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 15301640203) (lf 7969876242132420296752) (lf 15944730714125)) (node (lf 5570601027) (lf 8412670155297269645356) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 9371981942711529554020) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 7010510420318724866056) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3408231) (lf 7969732107153134878732) (lf 1335435)) (node (lf 6912663591) (lf 100061329932312) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013001) (lf 105558888153146) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826438324303) (lf 1130517865746268182) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95118293082253) (lf 126452897726488) (lf 7969885233938512265236) (lf 95118293082253)) (node (lf 7449485359) (lf 7379472334386467536924) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 8412670166292385923136) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 134703463465030) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 105562444922938) (lf 101166076461092) (lf 117108525670533)) (node (lf 11585104751532957909034) (lf 9150611967044938924060) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825607806998102042) (lf 126458467762266) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 7010429355525432049672) (lf 3178765) (lf 3178765))) (node (node (lf 12684861581) (lf 1117009265149542484) (lf 1071965575314260038) (lf 12684861581)) (node (lf 11953868501719538221060) (lf 1144008871808679980) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13134550210374361710628) (lf 1130511267736879112) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440955) (lf 7010555456314998652936) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 5682272796012252938260) (lf 4630814725)) (node (lf 7046733833) (lf 954868679756480536) (lf 7046733833) (lf 7046733833)) (node (lf 119860593516682) (lf 704570) (lf 119860593516682) (lf 119860593516682)) (node (lf 130857723101360) (lf 1130534358689366042) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1302667) (lf 10470121500) (lf 7010510428015306260502) (lf 1302667)) (node (lf 1466419) (lf 900805692213379100) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 116561655005256) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089211) (lf 1130525565012131902) (lf 2089211) (lf 2089211))) (node (node (lf 100615985488019) (lf 126452897726522) (lf 909828290939273254) (lf 100615985488019)) (node (lf 69823216705583) (lf 900814488306401324) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810645) (lf 1035944469373567060) (lf 1810645) (lf 1810645)) (node (lf 3162391) (lf 7453160220494521352200) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 1117012563684425818) (lf 8191291225207982391364) (lf 14966579355)) (node (lf 1026937276696404100) (lf 8043645207327418089526) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108203214782563847118798886) (lf 1130488178260787212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 855758702970912776) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3473789) (lf 7674584206371291693076) (lf 581639)) (node (lf 94569476931722) (lf 704536) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966989007) (lf 7114244154) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 101166210834470) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 94567328596012) (lf 6493992588950267789338) (lf 14026940557)) (node (lf 65425170161703) (lf 7822320292945868685340) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215052822) (lf 1035937872303800392) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2089087) (lf 1130534361642156102) (lf 2089087) (lf 2089087))) (node (node (lf 32437673631771) (lf 1116998270033264704) (lf 7969930279830390702118) (lf 32437673631771)) (node (lf 1581121) (lf 8043681230626878980140) (lf 1581121) (lf 1581121)) (node (lf 1144036915530023070) (lf 119853881704534) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391773) (lf 8191047997842755108872) (lf 3391773) (lf 3391773))) (node (node (lf 3422871587) (lf 136347495776267) (lf 999913473465630800) (lf 3422871587)) (node (lf 1035941177349128326) (lf 125356540198966) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273498697) (lf 1103503963892465676) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178833) (lf 8191264170624869285896) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3211615) (lf 7674512144379207122956) (lf 548899)) (node (lf 6778363941) (lf 11543085080) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874249) (lf 9371927874227233570870) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176132714901618730) (lf 1130534358286712852) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 352267) (lf 109960491499544) (lf 792714905257377812) (lf 352267)) (node (lf 130304007577741) (lf 1026940568519524376) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712273) (lf 8486403099391829803072) (lf 1712273) (lf 1712273)) (node (lf 8121147447) (lf 138000118644778) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 900819990092513334) (lf 7969741127546529169444) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 9150539909450900865052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006204616) (lf 125358553464916) (lf 136354006204616) (lf 136354006204616)) (node (lf 3318163) (lf 6124949611188743929864) (lf 3318163) (lf 3318163))) (node (node (lf 1279072873654468620) (lf 868363) (lf 891817192172601406) (lf 1279072873654468620)) (node (lf 14161584323) (lf 1026915279752052780) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1130480481410842632) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 7674593206973476683784) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3359083) (lf 7010510422517748121612) (lf 1597603)) (node (lf 126455045701766) (lf 1144014369366392856) (lf 126455045701766) (lf 126455045701766)) (node (lf 972888033719779464) (lf 1116998268757737530) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 110621361574202983892762670) (lf 1130493676758532122) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 774698310208405636) (lf 139647037456408) (lf 972858890352525332) (lf 774698310208405636)) (node (lf 4228243495) (lf 774704904928591900) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 981890277923536960) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 134704671424600) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 116558232961156) (lf 475147) (lf 891802893152731172) (lf 116558232961156)) (node (lf 12953559213) (lf 1116978477548781596) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675210) (lf 126459138850916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 7674512142180183867400) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 125353654517846) (lf 114361558171728) (lf 2080595991)) (node (lf 117111478853827) (lf 12214288438) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099008066820260036) (lf 1103496267042521096) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211583) (lf 855785093397463048) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 6493929535256949604372) (lf 13221568645)) (node (lf 1333122667527831560) (lf 1035933474257109016) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5436465227) (lf 868410) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 134702523777060) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 85767678558219) (lf 7969741119849947774998) (lf 1695903)) (node (lf 417811) (lf 981870486714007580) (lf 417811) (lf 417811)) (node (lf 9003002018649834406084) (lf 126457259802696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 893021) (lf 1103496271069052996) (lf 893021) (lf 893021))) (node (node (lf 100066162565254) (lf 9329000506) (lf 101166210678822) (lf 100066162565254)) (node (lf 96114251527134608856825886) (lf 1035922479140782124) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451415) (lf 8412697198885266473044) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 675614717875765256) (lf 3293463) (lf 3293463))) (node (node (lf 12953313437) (lf 1144034161448697946) (lf 999906876395864132) (lf 12953313437)) (node (lf 56630687948871) (lf 9150449851752004452406) (lf 56630687948871) (lf 56630687948871)) (node (lf 127008828350631) (lf 1130496974353940492) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 7674728314962298044424) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 3383707) (lf 6272640663966070390804) (lf 1630343)) (node (lf 26941055131661) (lf 868376) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 119853881704506) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 1130512369261789222) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 11543830572) (lf 7305658335394219212826) (lf 1450129)) (node (lf 11437512780695877238806) (lf 900805694495195164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603545) (lf 8412697192288196706376) (lf 48934106603545) (lf 48934106603545)) (node (lf 14093884496544902529118) (lf 138002266128458) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85231410240267290920763402) (lf 109960223178824) (lf 7305703380186586021930) (lf 85231410240267290920763402)) (node (lf 12953575613) (lf 9150485875051465343020) (lf 12953575613) (lf 12953575613)) (node (lf 14967054545) (lf 125351439925334) (lf 14967054545) (lf 14967054545)) (node (lf 3211559) (lf 6493992579054663139336) (lf 3211559) (lf 3211559))) (node (node (lf 11476967587) (lf 1144050654123114616) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 139650191573046) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274569) (lf 1103512759985618956) (lf 7047274569) (lf 7047274569)) (node (lf 3277139) (lf 936823496263729160) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 8781316788803793485836) (lf 1204357)) (node (lf 94569074278532) (lf 1026915279751708696) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125765) (lf 9371972910223507357750) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693613) (lf 1130496975025029142) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400971) (lf 116557292929048) (lf 972878684514615316) (lf 1400971)) (node (lf 8707709976289488486564) (lf 125351439925272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 12885606464) (lf 5704933395) (lf 5704933395)) (node (lf 7986798679) (lf 1130512369932877872) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 954863185889493046) (lf 828759099465662500) (lf 1220629)) (node (lf 136352328261814) (lf 85769021210652) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398212635) (lf 139652204838996) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 7453115184498247565320) (lf 3514795) (lf 3514795))) (node (node (lf 10537361549) (lf 16644137080) (lf 1071961177267748926) (lf 10537361549)) (node (lf 15235342531) (lf 981879283881033772) (lf 15235342531) (lf 15235342531)) (node (lf 59930430972003) (lf 1130493675550572552) (lf 59930430972003) (lf 59930430972003)) (node (lf 3506485) (lf 8781397851398063046664) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409359877) (lf 3539307) (lf 828755799320117260) (lf 1409359877)) (node (lf 3288653861) (lf 116553870163992) (lf 3288653861) (lf 3288653861)) (node (lf 58829979639883) (lf 109956934729786) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203773452495) (lf 138001058578458) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 385041) (lf 819740903416971292) (lf 7010456384819777716246) (lf 385041)) (node (lf 4362477613) (lf 100066027552796) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 8412697187890150195264) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 16443179112) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 17044108140563) (lf 5771837451) (lf 7010528451209908797478) (lf 17044108140563)) (node (lf 1564735) (lf 7084369473998944649260) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 15435907174) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 5682272789415183171592) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 136348502523990) (lf 972881980096708670) (lf 6375596055)) (node (lf 117111478853765) (lf 1026920777309962294) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820014244) (lf 1130525561388253192) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3350935) (lf 936849886690279432) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 6051225691885624573972) (lf 11074183301)) (node (lf 58827831894059) (lf 13422362648) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 981901273039798330) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 1130514568150859812) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 1026906486276390940) (lf 7969786155846221561878) (lf 3288473613)) (node (lf 20669939748) (lf 1144000075715264540) (lf 20669939748) (lf 20669939748)) (node (lf 9003002018649834291348) (lf 954873077937373256) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056381) (lf 1130534361507938372) (lf 2056381) (lf 2056381))) (node (node (lf 48929945346057) (lf 139646432919563) (lf 7305793449980110340134) (lf 48929945346057)) (node (lf 140200686117047) (lf 7379562415175108132908) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658223678075989245982) (lf 1026937270387376212) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3490073) (lf 6272586614173472079880) (lf 3490073) (lf 3490073))) (node (node (lf 1286289) (lf 1117018061242564708) (lf 8191291226307494019142) (lf 1286289)) (node (lf 98531217821735768226848774) (lf 8043681236124437119030) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 1103486371706159116) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 7453376393276635529224) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40133852274697) (lf 9060401163) (lf 7231871355800711905300) (lf 40133852274697)) (node (lf 26941055082509) (lf 981901273039798296) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 1144039658134208570) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056403) (lf 137999850209318) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 954857688331354156) (lf 891813891624452122) (lf 1543675923)) (node (lf 105015777091735) (lf 10469687324) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426865737) (lf 9371927884122838220872) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310257855) (lf 138002668781648) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120407060603027) (lf 1035937874518523976) (lf 101166479114282) (lf 120407060603027)) (node (lf 106115557171377) (lf 119858310889516) (lf 106115557171377) (lf 106115557171377)) (node (lf 1810649) (lf 139646433312854) (lf 1810649) (lf 1810649)) (node (lf 3408169) (lf 7305649318299359805448) (lf 3408169) (lf 3408169))) (node (node (lf 12013854883) (lf 864776894657298456) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 8486457137089800208438) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032777) (lf 1103472078591655956) (lf 8121032777) (lf 8121032777)) (node (lf 3473749) (lf 1071931485487693832) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 6493929530858903093260) (lf 1204359)) (node (lf 1026915284114751620) (lf 864791188308672536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 9372062982216054931510) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 1130507970141470742) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 119852807421963) (lf 7305793440084505690132) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 139646433312792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 12885770304) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 138000521297968) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704458261) (lf 1035927979182309430) (lf 7969786163542802956324) (lf 5704458261)) (node (lf 16644571321) (lf 8486484144393913319452) (lf 16644571321) (lf 16644571321)) (node (lf 50033349713947) (lf 868438) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 6124985639985762959368) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 116557561380948) (lf 936857586492899398) (lf 103914386186381)) (node (lf 55530236715075) (lf 1035922479409578028) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731139018789) (lf 134702523547656) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 7305676339897124077576) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 855785093665898508) (lf 2483134469)) (node (lf 7046832167) (lf 7114014744) (lf 7046832167) (lf 7046832167)) (node (lf 12175328519692063694858) (lf 109958276907066) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040730801) (lf 1130514567479771162) (lf 16040730801) (lf 16040730801))) (node (node (lf 1187979) (lf 864776899690758172) (lf 6272631657866327261206) (lf 1187979)) (node (lf 12953460909) (lf 8486322014807327686684) (lf 12953460909) (lf 12953460909)) (node (lf 12544182333624451366932) (lf 1026926275271098432) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1040507) (lf 1130512370872401982) (lf 1040507) (lf 1040507))) (node (node (lf 84022336846697872777953286) (lf 119856096297018) (lf 792724800862027814) (lf 84022336846697872777953286)) (node (lf 69823350956091) (lf 819749695953223724) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820701) (lf 17046683754) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 6493929528659879837704) (lf 3178773) (lf 3178773))) (node (node (lf 1564831) (lf 1026940571136852058) (lf 891820485338775620) (lf 1564831)) (node (lf 954873085387358340) (lf 1144014369366425654) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273252903) (lf 1103463281961631756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522881) (lf 1071957875511640072) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3375485) (lf 828752501322055700) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 1026930672914726936) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731143) (lf 1117009263874179130) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 1130534359360454692) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1144000075715018763) (lf 101165136936982) (lf 5436219409)) (node (lf 1499191) (lf 8412580074508629049372) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 9150539933640156676168) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 1103500669249847366) (lf 1941725) (lf 1941725))) (node (node (lf 10330573011789929414664) (lf 1026926277485690944) (lf 7674737338654227218470) (lf 10330573011789929414664)) (node (lf 139650863194294) (lf 9150449846254446313516) (lf 139650863194294) (lf 139650863194294)) (node (lf 17114587343) (lf 1144030862041235540) (lf 17114587343) (lf 17114587343)) (node (lf 3277083) (lf 7231817306008113594376) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 1117019160754192486) (lf 999907975907491910) (lf 1335331)) (node (lf 927851487757353094) (lf 9371846809433940754486) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108012517094375590) (lf 1103492968776024076) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244363) (lf 891787499989942280) (lf 3244363) (lf 3244363)))) (node (node (node (lf 900799099506311300) (lf 85771235328024) (lf 7969741118750436147220) (lf 900799099506311300)) (node (lf 97318390292621) (lf 1117009263874179096) (lf 97318390292621) (lf 97318390292621)) (node (lf 184723389923344) (lf 136347495776314) (lf 184723389923344) (lf 184723389923344)) (node (lf 1728691) (lf 138001058709546) (lf 1728691) (lf 1728691))) (node (node (lf 3422773267) (lf 981879286095626284) (lf 7969885237237047148570) (lf 3422773267)) (node (lf 105015642841239) (lf 10469851164) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691760790363645214744) (lf 1035937872572366920) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1148555360443547838) (lf 1130534362850115672) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 981871590655615114) (lf 14228217940) (lf 972878686393663536) (lf 981871590655615114)) (node (lf 869299194305118384) (lf 136350985551916) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 1035947768177016922) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 738665112659066888) (lf 3260715) (lf 3260715))) (node (node (lf 8338730055520019054755) (lf 85767678558232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 981884780365398070) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930564976683) (lf 1130500273425743892) (lf 59930564976683) (lf 59930564976683)) (node (lf 3178841) (lf 6124985642184786214924) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 7231790286609372577804) (lf 548869)) (node (lf 6778363941) (lf 1116978477548142616) (lf 6778363941) (lf 6778363941)) (node (lf 57729259970569) (lf 1144014369366655030) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261609034) (lf 1130514567077117972) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1138699) (lf 3892510731) (lf 7010555462912068419604) (lf 1138699)) (node (lf 103915728511141) (lf 7114244120) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712329) (lf 900825484362317888) (lf 1712329) (lf 1712329)) (node (lf 8523817079) (lf 1130517867088445482) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 828753601907441700) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 8412670146501176623132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 9372062992111659581512) (lf 16711885013) (lf 16711885013)) (node (lf 3252619) (lf 5534653800828964536328) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069837) (lf 15301959780) (lf 7969885249331675054128) (lf 51129237069837)) (node (lf 5033746499) (lf 954857686116761644) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1117018059967381604) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 7231871349203642138632) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3424615) (lf 6272640659568023879692) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 981884780365135896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972891882211819716) (lf 981890277923356730) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 69826438291535) (lf 1130525562327777302) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293049477) (lf 126453166161944) (lf 8191246162823429537812) (lf 95118293049477)) (node (lf 3154468903) (lf 94568469331996) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 954868681233039424) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 138002266783818) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 109960223064122) (lf 1071957877390688292) (lf 85771907383428)) (node (lf 11585104751532957909018) (lf 9371972895929856196636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245066955) (lf 14630600794) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 7231790284410349322248) (lf 3195149) (lf 3195149))) (node (node (lf 14832345229) (lf 1144030862041055243) (lf 111063023288394) (lf 14832345229)) (node (lf 11953940559313576148996) (lf 9372062976718496792620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134568224772871192612) (lf 1103490769484300296) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3473723) (lf 7305703361494888349704) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9463472261) (lf 3539315) (lf 6051207677487115059220) (lf 9463472261)) (node (lf 7046832137) (lf 105558888153112) (lf 7046832137) (lf 7046832137)) (node (lf 119860392116362) (lf 14630469690) (lf 119860392116362) (lf 119860392116362)) (node (lf 15973613744) (lf 1130494776941264932) (lf 15973613744) (lf 15973613744))) (node (node (lf 1695883) (lf 954848891969896476) (lf 7231871356900223533078) (lf 1695883)) (node (lf 450611) (lf 10469457948) (lf 450611) (lf 450611)) (node (lf 121510599237829) (lf 13422477384) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056411) (lf 138001460822078) (lf 2056411) (lf 2056411))) (node (node (lf 819742003734659206) (lf 126453166161978) (lf 936849888703545382) (lf 819742003734659206)) (node (lf 69823216705567) (lf 11543199788) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810589) (lf 116555346788436) (lf 1810589) (lf 1810589)) (node (lf 3211543) (lf 7674521149379438624776) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 1144034160575987719) (lf 936856481612562500) (lf 12819095703)) (node (lf 1630279) (lf 8412580088802280210486) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 1130493675819008012) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260741) (lf 8781505937789120135176) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122439) (lf 3506557) (lf 7969732111551181389844) (lf 1122439)) (node (lf 11476942986) (lf 14630469656) (lf 11476942986) (lf 11476942986)) (node (lf 16040730831) (lf 139646433148986) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 138001058676774) (lf 2007251) (lf 2007251))) (node (node (lf 1187977) (lf 864785695783780396) (lf 6272640667264605274138) (lf 1187977)) (node (lf 65425170161687) (lf 900805693153017884) (lf 65425170161687) (lf 65425170161687)) (node (lf 1777753) (lf 109958277021768) (lf 1777753) (lf 1777753)) (node (lf 69826975227967) (lf 1130517869235929162) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 32437539397651) (lf 13422878792) (lf 972868785957175334) (lf 32437539397651)) (node (lf 175926223028272) (lf 8412616112101741101100) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967087321) (lf 1117012562409111638) (lf 14967087321) (lf 14967087321)) (node (lf 3440925) (lf 693629116385280008) (lf 3440925) (lf 3440925))) (node (node (lf 3422904355) (lf 136348770959466) (lf 999917871512141912) (lf 3422904355)) (node (lf 1646665) (lf 126456051843126) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 1130525561656688652) (lf 7047274597) (lf 7047274597)) (node (lf 3211601) (lf 909801898499457032) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244383) (lf 7969660049559096819724) (lf 77978150488493595035746308)) (node (lf 6778298373) (lf 954857684640038936) (lf 6778298373) (lf 6778298373)) (node (lf 57730333745161) (lf 8486529194683838267446) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 1130488178931875862) (lf 1941613) (lf 1941613))) (node (node (lf 614411) (lf 1105944) (lf 882806691967041556) (lf 614411)) (node (lf 103915460010125) (lf 119853881704472) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 1130534359763107882) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 900819990360948790) (lf 747687705076613156) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 981870486714236956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 126458065109076) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 6272523563778688778248) (lf 3326211) (lf 3326211))) (node (node (lf 10478164980977407000588) (lf 1138794) (lf 909831590682116158) (lf 10478164980977407000588)) (node (lf 15235326147) (lf 1116987273641639980) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1130484879457419272) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 7969741112153366380552) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 7305658327697637818380) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 105557411708952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972891882211819656) (lf 1144019866924613690) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114718439) (lf 1130494776270176282) (lf 17114718439) (lf 17114718439))) (node (node (lf 774704907479523466) (lf 139647305891864) (lf 999880488116797460) (lf 774704907479523466)) (node (lf 7449468967) (lf 819740897981153308) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 1026926274868330560) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307046488) (lf 138003206307928) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 954848892909928580) (lf 1138746) (lf 936838889426518052) (lf 954848892909928580)) (node (lf 12953559197) (lf 1144000075715657756) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029675162) (lf 15301689444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 7969660047360073564168) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 126452897726550) (lf 118759604682840) (lf 4228112411)) (node (lf 125907571876035) (lf 954863182198292534) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260004) (lf 1130517864806744072) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244351) (lf 882806691161735176) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 828744804740546580) (lf 10000375941)) (node (lf 1400875) (lf 105560230330392) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 16643981370) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 138001058660388) (lf 974931) (lf 974931))) (node (node (lf 927828394321723526) (lf 85771235803164) (lf 747680008495218710) (lf 927828394321723526)) (node (lf 3959873587) (lf 1026906483658801180) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 13422641224) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 208915397443676) (lf 1103500669115629636) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 819742003734659206) (lf 136347495383051) (lf 1071957877524906022) (lf 819742003734659206)) (node (lf 96114251527134608588390430) (lf 94565114003500) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451407) (lf 8486484175180238897236) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 8781325793804024987656) (lf 3326231) (lf 3326231))) (node (node (lf 1302685) (lf 1035953267949748324) (lf 909835983359918150) (lf 1302685)) (node (lf 98530627489893313900199942) (lf 109963377180726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 1130500272888872972) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 7969876220142187741192) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3408255) (lf 6494001592850987663380) (lf 1122313)) (node (lf 59926672416811) (lf 16643981336) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972615) (lf 1144034160575987770) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 1130514568285077542) (lf 2023635) (lf 2023635))) (node (node (lf 1712273) (lf 11543085067) (lf 7453232287984164061210) (lf 1712273)) (node (lf 105015777091763) (lf 9150485866255372320796) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882121) (lf 8486484168583169130568) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902529086) (lf 1130534361910591562) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590831888008332066826) (lf 109960491614280) (lf 7453277332776530870314) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 9371846803936382615596) (lf 106115691389105) (lf 106115691389105)) (node (lf 1827033) (lf 1144039658134208598) (lf 1827033) (lf 1827033)) (node (lf 3227943) (lf 828752500516749320) (lf 3227943) (lf 3227943))) (node (node (lf 12013838499) (lf 774704900767711256) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 954863182332723254) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 1130534357749841932) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375445) (lf 8191327221019652587528) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 6051207673089068548108) (lf 1335429)) (node (lf 125355869642914) (lf 94565113888792) (lf 125355869642914) (lf 125355869642914)) (node (lf 110514274869385) (lf 1035927976967716918) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941733) (lf 1130500273559961622) (lf 1941733) (lf 1941733))) (node (node (lf 1663115) (lf 116557561364504) (lf 999900282278887444) (lf 1663115)) (node (lf 8707655931444491223180) (lf 1144039658134208536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 119859653066816) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 1130514568956166192) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946329107) (lf 100064618528822) (lf 7010555471708161441828) (lf 1946329107)) (node (lf 136352328261814) (lf 1116978477548617756) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909905995) (lf 14630469718) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 8190984947447971807240) (lf 3547567) (lf 3547567))) (node (node (lf 12684861595) (lf 17046790270) (lf 891820490707484740) (lf 12684861595)) (node (lf 14161633475) (lf 8486529189186280128556) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 1130494775062216712) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522869) (lf 6494019600652427411464) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 7453250294686092181516) (lf 2483101701)) (node (lf 2617548809) (lf 5771837464) (lf 2617548809) (lf 2617548809)) (node (lf 58829979607107) (lf 981894675969933370) (lf 58829979607107) (lf 58829979607107)) (node (lf 139654017630414) (lf 1130507970409906202) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 647185) (lf 85765799510027) (lf 8191048005539336503318) (lf 647185)) (node (lf 3288702993) (lf 7822239228152575868956) (lf 3288702993) (lf 3288702993)) (node (lf 51132995510293) (lf 8486484164185122619456) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531563521802424) (lf 16845832296) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 47830433718291) (lf 9328836666) (lf 828759099599880230) (lf 47830433718291)) (node (lf 35738356244535) (lf 7379517379178834346028) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 136354877866086) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 6051207670890045292552) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 136348770959446) (lf 7674737355146901635140) (lf 6375858207)) (node (lf 125907571875973) (lf 1035927976698921014) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 134699302060040) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 972878683709308936) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 6125012668180596998164) (lf 13221666949)) (node (lf 58827831861283) (lf 954873077803057176) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989323) (lf 1026937269984591930) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 1130517866685792292) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 1035913685531148316) (lf 891813891356016662) (lf 5435957261)) (node (lf 20669939732) (lf 105563585773596) (lf 20669939732) (lf 20669939732)) (node (lf 52232775721031) (lf 8043735289215570313288) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 1130514570432561222) (lf 2007277) (lf 2007277))) (node (node (lf 48929945329673) (lf 139647305891898) (lf 7674728331454972461094) (lf 48929945329673)) (node (lf 140200686117023) (lf 105564659515436) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070927) (lf 9150611997831264501844) (lf 14967070927) (lf 14967070927)) (node (lf 3162395) (lf 6493947543058389352456) (lf 3162395) (lf 3162395))) (node (node (lf 1581213) (lf 1144039659006836836) (lf 936857581124190278) (lf 1581213)) (node (lf 98531217821735768159698950) (lf 8412616117599299239990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 1130507969470382092) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457353) (lf 7674737322161552801800) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899151881) (lf 136348770959367) (lf 7305658332095684329492) (lf 4899151881)) (node (lf 11068532859376786292772) (lf 1026937269984591896) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 126450951569466) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 1103512761730449446) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 94563771711499) (lf 8191210137324945391642) (lf 1812111379)) (node (lf 101717107859607) (lf 119857237147676) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 8486529204579442917448) (lf 48933972287513) (lf 48933972287513)) (node (lf 140203773386943) (lf 1130534362313244752) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407194820755) (lf 1117002667811340360) (lf 891806191687614506) (lf 120407194820755)) (node (lf 12953559225) (lf 125355869110316) (lf 12953559225) (lf 12953559225)) (node (lf 1810641) (lf 8486529214475047567450) (lf 1810641) (lf 1810641)) (node (lf 3457321) (lf 7453223270889304653832) (lf 3457321) (lf 3457321))) (node (node (lf 15235080355) (lf 900805692213133336) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 954863183674900534) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757368004680) (lf 1130493676355878932) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490133) (lf 5534689831825006821388) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 6125012663782550487052) (lf 1335431)) (node (lf 125355869642884) (lf 900819985864507416) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013061) (lf 900825483422728250) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438324327) (lf 1130511268676403222) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887580933094851559428) (lf 119856096296984) (lf 7969876226739257507860) (lf 9887580933094851559428)) (node (lf 3288719403) (lf 1144050653250650136) (lf 3288719403) (lf 3288719403)) (node (lf 102157552558725185994768402) (lf 136352327729216) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130743) (lf 1130534360165761072) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704491029) (lf 100064618692662) (lf 792723701350400036) (lf 5704491029)) (node (lf 34638576115755) (lf 981870487788011548) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357961242) (lf 16643981398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 6272559592575707807752) (lf 3227913) (lf 3227913))) (node (node (lf 10537312397) (lf 981901273039798283) (lf 972886383511928902) (lf 10537312397)) (node (lf 55531042021443) (lf 9150620983040286703660) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930162274341) (lf 138001058430984) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522871) (lf 7453250292487068925960) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 101164465848332) (lf 4630618117)) (node (lf 7046750217) (lf 139646432919576) (lf 7046750217) (lf 7046750217)) (node (lf 99740291233317385788735498) (lf 1117002666804314170) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906513073) (lf 1130517866014703642) (lf 15906513073) (lf 15906513073))) (node (node (lf 1187975) (lf 900805696441352220) (lf 6493992586751244533782) (lf 1187975)) (node (lf 11879686289) (lf 9150404801462079504412) (lf 11879686289) (lf 11879686289)) (node (lf 12544200348022960848916) (lf 9371972915721065496640) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007723) (lf 1130514569895690302) (lf 1007723) (lf 1007723))) (node (node (lf 84023517438318590189256710) (lf 125351036928007) (lf 855785095410728998) (lf 84023517438318590189256710)) (node (lf 69823350956087) (lf 8043600165833586163756) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810651) (lf 139654620758136) (lf 1810651) (lf 1810651)) (node (lf 3195157) (lf 828744803935240200) (lf 3195157) (lf 3195157))) (node (node (lf 1826975) (lf 1035947770123173978) (lf 7674755369545411149892) (lf 1826975)) (node (lf 1026930679425286276) (lf 7379562420672666271798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 56631493189671) (lf 1130484879725854732) (lf 56631493189671) (lf 56631493189671)) (node (lf 3547567) (lf 7305766411889671651336) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3391869) (lf 7231862348601457147924) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1117002666804314136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 1144030862041055290) (lf 7449862223) (lf 7449862223)) (node (lf 13651140118577370775602) (lf 1130496976098770982) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 9731940489) (lf 819749699509993516) (lf 8191210135125922136086) (lf 9731940489)) (node (lf 34638307680295) (lf 864776897476165660) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426780905495) (lf 9371900862525073948744) (lf 65426780905495) (lf 65426780905495)) (node (lf 1941693) (lf 1130525565549002822) (lf 1941693) (lf 1941693))) (node (node (lf 1261056275853262856) (lf 1035933476740448320) (lf 7969885243834116915238) (lf 1261056275853262856)) (node (lf 139650863194270) (lf 109962706092076) (lf 139650863194270) (lf 139650863194270)) (node (lf 17114587295) (lf 9372062998708729348180) (lf 17114587295) (lf 17114587295)) (node (lf 3293467) (lf 7453178234893030866952) (lf 3293467) (lf 3293467))) (node (node (lf 2617548835) (lf 1144040758250029158) (lf 1071965570348154950) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 116560447045686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 1130514566540247052) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260747) (lf 8781541966586139164680) (lf 3260747) (lf 3260747)))) (node (node (node (lf 900799099506311300) (lf 94560952975371) (lf 747678908983590932) (lf 900799099506311300)) (node (lf 130304007577771) (lf 1144030862041055256) (lf 130304007577771) (lf 130304007577771)) (node (lf 1513254010252492816) (lf 139646433312826) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 9224480056518695862450) (lf 1130507971483648042) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570256915) (lf 1026915282100977708) (lf 936833391868379162) (lf 5570256915)) (node (lf 100617327796375) (lf 136349911810076) (lf 100617327796375) (lf 100617327796375)) (node (lf 103972048106303450790821912) (lf 9150620998433449492552) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1148555359906676926) (lf 138003608305758) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 981870491076804746) (lf 1106006) (lf 101166881767472) (lf 981870491076804746)) (node (lf 1597507) (lf 139649520484396) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 9371981937213971415130) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 6272640657369000624136) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 981870486713761816) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1026920777310191670) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076801099) (lf 134702523645972) (lf 61030076801099) (lf 61030076801099)) (node (lf 3277145) (lf 6272559594774731063308) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286739) (lf 3490139) (lf 7305577262904345001996) (lf 286739)) (node (lf 827429) (lf 1144000075715018776) (lf 827429) (lf 827429)) (node (lf 57730333810761) (lf 8412697182392592056374) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261609002) (lf 1130517865612050452) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 106507) (lf 9328607256) (lf 7305703368091958116372) (lf 106507)) (node (lf 97318390243469) (lf 136347495612440) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399313) (lf 8043681241621995257920) (lf 14027399313) (lf 14027399313)) (node (lf 8121147495) (lf 1130522265135022122) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 1144008871808172043) (lf 7305658340891777351716) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 8486457122796149047324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762026697) (lf 14227783764) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260675) (lf 5682227753418909384712) (lf 3260675) (lf 3260675))) (node (node (lf 1279038238836817932) (lf 15435874315) (lf 891809490222497840) (lf 1279038238836817932)) (node (lf 13356277955) (lf 9150539918246993887276) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 1144039658134257764) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 7305658325498614562824) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3457383) (lf 6494001588452941152268) (lf 1335443)) (node (lf 127005875298467) (lf 100062672109592) (lf 127005875298467) (lf 127005875298467)) (node (lf 7969930299079227113608) (lf 1026926274868150330) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13503516619794991923246) (lf 137998776467478) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6346382602072256233604) (lf 7113736203) (lf 891794097059708948) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 7822194192156302082076) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 9150539929242110165056) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264484952) (lf 134704134553680) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 954848892909928580) (lf 109955995090955) (lf 882795693897973796) (lf 954848892909928580)) (node (lf 11585104751532957843482) (lf 1035913683316555804) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610245066907) (lf 136354072559706) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7305577260705321746440) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 119855827861590) (lf 972891881070067792) (lf 8117414155484147122316)) (node (lf 97926681115941660810297348) (lf 864791188308705334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134568226422339960868) (lf 1130512367248523272) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3506491) (lf 7969786148149640167432) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 6124994653782087483412) (lf 10000343173)) (node (lf 1333091880531165192) (lf 981890277923356696) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 981897982089117834) (lf 15301640250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15839396016) (lf 1130496975964553252) (lf 15839396016) (lf 15839396016))) (node (node (lf 1302663) (lf 954848888546885643) (lf 7305658333195195957270) (lf 1302663)) (node (lf 483379) (lf 954848888547131420) (lf 483379) (lf 483379)) (node (lf 119311307415701) (lf 119860189937736) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 1130534361105285182) (lf 1007725) (lf 1007725))) (node (node (lf 86871553228934) (lf 9060565050) (lf 972878685722574886) (lf 86871553228934)) (node (lf 69823216672815) (lf 981879282807029804) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832803997) (lf 1117009263874195540) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 7969669054559328321544) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 1144034161180262490) (lf 8191327254005001420868) (lf 14966579351)) (node (lf 56630687899719) (lf 8486367065097252634678) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 1130494775330652172) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342661) (lf 7305793433487435923464) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3539325) (lf 8191093040436098662420) (lf 1237127)) (node (lf 1417261) (lf 15301640216) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1026940568519524410) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 1130507971215212582) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 900814492534374444) (lf 828753601236353050) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 8043681221830785957916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 1117002666804428872) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975096895) (lf 1130522267282505802) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 50031738724379) (lf 13422911560) (lf 828759099868315690) (lf 50031738724379)) (node (lf 21475369022) (lf 8486403088396713525292) (lf 21475369022) (lf 21475369022)) (node (lf 14967087313) (lf 1144034160575987798) (lf 14967087313) (lf 14967087313)) (node (lf 3490077) (lf 6125057697579801018376) (lf 3490077) (lf 3490077))) (node (node (lf 6644129827) (lf 139647037456490) (lf 6644129827) (lf 6644129827)) (node (lf 44535120453701) (lf 12214681654) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 134699570495500) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244369) (lf 7969930263337716285448) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 8191020978444014092300) (lf 1106053)) (node (lf 125905692565667) (lf 94563771711512) (lf 125905692565667) (lf 125905692565667)) (node (lf 99135754527523827993837576) (lf 1026920777712959542) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315742821) (lf 1130493676490096662) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155211) (lf 196619) (lf 891813891221798932) (lf 1155211)) (node (lf 130303739076749) (lf 1144034160575987736) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 9371846814931498893376) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 138001058758704) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 12214951990) (lf 6494019616045590200356) (lf 14161240211)) (node (lf 136902151184567) (lf 1026906483659030556) (lf 136902151184567) (lf 136902151184567)) (node (lf 52233044189259) (lf 14227947604) (lf 52233044189259) (lf 52233044189259)) (node (lf 3350935) (lf 6493884492663606050824) (lf 3350935) (lf 3350935))) (node (node (lf 1279072873654419468) (lf 16643981319) (lf 936853188446388286) (lf 1279072873654419468)) (node (lf 13624729795) (lf 8412697176895033917484) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 1130485978969063432) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424565) (lf 8191102041038283653128) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3441003) (lf 7453232280287582666764) (lf 1089541)) (node (lf 126456052375686) (lf 109955995090968) (lf 126456052375686) (lf 126456052375686)) (node (lf 972891882211803272) (lf 13422362682) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040911055) (lf 1130496975293464602) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907278172292) (lf 774704900767711243) (lf 6125012669280108625942) (lf 774704907278172292)) (node (lf 7449600047) (lf 7084369465202851627036) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076869) (lf 105560230510656) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775325369) (lf 134705074077790) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 116558702747780) (lf 116553870163979) (lf 6494019617145101828134) (lf 116558702747780)) (node (lf 12684992669) (lf 9372062967922403770396) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 136354743648356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 8191020976244990836744) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 126450683002891) (lf 122058139566174) (lf 6375596059)) (node (lf 125908377182403) (lf 100061329965110) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 1103500665089097736) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277119) (lf 891813890416492552) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 7010438369321756573716) (lf 11074117765)) (node (lf 58826892337187) (lf 1116998268757737496) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376005711) (lf 17046683706) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 1130507971080994852) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 981870486713761803) (lf 6494019608349008805910) (lf 1187857)) (node (lf 12282388643) (lf 85769020981276) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 136352864600136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056429) (lf 1130525565414785092) (lf 2056429) (lf 2056429))) (node (node (lf 13745439023113) (lf 136348770959418) (lf 7305766428382346068006) (lf 13745439023113)) (node (lf 96114251522628260181950494) (lf 1116987273641410604) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913148743045081579550) (lf 981901274113589332) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408153) (lf 6051225685288554807304) (lf 3408153) (lf 3408153))) (node (node (lf 1581215) (lf 125351439925259) (lf 8781560015069509140550) (lf 1581215)) (node (lf 98531217785703672605851654) (lf 7822320307239519846454) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 134702523580428) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 8191237149027105013768) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1677795333) (lf 3441023) (lf 828753600833699860) (lf 1677795333)) (node (lf 24741897609229) (lf 17046683672) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1035953265466703930) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 1130517866820010022) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 11543863340) (lf 7969741122048971030554) (lf 14027202705)) (node (lf 101717107957927) (lf 9371846795140289593372) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106505241) (lf 981894677043822664) (lf 48934106505241) (lf 48934106505241)) (node (lf 14093884496544902398014) (lf 1130525566220091472) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85232590957989897477251082) (lf 981894679258415176) (lf 7969786166841337839658) (lf 85232590957989897477251082)) (node (lf 12953575609) (lf 116559775957036) (lf 12953575609) (lf 12953575609)) (node (lf 1827025) (lf 126450951569494) (lf 1827025) (lf 1827025)) (node (lf 3260711) (lf 7010501413119470108680) (lf 3260711) (lf 3260711))) (node (node (lf 15235063971) (lf 819740897712504856) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 8043735279319965663286) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032805) (lf 1130485979774369812) (lf 8121032805) (lf 8121032805)) (node (lf 3391829) (lf 972852293282758664) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 6124994649384040972300) (lf 1597573)) (node (lf 1026915284114751620) (lf 1116987273641295896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 9371981917422762115126) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941677) (lf 134702523662358) (lf 1941677) (lf 1941677))) (node (node (lf 1155085) (lf 9060401176) (lf 101165002719252) (lf 1155085)) (node (lf 8707709976289488486540) (lf 126450951569432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151171) (lf 125357211287616) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 1130517867491098672) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946361877) (lf 100064886964278) (lf 7305703376888051138596) (lf 1946361877)) (node (lf 16644513974) (lf 1144000075715493916) (lf 16644513974) (lf 16644513974)) (node (lf 52232909905947) (lf 15301640278) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 5534689829625983565832) (lf 3383707) (lf 3383707))) (node (node (lf 14832345243) (lf 116557292945492) (lf 936856486981271620) (lf 14832345243)) (node (lf 15235375299) (lf 9150611975841031946284) (lf 15235375299) (lf 15235375299)) (node (lf 59930162520133) (lf 1130496974085505032) (lf 59930162520133) (lf 59930162520133)) (node (lf 3359031) (lf 828755799051681800) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 7969759128750899150860) (lf 4630585349)) (node (lf 7046750245) (lf 119852807700504) (lf 7046750245) (lf 7046750245)) (node (lf 12175256455500754599946) (lf 1026930672914726970) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960209) (lf 1130511268944838682) (lf 16040960209) (lf 16040960209))) (node (node (lf 647199) (lf 85771235573788) (lf 693636812966674454) (lf 647199)) (node (lf 4362477585) (lf 819740899860201500) (lf 4362477585) (lf 4362477585)) (node (lf 12544200349672429731908) (lf 9371927879724791709760) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905573990584) (lf 138004682702958) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 47830836387863) (lf 119855827861562) (lf 7305703377987562766374) (lf 47830836387863)) (node (lf 35738356244527) (lf 100067101294636) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869909) (lf 139653412798566) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 6124994647185017716744) (lf 3293455) (lf 3293455))) (node (node (lf 1302683) (lf 139646433148939) (lf 7969885260326791331908) (lf 1302683)) (node (lf 125908377182341) (lf 100062672142390) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 137997836943368) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408193) (lf 999900281473581064) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 6125057704176870785044) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 109956934729752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 1035944469373550650) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 1130525563267301412) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 85769020735499) (lf 936849887629803542) (lf 3288473609)) (node (lf 169328146415636) (lf 7822284264148849655836) (lf 169328146415636) (lf 169328146415636)) (node (lf 52232775720983) (lf 8412670170690432434248) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007261) (lf 1103496271203270726) (lf 2007261) (lf 2007261))) (node (node (lf 1261021641035644936) (lf 12886040640) (lf 7969876236634862157862) (lf 1261021641035644936)) (node (lf 140200551833759) (lf 8412580083304722071596) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114587355) (lf 9371972926716181774420) (lf 17114587355) (lf 17114587355)) (node (lf 3195163) (lf 828747002958528520) (lf 3195163) (lf 3195163))) (node (node (lf 1581201) (lf 126452897759334) (lf 8191327255104513048646) (lf 1581201)) (node (lf 127007083520195) (lf 8486403093894271664182) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846502) (lf 1103490769752735756) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490121) (lf 7969885227341442498568) (lf 3490121) (lf 3490121)))) (node (node (node (lf 79791760533807327459983364) (lf 85770966892568) (lf 7453232284685629177876) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 1035944469373550616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1513254010252492816) (lf 1117019159478976570) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859795) (lf 1130534359494672422) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 94567328825388) (lf 7674728324857902694426) (lf 5570207763)) (node (lf 135802102669479) (lf 125354795368476) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 9150611991234194735176) (lf 66526426865689) (lf 66526426865689)) (node (lf 1148555360443678942) (lf 1130525566756962392) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 711654513434574986) (lf 1117002668079775816) (lf 972870984980430890) (lf 711654513434574986)) (node (lf 12953559217) (lf 126455380754476) (lf 12953559217) (lf 12953559217)) (node (lf 1777873) (lf 1026940568922259546) (lf 1777873) (lf 1777873)) (node (lf 3195179) (lf 7969732104954111623176) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 10469212184) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 9150539923744552026166) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084363) (lf 1130494775867523092) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539285) (lf 5682263784414951669772) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3506533) (lf 828747003226963980) (lf 1597575)) (node (lf 1368103) (lf 12214255640) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 12885426234) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076833871) (lf 1130512368188047382) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9887652990688889487364) (lf 125351036649483) (lf 882786897804951572) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 6715389547731715719196) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 954868679890862144) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 138001461477438) (lf 17114783975) (lf 17114783975))) (node (node (lf 83418980732527781374738436) (lf 100064887128118) (lf 855785095276511268) (lf 83418980732527781374738436)) (node (lf 34638576115739) (lf 9150566931048665137180) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357895706) (lf 17046683734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 6493920521460625080328) (lf 3260681) (lf 3260681))) (node (node (lf 12684861589) (lf 1026937269984591883) (lf 999907981276201030) (lf 12684861589)) (node (lf 55531042054213) (lf 9371981911925203976236) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568226422340206660) (lf 1130507969201946632) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3359035) (lf 8191120055436793167880) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 7969885229540465754124) (lf 2483200005)) (node (lf 3288637449) (lf 900825483422728216) (lf 3288637449) (lf 3288637449)) (node (lf 981897982089117834) (lf 1144024264971190330) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15973843152) (lf 1130525562596212762) (lf 15973843152) (lf 15973843152))) (node (node (lf 1302673) (lf 900805696709787676) (lf 828752501456273430) (lf 1302673)) (node (lf 12953460881) (lf 9371765730346996776988) (lf 12953460881) (lf 12953460881)) (node (lf 12544200349672429617172) (lf 1144019866924957760) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1007707) (lf 1130517868430622782) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546404981246148614) (lf 125351036928011) (lf 882806693175001126) (lf 84023517546404981246148614)) (node (lf 34638576148527) (lf 8412535047308448284716) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853205) (lf 981901273039814740) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 7010438362724686807048) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 1035947770391609434) (lf 909834883848290372) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 1130485979237498892) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 7453340364479616499720) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3416479) (lf 7305649324896429572116) (lf 188423)) (node (lf 94569476931722) (lf 1144024264971190296) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448523) (lf 119852807929914) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 1130500274633703462) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 94561892663303) (lf 936831192845123606) (lf 1187981)) (node (lf 34638307680279) (lf 9371810766343270563868) (lf 34638307680279) (lf 34638307680279)) (node (lf 103367511432038939215151174) (lf 981894675970048072) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1810621) (lf 134703462809670) (lf 1810621) (lf 1810621))) (node (node (lf 1261056275853246472) (lf 105560230330379) (lf 891803992664358950) (lf 1261056275853246472)) (node (lf 1144019871287656606) (lf 7822320301741961707564) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202699612367) (lf 1026940568519524438) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326235) (lf 7674539163777948139528) (lf 3326235) (lf 3326235))) (node (node (lf 2885984291) (lf 1144040757645852683) (lf 936859780147445834) (lf 2885984291)) (node (lf 1035937878814244998) (lf 12214517814) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 1103496267310956556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293515) (lf 7674755336560062316552) (lf 3293515) (lf 3293515)))) (node (node (node (lf 109960357789828) (lf 94567328481304) (lf 828755799856988180) (lf 109960357789828)) (node (lf 103915460059301) (lf 119852807929880) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448521) (lf 1144050653250650170) (lf 14027448521) (lf 14027448521)) (node (lf 2040053) (lf 1130511270018580522) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 1026915279751708683) (lf 972862188887408666) (lf 10134659219)) (node (lf 105015642742935) (lf 139648446742556) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601495359512) (lf 9371981927318366765128) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9408965512754617893054) (lf 1130534363252768862) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 981871590588432522) (lf 1138774) (lf 1071957878195994672) (lf 981871590588432522)) (node (lf 4765294659) (lf 954857684774584364) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1117012562409242714) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 6494001586253917896712) (lf 3326251) (lf 3326251))) (node (node (lf 303139) (lf 1026906483658555416) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 1035927976699150390) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076801067) (lf 138001058529300) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342681) (lf 6493920523659648335884) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p35380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49046d353738c0239b29b8c6c508ae116c9b7ce6d248239aa9b6c05f01724c240a0536b8d8a1b0c26d85631ce14da606d80b8a6cf0b4c0fa8324a6cb21ac3cf536381960d829b0c6c526bf0254221535d85a64d6e94486a8a6b3158c74440ab811e02aa9abc6cf0c814d5626b8d629b8b09a46e25353808e48ba9a8c6c30cea19a40dd92cf06120d829a7ce6d0b7e3b529a6c8590e494d2e3628e2d1c7616fc9208e38a3f3197436691f910794b1632e92c5102d4d260719347809e029a9a2c76b268721643bb5341883201ea99fc46d26414cf605c809d26771cbc42b8722a673023c02280a6a66f1b4c3688045008e069a993c45f264d4cd622b845b1da91c3e3e980b90e1e1ce2382c70526671ccc05c533181720f3c399932f908e1f32996c06100c639aa995c1db04c94ca695f8eb0a64f023c992c6c508854c8e1c284db07a94c8636286c30ac54c7e0138264a63b1b1422b845b26373a549208e92a62f18041c2851908794aee04892ba9207490476e470b8e164b9496192cf120639ea97cc45108ba3a142b78e889ba303c407c92cb1c5d240e98b92d70e164b3c97286c303760d741b082ff1ba2386403492f90356017c069826b06c60aa404589032636033422482b8a6371b3c98cc0ed0c85240e04a89030c023a9297cc0691c664a6c96a8013004e074403c821325f14c5e9678e8ea5ff011c03c52fb88be0332385c06925f607a497f81bb0e154c564238746a62701a403c53098e8e211c3995307a45604ea3c4c7891b391c2e06f92fb03d2013c04792f500d24b5c361835d06c203341b182ff25d64c1c133930b04564c4c747844900d219c433485d508c20f6403e8e1900be1c2a3c4c2451d691c2e1519309057302e439b82b90e161e22989ce19035638ca988c56f0c854c3e9868e3f03663832986c1ab035e3892985c089011638ba984c0db01ae36b2983c1e9009e084a97dc1bb25f54ade047819d256d1d0e42b8742a5f71b0c1b082f125f6011497c5305808a02aa95cd2b90e314c0e26d8140a60301a497fc2f104514bf641a875aa5f701a4361836105e2037c03c92f99c9a4bde747823f1b394bd60f88264a5e716d41ea52f18d860db4178835aa5df023c05452ed835604ea975c19325a94ba696c92e4a5cf21643ab52e58da61b3c14b829b25c3024c97052e385364b860f58264a5bf11a42b147c990ae1f2296ec75725b7216439852d983761b0c1b8835ca5af4b3c75b52d58d8a4b4e048817aa56319d4334806700d20c2495852d1817e0b02967c6c303760dbc1ae52cd81ba01e2965c1c125354b263a188570e314b1e42c873ca58b21ac41e52c381260982911c09524454b060228078905b217c41652bb8d8a4aea10ec56f1dfd085610a801504394afe36182f306de0d6a95ec5631dfd4aee083817ea573215c39752b7809a029a95ac6c508b21154959cee324823bb2958c6c3018e0d82957d2a91cb54ab636192ab817e0d82954c1e904514a9e263812aa54b1b3c33886610092012c2d852a38d0a1bb48f986a6a54301ac1c383dea53f00ac10951ff809647fa42dc85b0d994a760728078a5371b1494cc09102fd4a5e2368562a52b11b42bc52758d8618d4065835c8f3b18b437c47158e2a1e720fad2750f3d07ce0f981f50cf94a4e33f85070d614a4625c87f50d561c4e3898852a51f059c0c4528d8d0a49e2930d2610f3d4a2e16a928990964a1e42f878c8e23213438887b906c94a163f18478a5071a7433f830f0d654a0634983c709bd49fe23a8642a4fb1a7433f830f0d6907b60f6802c8e2f1c5c3da46ef8d221bba93dc7170f6a0d9a3cbc86b0f2d49e635d86ee8f1f1e3c1b387110f7149de434927590d61e2a939c2d503df1b340f7878ea4e304e4174526f858a088c173484190821972936c7650fe3213c3f84801900221ac3b0526b8d861a6437c4f579f563e5c1908f56a4d31e4c0af87538e261d4a933c07509de3d1a932c67f0d361acc1b68644a4c721ac400526190d6212292fc0eb0581497633f86b08fdb1fb43fcc86b0ff1495692a867ca4b71d9492cc84f0f1d495e15f80cca4ab009c014858ea4a70cb437052518d0216ac36d84caa49f1a4419e82e6a49b123c25b524b802600a41dd524980aa0f0a12fc09303d6097a923c065248b039c03c524386562d12920c09508ce0e3c223523f81fe049291ecd110bde342a91dd23b1fce0fc47eb523ba4663fac1fa8fd4a47304940138218a46f1b0c91ac32b0dc148ce20383ef1fb548c603583daa45f0194072807aa45b1f3c915c8350e9148a606280c90059489e366881b03df213c43041ed83da07bc33e522580d6119c1ed522388d2111a910c06b0d621a6c1f1521f81ca06e40ec521d88e2033290dc44b08f54866072921780ca01e290ac0e524270194210807aa42315bc90246b78a121ada907c67f0d6d48363618c7ca41711dc3e4920990ae1f8a903c5750dc148166d485191b65480e2b486e0887f02541c4843ea40311840358411070e0f728ffc06501d2107c03d443f88be10fa8fec46108320f6a8fdc6cd06ca217442f87b6a3f321ac42d51f78d5216848fac84b1033217c40c454d8d7e153429184570dd5121e23f8487019947ce42491f190d621a28f7c68909e21aaa8f6c68b0d5547ae25084a3005947a632782d2a3cf1b0416683350645) (ReplayFast.packedGroup 6 0x4b6497b449b86761c5a24cc7790eee211c42c87030e6202e42a684990936003238bc2c7260e0c9411f871680ff217c3d0406f80fe37c49e5806f27894e9e9dc9245858e4a2a037c07f1be201bc3c6c065008e4912037cd9100de4e9c037879f0cea19a43c68caf86f20c1a3c6c06f0f3e19d4334878d150b0de4182406f80de4ed43c6c79f05ea38ca037d3c725b21e3403780711c6a2a1402e807f1be24ea407582c104ce32bc0ec85770ada06040ce8e3d1c7e370c227847d010e026c9eac7e927a71ecc3964caf9c1a06c436180c3037a4bd471f8e2f26160a9c9e98e3909b632bc631833b1ae54f4e034879f05b61b149208e3b08aa02e439887330e6e216442388110eee1f643a3883704b2076c0058007045610f40a085b50ba2152c3158e42950b1b0c03a878d06ba07245428e3e8f1b38d4361878ca7a301ac230838707b51cae3be88110e554f36070828705814f1e33086690d620c6c71953c3811e0384143934694f34b64718476f909a1ee203fc76f1c660c6c53c807f1b2129e653c876f0f3e4eac0a78e0d05ea4ed6716823d1c814eae35c86c3153628ec526833b260d29e63b7879f0d8638cc18d807f1b2208fc11a8e311c5a4bc417a8e351c1a053c3c6ca9b14760cec526407f82261b44330867300ca1e3450184cd09a2141c025807e8f1b019436986d1034e4cdc966476f9c661dbc71583791c620904720476f8ede364453c92188edf1e7c719830f02261b0c9d58a9b1476229c54c876f10be212c9dc85e9048a090c11e8a971c6238ac7168227057629e4109476f858e01743cf82db0d721e343d082d3064a0ca40ff8203046a0d0c1a282591c5a1de417a88471c1a1d1c3b753ab829e383417a8379161338b411c8e3094f3044c36986d10cc219cc02b804f09a2069c501ca03022e046c5844a0394f20474501536787da38da384c77d001a20443844def9c4a1ba47144bf58d522476366884b10be21723bac83b0ee91e7e5fa93c70f3e4d9c48e93ab1be24aec0db929b1bde009c17082291bed4eae36193670f3e0d044f4891d197e4eac36293b5257606dc94d817b004e004c0e8807927864f341bc8d9d029e4ec29e6d3cd1b1e38541228e26a79b053c17082291b294ed69b3879f27864f349da8139037238329dac79f26ce4f0c48e814b279a04e470652b981724ae403b4bf5923e1b149e3879f197e4eac5fa93b51be12fd63cf936727862fd448e8cbf2756053c9e88e0d0372052a9e8c91f0d8a4ed25facbf50f3e247c3628cbf27564ed46c84bf5a78e4d9c3cf80e5123a1b443308673278601e4024804b254a13446078bf5040e046c6fa53c78d8a4f1c9e7c091020206440be53cd8d8630041a08d7293cf20d439a491d8d86279c1a0891ca78f1e7c65f93ab278e4f2e6c893c980ca011c94e53c79c660de49e2ce31048a39029e1c6c3144e0d0454d53bd80ce03fc0a45367a77a4f0c70693671c7e071c4a3814aa6cf1b14635936724194f0e4a586c5278606dc0bd53c383224ef436886610ce64f0c2668505062e4ec29e1cc5925764ef46f7811b14751c4e38987f4a77b2edc51d813918c54ede11f8e2a8f3f1e7c9db8e351d3e0c441bc86d30d9e3a449de81b725d6393c14d820316994ede361835b273a4eda9e0c6c306da0d6a9b3c54b18c51e7e9b386610ce21ae436782c7064a1e7c435878b05a607f410385ad181d4ee634286a8a6cf1ae416693b903fa4d9a9dfc1bb25b24b2c975802700264b9410953bd81221b4c36286cf056206dc0bf92eb004e004c1098265052d4eee42f8802a7734ee416686b9064a1e7c3d4886b0f7a1e2c43882d3040e1ae437786610ce21b3c2d686c51aee152c6b553b9859a1ae4192879f10d61e2c33086710d861b3c16981fd040e16b46c34a858d8a1b0c54d8a8d0a962a1293dd27b0f3d4ede1b78e32a76b06dc0ea817a909b213c42653b39c6a4aec70d53b19c324ebe95d8e328fdf217c3f753ad858e0b529d2c2651cf932fe1b18cbf274a48329d5ccbf18514ea67168e350cea19a4706830d05c232fc5db53a786da38ca65fc6c3274e0cd41a08cbea74f1b0c60c833b17911c5e1b287170f3d4e9619e8bb6a7470b1c16953a19d7a115c763539f812209829cec1c106c14e6e126837925d637146e6826f1c914e660db92eaa57706fc95d419981221b140cc539781221b1401880331baa38040ccc101033205f29cac2cd06820c9295bc0df256d4e4e435886925191cf639e88590e354e2e71786011c754c3e158930f0e164b3c732823b1d694c3e96782b1261e399411982391c9a3674024938aa40b48146c8530f8d8606ec1b092cf25624b0c17f93930c6a08ac224846508e2009c965930b261e1b0c1b082ff06ba0d8c70c805f1cf63aa414e80db05714e4e15887890c5e0394066801127154e46367856f0c8d4c0e23280cc9ba3017c7448e811ba206cc981536f88b211549b7538f847e39129c6c10125954e2e03286cf00f203a43235389888e4de622f8642a60f0b1c9b34625a60e18923b7c13b01f203cc6f8462580c21cd43b780b90c4a08926e2d3791b8a372a93fc6cf24fd4e1e3628e8324823a029c2c1e10b7e08929c1c8470ed94e067098df91b2e4dfe0a7813aa6fb035c0698d8aa6f708cc11c8d92a6f309cc1358e468e3b211c38e537780ce052a9bac6c51b52)) (q (ReplayFast.packedGroup 6 0x4eda0f3c1b705724ba498581a900ba4f8c0de8eff256a02e439a88350f5e0d2411f92ae83cb0ae4974870b285606dc98581a90196030c02e86c52852079472193e3037206f47148eff01f24ad405c87310e66216442387570f9a05c428c8eed2482111c771837d0712136c1e683ed1da5079602e81b705721c2c974942b28524c2c0d480cb01861b140f281e70bf218042ff826d01721ccc42387cd1c3a0b94a0d8e3b037249042238e0d1c720df41c484db26ce0f3270ec26d0dd218740de80cb018601743628ee92482111c76e837d07123b3a136c6c508ba09b2172c6c306421b1463681b705724ba498581a900ba1ae405c87310e661cd442c8847106a1d5c3e687af069e0b6c0dc82e501f205ac29c82df092a31925a8c26916a10b9615c8e1d1c410b7e17282df23f1079e98581a90d8638bc97c81b9037a02e47098e890e661cd407c86e9108e20d43a3880f283a4e1c26d8141066a31920f2d30b03521b14361806f197e0b6c0f292f9037206f47098e8901f24db437484db1b0214649c341e583521b14190920d0dca1ba40f281e70eee216439880b904db116c0de890284b7490477441e78566096a0f2c6c518d61ae422b85130a3602e439888590eee097412d81e703ca09b2a14d2e9261606a4118c1bd1c6a3b1c73e8ec3037250a470d80b901f21cc442c87d90462180428c843a84db09b48fc4231835250a405c8733108e1f343628ebd0462490416d8ebb2867136c9b65335a66a3b8c2298eeca8633b0c0e38e1aa85f1cbc05c542da64e3af2a15d40b054239f215cc1b9057150a6362845508b23af4a13d2411d754ff69fe82ad055e399a9fece7705563b1a481c9031dd13b3e9fe8ecea847146474a541d8dd214642a842e38d8a1b0c73e8e830dd214646be42dd85c60b748fc52e18c0231aa15cc2b925c238429fbc0d701b2385431d8e22a5c308f471342b98cea19a409882b927ee508c199830d036e08f4720823504720b840de941f283a0c84970942706f24d1c0b381cd155d509e73d8df51c995076362941d176150963008e7ca7ef4fdca11c2b9026208f49a88ec4907f217c41f865ca84315dc75f53f7857204c433a866906660c349fb81bd283f08f477e541b837a38fa9fbc2e127ee507c19d941aa83f1b0c5f5541d8d862eeca0dc54b175d0ae609881b70196030c36286750cd21b0c7169351037a0c347338e710572308c28c8e6d2482111c735802b09b6099472e8321175e0cf46324c238d8a1b0c9fb8335067a31b215cc1bd1ce24dbc09893511cce19d4334830d036e38b404481a90196030c02e86c51846397413282610056099c2238e6d0a324d1c15d8e5f01ae0a8415c53478d8a1b0c5e18cb706823092611c1bd1ce204c49a88e67036e38b436286c306424d1c6168c250a96308a9a3c13126a2399c15381bd1ce24dbc0e593471cbe50661bc8e64a68f06dc7168089035202fc061805d01ae0ae4133826b04d2371c9a38e44a82f0e1c26383baa82b08f474d541380a60492a08c32106914e9606181db03c24e92a07ce8d1bea396aa06c6351d394c9606580c32649502e153829d1d21502606586c308a6115c76e8eff280f174431a54058c023ba20ccc0310066371c0cc8df6a807017401b840500ed4dbe362936ea803110c76a53ff855e3a32979d2e92552391a118c0cb018e030c3628ebd2482111c75d802b06fa136c9798230a553031c95452af85b6031c9574e1d8196031c061805d0d8a49042238e1f00560df41c482311c3a16d49fec3ed079d4fee2da822aa7f3117495a53f78d8a1b0c605833b17614fd62218ee8a7e737d474553f1906a1eba9f7c23d1d894fb61b1826705814fae74882e11c294b6e00680b925b61c029f4c73704ae1df6408877ca5c339249708e78a7cf03fc9f253e3a7c6390a6fac1eb1be905260338148a7cb019c0e38146a7c70c8474653e1888e3a529edc06701fe4f6a3e1c8470f854f7e0f58296a7bb019c9edc1b9028d4f663d987d2a7af023c13d8260a7974ee49e3d28927454cee99d80b8a757013c14081eb04254b7619080b925ba05aa9d4c37906354e6e05c920988fa482439752f79cf20c8474852e981264bd2965c76f06d137fe07082c09beb024c13c82629be31a9418b4ba3829e37fa480c71d0e4d21a6190825690070c6c183454d81d615323d0c069255115360db929b0036009c95d80910cea19a496c854d06190d16045825682f71e7c037817b068a1e8495d80910da619d433486cf036e4a6c975801b25d20c3497a829701d61536066822b093718bc33886690d9e126a1a2c17b00de02440db929b25d6009c38b417b8a9a0d14726806f25760d142a68e0f01221b140db817b032237d40a7806f036e4e7c7238a1527364eaa2a6c06f0f3e153410987a1a57619d4334802703d24b2c186477985660da22a6c0910d8a004c0db817e89371754230863e868b01bc04886c303fa0d140db929b25d6009c38b82031745126619d8364868b080c037809103fa06dc975929b004e1c5c362824309364ee4424886b10d2212c42f88030f421a1401a805d0d722e4c4808b4d03fe0b1c1928329068a0d0c12c849900e2285224dc1fd00de4aec048879f00da1ae436181b725364bac013854d04061c5c5d18b4d1742126c1878b588e2f1b4c36782650531153633a8669060e) (q (ReplayFast.packedGroup 6 0x4c5c19081b91b7e03e411880b3036e4c2c1c285191dfe379430080351cae4f0c0e593cca62f3b0c75f8dd50a3250b26dfd4011b7e4c9c71152b59d12372c7428519264e3a0a118c1bd037206ec09880d901ae0ae497486c527ee079411892b50c764bdc9548e98a56b1b1475f8eef06424aa626d8c5e846304c406b81bd01a208c4384c63b1b9a3a649939422846304c406581bd01b2030c3628eef0a324aa20f2ce790c763a1201ac05d006a077c384825c82630ae40db80cb0d8a04c40f28e3924820d349fd41e5826207940db82b925d24c2c0d480cb00ba08c40dc81bb037a4c5c95a80b90e621cd442c88350eae1ddc3ec880f281a0d34362940d2482506ca0293b701f205c41908ebd0877180421d54059c525014763541b9cfa4e1c744941d1d19503670f8e811d76501607c832102e14ede70d8e21001610f2906c6e928091ce6374855085bf1ce405c4231826207940db82b925d24c2c0d480cb018e030c02e86c5037206ec0de8eb9262e0d1c95a832101721cc439a8859106a1d5c3bb87d90f5e4edc118924127c6500416f80f902d50b7e19086b90a72502477485170dd2483416f834ea81318040058438a803389428c8e20a7c73bfc28c92b284634ba41a383210d8a3b8c76e85190dd23b541a7844705b608c29dbc2b9019604c40de80c30d8a0d3476e851928014c5e98b82a705523aec1a68ec6a62f4ba473e8e81069a4d9a97cd36725f14ad606586c5256a4fe476e940904b54ad61a6863b1dba113c76c52b38d8a4aca75cc6c51d763b0c92085191d790d1e9c385191d1104c60db82b925d24c2c0d4805d068e4ad40988e431c5e4edc15480b88693180475e413182620d241a382b925d21b140dd8ecf1cfa3b1c75c8e1b09b63af430085191ac54be673e82a91d8d04c61a492b5068e06dc15c92e9261606a402e8131038a50c473e8ec7055202e439888590fb23ae498b8ebc9d7306dc15c92e926164ad40d4805d06920d1c7638e7d055202e406580c701861b1422392f907123ae26f7d30b0d8a1b0c9f18c6d02e203e46f753e3a7c60c847098e890dd2136c2a954078dd20d3a9dbd2b5068e0ae40db80cb018e030c36293fb088e4be41c48e368bf30fcc0a7807685bf17e42ff82dea64b053c09e4349836e0ae4974930b256a06a402e834726ce02e439a8835101e4c949fd83491d1a4edc7414349868e4c949fd81b705724ba498592b5035201749b380b90e6221643bb8321280e095c1338348a80f0d1c15c83c5018e076c33886690baa08aa1a4c347264a4fec19081b705724ba498592b5035201749b380b90e6a20d43d783c503ca02fc06386710cd2175411782c105b60d8c1a453ed80ba02e439a88350f5e1ccc42387cd0e6221643bb83ed06fe0f3c2da822b045e076c16d825727da0d22704ce251c12379407c818302d54ffe36286c318da319428c84db1c414fee15c92e9036e4fd60bd93e1a716390a21ec60108794ede0d481b9037a384c74484db0dd214642a95367854e4ffa97cc733108e1f341be802b00ba0fb49fd83cea5e70b6c11452b5868e116c22c81bd1dfd0d1e0f280cb01861b1431d834708a61134954c4431dc90d1e0f280cb0d8618ec31a85b5057206dc974930b0352030c02e86c525520d1c7458ef3054e0fcc05c8733108e1f3422183cf070a3baa1a3d2a901961b0c31a85b5036e0ae497480c300ba1b141fc92b5068e0f4c1e784db06fa0e1422381b91c410d1e98581a90196030c36286c30f9a1f3c42388350e661d2405c82a71c5e06e470980f909b6110c0a08e83068e0cfc28c8c6ca56b017406180cb03520ae497481b726161b0c31a85b525520fe495a81e50c7606f423e8eeea56b1b143f387e9108e1ecc3e68739079e02e41be8385054e111c74152af854e4e6a954d2a903763b12954c1e501961b0c31d86350b6a01741fc8ecf03763afc0dc8e1b09b6482c1e94ecf837a06ec7614e1da5e23ac2172c71d0fcd07960f282e503763a42172c2b903ca032c06186c505ca4c7474e834d1d26114c2218e9485cb0ae497481e51cf20a9c0db8e31261606a4065805d0d8a02e439888590eae1ddc3ec82e51d26490474a800b069a3a743008438869b1b0ca03400b854e0c84004800b02e210d412e42e5836e0ae4974930b03ca39e415381a900ba02e439988470f9a032c06186c51d360fe417283cf06fa0e149f042e581961b0c2da85b7281908c6015822883cf136c3748c6483cb06dc15c92e9261606a406580c300ba1b1436181e50c6a16d42e881e7054206e40de823101721ccc42387cd05ca091477e8e272646136c77583d506fa111a172c1b705724ba498582a10352017405c873110b21d5c0658e391dba3a0470f832101f205c428c826da6c23b52118c0cb01861b141188edd08aa5002118c0cb01861b1422c845327e9079e0de81e50572032c36186350ba216d40db92e9261606a402e81b90376386ca158ec51d763b0c1fc84db08b21c3c1e941e5836e0ae4974930b03520174385942b0462079415c92e90e1650ac0f382e508ae09b2172c1bd05721c2c974942b03ca079c0db930b0352017405c8735106a1ebc17286e928363a24190834905b64aa411f8e5685cb06dc15c92e926161c2ca1581a900ba02e439a88350f5e07941a682db06960b9411f92f285cb06dc15c83212552) (ReplayFast.packedGroup 6 0x3b8c04a93f9006a4ad47638ef5285b117c07792bfa85a111a763c05d07e63b1a95ac6c318f2088c1a74ec7812a1b142a58951879a1c161be84448bff0ae44a885ff25d236fc73e45ff8e0a0b7436280950bfd39ee73785bf1db1374696b8ec68e0b254436282dd24820ae49fc81af011201747468e5d1cfa0ab495a87050e8e00d4361836105b6374470992bf1cf551069fd93271d2d50c63678642a65339dc11c8e9c92a30b7415c92b512a24ba49fc8089035e01749b380b90e6e204441b8e8d0dd218a428bc5b500d20254362851704554ad604a8035019e035c06880d9256a099400e80cd08be3a5c9eb8de092a30ae436282dd012a25442ff9328a83700c404f53298dd20ae49fc8089035e0ccc9fe805d01721cdc4088837068e39742df862892a302543628e8d0bff099428bc02b0889144605c8737102220dc31442dda8360ae428c8eed0a22145c9fc81af011200d402e85ff1d060aa499489511d7a50c405c87310e6a216441a87770f5e36fc16e543181ae50c24a8ce830d860c84374895512a2507e07680cca6530ae428c8eed0bfe3a0c154941b27f206bc044805d265202e406b8e9525b23af419086e908c23b54361849b1dd616dc63c5329857214642ff8e83283600d436180b31d7a0d749948e6d1b7f4b6438540b38e6a20d43d784611daa032477682a9035e0c84374834f01660b6c0a545ff8a3236fa16ec0350d8639b416e8ebd26520d7216ece6d03c20aa40d780890d720c84374825704ba0d3c30885ff05b9506e15c8ef6a65308e4752836d1d293bde367863e85731b1415c8ef6a61b11ac9b04ef7a61a3bdc31d8e99048a3bf2986cef71dde00d4361932928363a24a0f81ad261a3b0c1b092d905fe3a64a14c2391ce1507e36186350b6a3bdc77494411d8650a4a0f9421889601741c29420a8831b0c31a85b508960364044805d054e02e4398873310b2211c3ab87770f9a002ca1f941f9dba0d34a0f8e70a87f0174a10c3f3079d506e77b941aa6533bdc7748eef018a11bc76e94211d864ffc744943f26524c32a1fc0350d860d741f98ef71dd20364044805d28760a7474c943d86da3ac2a1dc44b273550a6774844b01b2022402e87cd108e1ccc05c829d2851508677b846f1dba0fcc062844b01b2022402e81ad27fe4abc74453fb81ae03446e64ef78a32508436293fb26be3bdc28c8ebd25b250e63678646a7f73bdca1c8519035e022401a86c3089211bc2358ed51d7a4fec77283612802036416d80f909b64db414e9430a8731464362943926be00d43618ebd1d060d7404992f504c239b415d82391d2950e6062846b03cf079c7415431a5b23a5277bc5191dee508623293610c763a541228eeaa7c709147454efb8126099400e93e29def1b1415c8ef7054e3bec28c81af0112017436194011dca036422780b90e5e1ccc42b88470fc61db4a1086350b6a50dc76a834d1cda0b840f08224a8433b9406c94209df7146477d80350da61b3c033943108ca18ec9f193611d063a5407680cd011e377414b826b11c54f8e36986cf0126098413280cd03d64f8aa18c6c51dee0a9c15c8519035e022402e8ee501b2113c05c872f10ae1f8ca1894371daa0d34736823d1dd550de22780d9286b0fcc23e54318112146477280d9035e017422780b90e5e215c3f1942188de3b541f98ee5089e11da77dcefb28423b0c9678eb0a85b007c0664efb8d8a0ae477d85191d7a4b3c7525429a5b23a62a10c3211d12506e04993ffa5ea099473881eb046a395a9fdcebd257e3a929f1c0e305354d56049826500561b1423584469df70c8477bc5190d8a0ae4760ce831b7f024c0f3d2f503cd1c2623286710cd21b0c04992f50693176c31a42b9812a11ac22141e784ca39b40f58131846a394a01ac1b70262035c06880d9006a38c46e18e3d264e18ec9fd40358262036406b82b901961b140dd81bd006a4d840f382310e120d247618ee91dfe0c8497043498e12079c065936103761b143618dbf18d631b476086e906913b060f386c51b7e032c15c813101ae036401a8231037238a477a8c5f09ae15dc77d4dbf8e12032c15c813101ae036401a823103ce4d840dd81b90d8a0c8470d8ec71d7a18046df93551d8136fe0dd813101b21c2419094208e13032c15c813101ae036401a823103ce06f40dd81b925d2031c36286c31cfa3a047098e891d1a3a143748d6709ae3a1c20b8cf307b60e1c73f84051d1508c61a68e930c763b620f3c13101a20364065803526c206f40dd81b901ae0ae497486c31d720d1c6df832103ce4f8c1188ee90dd21c2477384d718c91c26065813101b24d8411885771dc908c601a81bd01960ae409880d701a203640f393e325d20d1c0dd8eb9064206e46df85190c0208c477b8153147508c609880d9037a15dc77741e7869a1c2476c4035837a06ec0dc813101b2034415c92e90d8a1b0c118803527fe506c1908c6b18be31b4a1186010dd202cc0f38e24a8473bfc26d8e28a8371b147618e1b1d8e3afc6ea84db264e0d246b153ff8d8a1b0c73e8e131d123a3426d86e91acd00d611881bd037206ec09880d901a2035c15c92e9256a36fc98b832103ce02cc28c80351d31079e9db81e727ef37949938eee83cf1b0c0f353b79bda4c9c77a40b39dda3ba437493fe806b0ae4974813101a203640de92b50376)))) (q (q (ReplayFast.packedGroup 6 0x37661e4805d05723764a31c4751ded1f4e15c86c50d863b747358ee30dd231b419087d29bb306b422480c5011211ac2378ed51cd60aac05c872f0e62215c42c87230eae1ddc3ec8437000a002c74093d704c23764a2fc267013d50fe0d6808900161f4e74082351bea39421e4c08900ba0f1422683f30fa60d249fe83c91d864f4e0d7939a87930f143e9834927fa0fcc2268089006a017436281ad01721ccc42387cd27a603ac1e492bf812a4afa1e4c733108e1f3439888590fb219a41e286710bbe113415c8089079250fca2f8437269d518672e93d71b8d517e39988470f9a113415c8669078a19c42ef83c9287e4ffe73b85bb1e010f2636286c3070a0f247748eed0dd235f29e9c3c5079a0f4c1be838528aa4d3c77647d387e61134044805d0fa63b0c73381af27a64ff49cd53d3889a0ae4044846b1d7a0e1476094210b763b12760c7cb1bdf21643ec843692a337549eb8e7c8fa711341e28475011200d402e81ad0fa64ff423980b912a237bc06480c50d8a051c707c029088937be04481ad00ba02e439a8835101e1cc442c8757018a0ae40b08def27fe37d426d8e0f046a38424a8c733108e1f3406283f3089a017436289508fa706b406480c5089a022401a805d0fa63b0405c82a7055639c472e84db04ca384401381469d830fcc22692088fa711ac0d680c507e61134044805d28be02e415382ab1d8239741c293d704c20f346e382670fa64f4ca0d545f80ba1cc43998859108e1d5c3e6945f0799389e71385bb1ce2136c7084e279dfa136c713545f835a0ae40448009070a05c41908ec0a8bb02e4984813ca8a3102c4b342b985721b14361803528a2158aa2dc37d070a515477254598ade3afaa2bc56f25b23afaa2ac6c528a7025422352b1a5620332a28c2b908e2118c77b544f8c3a3122a26c031013a1c9442c87e528695126231846d1db1511e03480cca88b15bc74b54438ade51066f093d71d0950f674693d71bd90d2633886690d860d229fbc7570eee1f649fb543187fe11daa16c6710cd21b0c31a933f0bb55026a048562a81f18ec11e8ef2a81311b42388ee29dcf0fdc1f98ee70ad63b929fbc1ad011250229dbc46308e23bd2994c0950d8a11a422152f1a5d24bc498bc03526414bc623194351d0949fe1578089035a017405c8733108e1f3401a86c50d863a0c72e927f252e3a0293fc0350d8a1b0c2df94211d0a3aa623185629c3b3a3404992f51cee08d4a07494792863b54740844b0e123b624a1c3c508a6113474187091dc91c1615082ab1cbd17fe3678efb0c8d0b7636286c3006a0b7228bc6c50d860b76238856285730ae416e8517128e097476185ff1c3909763828089035a0c8412e470581a203649fb425d8d8a025412e927f28963bba12ec6c524823bfc76e845b0552017405c8733108e1f343b6894300d21cd441a87af0e6221643bb8035256a3bbc382943f0b6a08ac11781db05b6097430e834e8e0b0254362870492873bfc1548edd006a017433886691ce2177c0f085bf044a250c16d82e1029638924a3c2dd0a2e3a2404a93fe8a2f0ae416e8eff006a19c43348ee90a2e033c06b80d101b23a646f28eef25b2023c76193d71d1218041908947019a118476e85d51dfa16dc63a4e7b9ce23bfc33886691dba177c6dfc5bf18e9145e15c82dd1dd2145c7618dbf1c3b39c470e870a9b7f0b742ffc5ff006a1b0ca1e835c8a2f0ae416e8eff08ae022402e81ad055e02e439888590eae1ddc3ec851725d25024744451785720b7477f8457011206b402e82af01721cc442c87771ce2145c74486010642078412e451785ba39c415c8eff08ae02240d6805d055e02e428b85ff84723a6228bc0930e5e215c39182dd01124f5c1308de504ce506a16ec2b905ba17fc73d85171d52034406c8dbf262d3aa62ff82b905ba39ec28b8dd1055202549fc81af0112017436280b90e5e215c3f18ea90e163ae4a1a944b1d7d3aa615c93f9011206bc2ff82dd1cf6145c6e882a900ba02e439788570fc600d495a8ea90d8a4904a214ea99d7e4bc47544c7981721cde39788570fc650d228bc1af01120c8436292410e6e034406c93b70dd2145c33886690d86175463c4737854e1cdc99494308e6f4fe402e80b90e6e204441b8735106a1ebc03494410dd20d3c16d942d0c51510601a92b527f21b149208ee3288e3bd2a16c5b5045d3b1e2db8e729cf70b7473d8ec701ae034406c931725b25102763c5ff057239ec6e882a90d8a0b74920809527f206bc044805d01721ccc423876d285a5114a248ec72897117c2215449a7f202240d78dd10552511e02e80b90e5e215c3f19436a88b39ac11c8e92a85b0ae49fc8089035e17fc73d8dd10552017405c8733108e1db439788570fc61b1416e9241006a4ad4a169443a86a4b6475d542d9d8e3b6295ac0950d8a50b2763c2a9006a01743618e6f1d7e07842df836105b6089273dc2b90cd21b1416e92410ce2177c2ff81af01121b0c19082a71d8e1ba463c9329256a036473d52b58dd24fe402e80b90e5e1cd442b88350fc61ebc95a834ea653117c9b052b58d8a025422186e90d8619a436292410ce2177c63c93f908be4ad42df94351cdd4ad61118e6a9d8f3b1c06880d9276d3b1e73b82a70cd21b1492086710bbe4fe402e80b90e661cd442388350f9a1ebc99486c52482) (ReplayFast.packedGroup 6 0x3ec974806905620ae401a8e1d04623954763825d1d51395675f8dd101de4ad472a425d8d8a0c8439c893b04b93aa636286c31d1a39f474286e901de03f270ed44903ca10f439b8e1d0e723b0270ecebf08c23aea39cc6c50d860c843748c6c8e6f079477a84611dc510f674284611d010796232846f1db102ce96c813101f64ba415c8089006a017405981e525f202e439888590fb23874754808900ba03ec97481310166079497c80b900d20ae401a86c50d861ce41908c6d12761ba412ec0cd01de3bd20f2c2b100ba1b0c31a863b03ca16d475f945b1de60a9c1fc9330816704c407d92e9011201740598ed325f202e412e8ebf08c63b0a12ec73110b21f640988ed301f64ba415c80890e6e09742318469276e10f47724ed388e2119477740b3826203ec97482b9011200d402e8edd25f202e439888590fb202cc70ece7d1d7e374495a843d1d7902ce044805d01721cc442c87d90eae1524060813101f601a415c80350d8a1b0c39c832118da4fb40b886e91da6002477a843f086e02ca39cc735106a203c15c87391c393b76044846b08ca3b9475f8e85070a0a9c05c8def9bde1cc2763d2e9057200d436286c30ac63b063628edd1d123bfc920832125c23ba2754c73110b21f6407d92e9006a1b14361856304bb0ae40448eff1d12097421e8ee8826304c407d8069057200d436280eb13020332098d2d9026110f61c2843c826304c4a3149bf9d1211b47404737a5d23a2439788570fc64bc2098c0fb25d20ae4044805d08e211ac237825b02623aec7408ed5054e02e439888590eae1ddc3ec943e84b706b40d78ec2826303ec97480690112017439b80b90c5e08ac0f48131054e3b141218e4e82633a2c1218e4681f74b6415c80350d8a04c407d8ebf01de096c224863b274226fca13425b826203ec75f80350d8a1b0c12d8ea91d85096e09880fb1d7e03bc15c80350d8a06bc12d863b1ba226fc75d806b2482395675e80cd0d8a024ca1289c0937f374473386c50ce219a41e285bf0bbe26f44df80cc84b704c407d8ebf1cce022402e845f08c2119475e8ebb27fa37441c285bf01721ccc42387cd079e0fe476240fb82620ae401a86c50d8603ec224856304b51db6362844926be4cd212dc4490d8a1db49fc8eff08b6115c12d92ae8edb11243628349248218ec77784551dc903ee07d8131262e0ae436286710cd21b0c062846308da11c423493b7289239bc77285df0b7e35ec6348d7d0c020cec93f8cb5030b0aec13040fb82620ae401a86c50d861db472a80fb1ce239bc73b86e901de271c07ec9cb019903ee0d6808900ba04c43b68e5527fa02e439a8835101e0ae436286c301f60f1492080fd030a0c84635920d18d906160358035030a16f67778e8901de10ea0c2c1ad05721ce207ec1ad0112017405c873110b21f643bb875705723874a1f92b281f74ff415c80350d8a19c433486c30bbe4abc07d85bf137a31a46be83210dd24fcc74440fb8e6221643bb8757035a0ae404486c50d721b0c77f8e1d064207846358c6d02de05c412b8c690dce03d407e80fb04ce18442de91f91c16061495b8dec9cab18eca078e6e8edb04c415c86c50d863b049fe876d0fa611847778e6f1dea1ba463683211d0a37d411a8e548edb0ae436286710cd21b0c1e285df0eda39c473b86e91d8e35f23b6c1ad0112017405c8733108e1db406282b90d8a1b0ca3285bf18d235f419083410dd23a249958224a8cb06b4044805d01721cc442c87d90eee1d5c15c80351dfe3bd470e845f016650fe00584369d8306b4098808900ba11ac232846f1dca39bc76c8385055602e439988470f9a0f241e783f91de50f262dd8ef282630f240988449262d04c60988e67079200d436286c30ac60ae4044846d08e211a475d8dd11d7a16fc1c28ec1284150d63e5920990b21f62098c3c9006a04c4224844d08a2112ca1692b282630f2401a86c50d8604c42b1443b812603321edc321127504c60d683c901120174236847127fa02e439788570fc604c4a1a8e6a826302240d6805d01721cc442c87d90eee1d5c33484710ce211b42ef846901920ae40988ed5287e10da098c089035a017405c873110b21d5c15c80350d8a04c4190817118d203c407c85bf028e38a2098c089035a017405c8733108e1f3470e927f0b7e37d4a108130879302241e4843b1bb20f6c7618e671d7606bc035803527e63b1473e840b054a517a6ecc6c5089e112c48143db88760f2415c80351bb24ff495786c5248202240d6805d01721cc442c87d905721b0c90483db28ca0c846369467035a022415c873110b21d5c190817101e201ac01a814728090f6e1f2806b06fa0f6aa33c43d28cd519639a8835101e1cc442c87d9035a0ae404494651c394abe36286c31dba3b8c3748c6d138e0c849f98e809bb306b4044803500ba1b141a4806b24824fcc6ec92af035a0ae4044805d055602e439888590fb2517c20584371dd5517e02e939a9bb306b4044805d1bb24abe739840b255e39729f9c09304c2396615e80cc9bb306b4044805d055602e4398823d046a21647758e590eae1ddc00593f288770f2415c808900ba1b1406284491bb23b0c75d81af248211bc75e93fd1ba202e4397873110ae216439187d9086e0014a2f843b1cf9517e9eb826128be3752a33c6e91dd1519639c84371dd1)) (q (ReplayFast.packedGroup 6 0xd40bf81011c02053c9cb817b00ba1124235847108de3af476187d31d7504c631d8435016600d436283c9026238f4546c09102fe006c221c0eb019904c631d8435079202cc01a844302620d3471c8091126d04c6362863b086a0f241a49241088604c4153808b016600d402e942d0572376405c872f10ae1f8c5468eeb0816517a546c63b086a486a221c63b086a0f2409882a7011602cc02e86c5089a4c5c15c80b904ba1cbc42b87e3286e38fc7748091088510d6059803501a203646f092eb1c790f260598471057211bc23584490192031409882a7011618ec01a805d0d8a02e439988470e8e0f244de84351c7a3b4c95d817f1c4603c408084db264a381a4dec0b3006a01743628e39257605fc70f802701e20404701814f12074bcc09d4435816600d402e86c504ba38ec77492bb02fe3884078810109b64c9470243c98262022c15380b308e20ae4224805d01721cc442c870108de11ac062863b086a188c73783c91dc910d604580b302f600d402e86c51c7239ac76a817f03c210d40788101001a00cc7014623816611c415c846b0892031401a86c504ba38ec7748e6d0b7b4aec0bf8e2101e20b84a1941318c7602cc01a86230b7a4ba47428e2f02620244481893781d6511a481c0b31c5e4aec70986c5012200d40bf81011bf2053c019817b00ba11ac238846f03ce3a242ff87d3886a1e261f984db00ee0f343b6c7c90e310b7605980350d8a38d473e809105b916f631180b3006a16f41a4806b078a4fcc9c38e851cba3a2c046844b0556102c99f82b928bd16f631180b3018a11ac238846f0b7a17fc0f382b905560f22311c0d101b251021e4c08d089202cc02e80b90e66211c3e6825d1c7a3b4c1e492bb2646388a2ffc0b3006a1b1471c82dd1d0116f605980350d8a38b472e82dda63e05fa15cc1b1036a389495d8e3e84bb02341f9945e81fb3a0c6fa8e5281f70174046870f284102ce01a80b3019e035c06c80fb01fa4fec74b808f126e08c623292cf256103f696c80fb8166036406b82b901f603f411894451d523a62118c2b9016603f407d825d1ba2036401a80d701a208c495a8ebd0c021b140388a8c84db399c6e886c50ce219a42ef8ebb0b7e35ea12ecde901fb02cc06b80fd27f639e404792f51cbe02cc06b941481fb0ae405980d101b203ec36286c3287a510c4a880fd25d23a243748071151d03f605980d128c20364a2180fb287a00d415c80cf0d8a1b0c12e826d255e01ac2de86e901f909b636286710cd21b0c1e285bf0bbe26f46be86e90b79097615c80b301ae034406c80fb04621b1433886690d8611842ef87d30b7e35f412e86e907f23bf212ec6c5090233b2118c6c51d2e3afc77a944106421ce46358eef0c023b94234825c81f703ec232863b0166035c01a80d9046237a474841e5a5ce1f2a07dc0b301b2034406b8e971d7e37a4a2040b38166079413680fb25ae1c2c2ff823926e103ee13681e5016600d403686c306c203ec986862305e215bc3c482dc8c4715bc16e823926de39c216ece9508aa3a62136c1e505721b1436182dd12064fe4136876d064231ac636862304391db60f289030d8a4e84920876c92070b740f2844912060d349868de91d76114c75e4de985721b141908c44920703ec2b78de92852240a6f4c1e5120608e49b74c2384d62d1a481c0b303ca00d44818e932566115493f494398464d1a481c1e50166114c22c8e9526523a6216ec1e5006a0b749fc826d043a116c22b8e550d8a240a136c1e504da1b1477a84570eda490477245ffa63a3a7216ec1e5016600d42ff8943270e115416e8e88928711644a193291d1117fe22485fe84633a5c77d8e7883cb0794118803500da1b0c1b08de905e21e226f4c2311bd209147394de9847208c2384c09528950796384826d25e2022402e823101660794974942b01721cc442c87770eae3a3c6f482451d8937a603480b30572022401a86c5064224ec0b8800704ae09aca1c8465019a038c1228de89d1f4ba49f14e45a6e639da0f2c1e50e1302cc9ab41e584da4bc411880b303ca502c722870883cb09b474781e5046202cc9068edca5e306b4a2c825a9c8b0ae4044805d0d8a02e439888590eae1ddc11c8e67064224ec0b8816f000e060412b826704d609a46e393491c893a3e1e2870908ca0d22384c23104da08e4737423181661c2411889378e16505472f42318e1209b40598e9708ca3a6c49b8231047a397a49bc03508ca1b0c31a83610ce219a41e285db05e23a3a384c0b326ae02cc74881ad0e124ba449b470984da02cc74b84651d2206b415c8089006a017438280b90e6221643ab87770fb21c2495985ff287e39e2384c0b31d2206b41368e97078a1c2449bc9371cf14b8619082e117614ace362931aa4ff4cfc74c520d806a17fa4e5c6e90b7e35f249bc08900ba02cca0580b90e6221643ab824d057200d436292f7126e05c407880f913953b7611c8e5c9d8f3a6426d8e149d533a4439c8e9c9397051c70a426d88ea03eea1c80b3857200d436286c3056203ec03492e901661124098826d04623aa46e8845704ba03bc06689cb0c462702754d3f9057200d47608e55a67e1db2136c13108920f14229825d256a18ec99a425da6c23b92098c449089a114422592b3069a09b2059c131016606b496c945704b502ce96c80b30262) (q (ReplayFast.packedGroup 6 0x17e436189bd0ac604c49fe80fb0a2a024495d85f90d8a00d40bf802701e204044de83c5266a01744d780b90e66211c3a38435026203ec9fe851525761b14048803502fe03c42fc83c5266a08e44ef49af8cd20f1433885df011a3bb47108ee9269e136c4d749df9d2a4fac70a8ec7011a4db24dec2651af924de07686468a2b02cc584425d8a2a143c8fc4131826203ec01a86c504ba02440bf801b283e50e239bc2391cd9188e05980350d8a1b0c2b182b88bf300d497593fa886b38446fb936b2649097607d80b3278904c607d80b3006a017436280c501921124232847108de10d415c8131257605fc01380f1020209942ff825d1d263b5470f8e03011a053c05c8733108e1d1c11c813b25e639aa12ec0fb018a1b1401a813102fe009c13285ff02024aec059847105721194064825d045616d42fc45ffa81650ac73c45f9926e3bcc1228e9685bb10d402e8df91c263a1401985f884bb03ec232825d1cde08e474b425d81f61c1405984710572119421a80c50d8a00d4098817f004e099495d80f1020226f40458622826302cc23882b908ca10d4237844900ba38c471d8e3d1c720a840468c7881f702cc0bd803500ba1b1409880fb1c6a4ecc6e8809102fe4e5c01481011c02053c12e808b0552180475e9241088e3aec224845f08d210d475f8ec307e606cc95c425d85ba03ee09880350d8a097407d92e90bfe4d7c21e40fb84ba02cc01a86c501f61cdc04a9241088e38e4014817e8e6f03ec098825d006a17fc39b47498d8a024401a817f020203c495d80b302f6017404684570c0239746fc8e13029e0b8409d8749106a1cd405c80d125d6372a4eec0b305721b14048803502fe040407892bb00ba3a3477f8c6d01164fe43a488350e6a277405c4737816600d471c843d00d64fca07dc25d006a1b1436185630cd204c433883c50bbe4ff412e80b3006a017436286c3057203ec2188095088e00a41be8389253638dc7218e3f26960fb422d86e9079e277c3e688470e6602e40688435264e370a07dc13104ba00d407d85ff0e6d277606884428e6f19a433883c50bbe02cc01a86c31c7a390c7168e3f087a03bc37485bf0126277406640fb826202cc15c93fd04ba00d42ff80d9078a4cd40598e431c5a38ec2df80fa8bff1b14546443d81664fd212ec0b302f600d436285ff04ba4ba46f08737087a18047038ed508c23b926f0c0c902624ba46f086c5018a00d40bf8027045619c433483c50ba93786059817b006a38f472192b52715097605985ff1bb20ae4062813102f600d436293fd04ba1cdc6f092bb02fe009c078810104ca10f43008de91c0f490495a8ed89bd335f421a84611da9378671e84611c71376606280b302f600d43628463276e11a471e8ee502fe180401382651d09097633481310ce20f142ef85ff016600d4361825d256a3bd471e8e6f1dde16fc95d86e91c46136c6b8425d81660ae409893fd018a05ec01a86c50cea19a46ec92bb02fe0c3401380f1020209946be80d104ba110c30092eb1bb909763348671078a177c744834304b93766059817b1c8638b49c58df5046a38aa6bec449016605ec02e89bd011602e439988470e8e31b43008e6d1c4218947024c6d80ba38a470586251ced26f622480c500ba01b40f38e5d1c26023417080b926124e0249bc3f301b21124062805d01f6079c7108e05011600cc0a792b88bff04c4a3143c9818a1b1401a817f004e099408080f1257602cc0bd86750cd20c342ff846907921f4e0d88e291c421e263008e1287934d9c06c8449016605ec02e83c90686022c05c8733108e1d1c722805d0b7e38a4705862585c24dfa1e4c3c50cd219c42ef80d90892031402e86c301f63bb473681e71c4238140f0808b079117fe1e280c50d8a00d40bf802908ea11142394443a5d637b21e4c2e1029e189460b43439d1a16fc72e425d8d863a3472e8e130dd20b8460b4131816600d4362863b086a04c471a8ebf012205fc00d844301664ecc71a86c5012200d40bf81011c02053c9cb805d089211ac238846f1d7a3b0c75d83850f1104c612e813107920d0c12e8131016600d433a8669069201ac92b8943061a4aec9da43c98d8a26021a1c035126d0976098863b086a02cc01a86c50d860314224846b08e20ae42ff825d1c7a3b4c77292bb02fe023471180f109b6359c62f8343079117fe0598471057211bc22480c9018a18ec21a803500ba1b142ff8e3901160a9c95d817f0172387c07881010e66380c423814f0e8e04ec4de82e11cd509760598471057211ac22480c5026218ec21a80350d8a1b0c12e81e71c763ba404582a7257605fc71080f109b6359c62f83c986824db212ec3c925d202cc23882b908920324062863b086a00d402e86c504ba4aec0bf802701e2040411585b5284203ec3e782a7106a3a247098df90e9216f626d932484bb0f2497480b308e20ae4224863b086a38bc153825c879302cc23882b908d61124062863b086a00d436283c91cda079c71d8ee90556022c2de43c9816611c415c8449018a00d436283c9257605fc01382650fa60a9c547c2ab1cb91f4e1c2808d07e618ec21a805d01f602e439988470f9a389c1e643c9816611c415c84490c7610d471682ab01f616ec72041318c7610d405980350d8a04c471a8ebf012205fc00d844301664ecc71a86c50122) (ReplayFast.packedGroup 6 0x3aec7618e1b09b614645fd82230c5e358221ec17b0642110ca00843d1cda3b5477482e109b62eba221c6c512862ec462f8379146e04e470c443da802146473882e1175510d633a8669061a00d43628d951b1e367c90292e081f719d4334830d006a365c73e8e831cba384c03280e705c203ec171c46f121e033207dce130d8a05ec7408e8909b614645fd407b80f603ec1be82e303a10bfe17f921e87b731d40b38b2707934cdc03c423186421b0c118860118fa1ba473d42318cd219c42ef8ee31dfe1464118437da7c201ba118c6c506421ce49ff8c6883a300d436286710cd236546cf8da91b720c843008c6b240a4cfc2ef8dbf1b4d03ee03d8067006a03ac07d8349019a4cfc1718d91006a1b1490283db1b3d03ee01a80fb05c636420a5c231028903ee2388035029603ec1718db2829700d41718da881f701ec07d930b03a221643b582e302950bfe99b929c85c7019c0a3823180264a720a5c46f265a019c01a8d951b4e07840a582db044a16ec6db41d18a3211bc22487d903a23aec1c2843683a311243ec87770eae1464a1f41318fb21ddc3ab8519006a50fc6cf407b80ce03ec98580351b2e3a0c7178e5d00c204c4746845700f608c405c81d1006a365c0738e2f00ce1b4474482dd0102106417142318d8a1b0c39a8835101e4d647418e8d08ae38bca0e8e7c80f700d46cb8e831d1a115c72e806100ce03ec11880b900f607462b781d11d0901ee01a8d9701ce3a0c03386d11d12146416e83c508c2387406a8dcb008a01ec171c41b0af10b7674686710cd23a042ef834305c508c601a8d971d1a115c72e806101ce39f403387330e6a211c41a87cd101e08c44df838506860f3c1f2807b0026051a118c4572839020e0258082826300d46cb80e700ce04c410ec0cd0042051a098ce830c763a142258e5d00c200d46cb80fb261611c423781310172074606a8dcb0333011496641319d063a041c28e2f1d121464225930b1bdd03ee07d82a7054a399a07dca8f1cf902ce75285191d6100d607d8131006a4ba40cc821d25d64b94059930f277e3712059c13101f6087438580350332024403492d50d860d741b081d1019a11c417f80b31c2a06cc74c41e7906a1d020bdc471069102ce07d80b302620874986870a816703ec059817b25b217e2059c0fb026200d4361835d25d2079c059809125aa087438581d1046250e2059c0fb016638bc14e8a7883cf03ec09880350d860d74034805d0d8a066404892d502fe4e3407881d1019a112416e80b9011602340f342dd81f600d4361836105e20b6c02e8733108e1d1c16e8ba302750b7607d80350d860d8417880b32761087696c80fa833303ec09880350d860d8417880b31c6505ee06b80fb016629e2098c13125764d4407d41318a2a03ec05980350cea19a4361835d06c20db49d7830881f702cc01a86c5026238d4048817f005203ec2228ebc81f702cc09893b31c6a1b14048803502fe0404700814f01e2006c01380fb0bf205ec04681991cce4ba473e85ff0c02374410e82dd03664e4476142dd80ba0b7405c421d8892114c1a68eba83334fbc098c0fb016600d436286c30262066403492e90bfe4c3410e86c52482025405980350d9e0df471c817f00524e221bec6c5012a00d421a837d1c1e05fa1bec0b3006a017436286c31c6238349858e4301ae116c05c8733108e1f341e4945506fa0e2471b83ed079a136c2b18e3e886b00d41e494550052051a1e4c6cf26f1087696f82b8833303ec3628131248210c40cc92b3047239aa0ccc0fb026206643628095006a19d433486c30a2a4aec0bf830d0052111c1e4845f08d2388c7378ef51dde0b8437484db18090666059803508d65154014929b161104c6059817b02620664974843d25761f4c098819925d210f43628091006a05fc08080f1004e03ec2fc92bb26ce0174361821d1c423814741814f011610d405c844927f2158c774443580d20b7602e8733108e1d1c481421d82620664974843d0d8a024401a817f020203c401380fb0bf24aec059817b0c464d9c02e86c3011a087405c844908aa115c95e421d816605ec974806900ba01b439988470e8e087430092f3270108761228f0083330b7407d80b3006a1b143618515257606640d882b9252e387a0ccc0fb05ba066439b92b2833304c49fe80fb0a2a024495d85f90d8a00d40bf802701e204044de84350332115422b844b043a3bd20ccd39f04ce02343628091006a05fc08080f125aa06042fc92bb00ba02e4397873310ae211c3918747088608e40cc809b1b8e0a049c7444380ba38546fd86251cbd10d63a4931713b90b7609880fb016605ec21a92e9087a4aec2fc87d3087a1b14048803502fe040495d9367078a4cd402e85bd05ba3a0c7108e05011600cc0a780b90e5e215c38c8ee700ed0b7636280350d86158c9b3805d011a02e439788570e3202cc0bd92bb0d8a024401a817f02024b540c084631bb20b74a268601088516f621e86c5012200d40bf810101e24aec1e29335016605ec02e89af011a02e439988470e8e1e242de860128464c9470545bd80ba37e42de8e888f131e2471449af80ba3a0c7108e051dd2022c0a784db28b9188e74a8e790c023a7221ac13101f602cc28a84350572188c1e48dd8886b03ec09893fd0a2a1b14048803502fe040407880272576))))) (q (q (q (ReplayFast.packedGroup 6 0xae40e84347806a0ae46cb4343806a0ae46cc42b79cee08cc72d42b586762faa130c0930da61b3c971826084af154405c89e7101d05a619080890eee4fdc12b826b1bd901ee36786d300de01ec049826104ca07ac14d801d002a05a4966809304ca07ac12ec03526f636520b4c035259a366203dc1ad0cea19a4361807b019618d42da825d1cda3a0c0dc81bd061a38840b48ee884bb1b0c03d80cb0c6a02fc063806f0ce219a436781b9037a096c12e82b50869097673c8e5d04763a2a12dc06f04b6097421a425b8da61b3c14b86750cd20c3401a86c51b2e39e472e8e891c261464170825b16790ad602286472682176a03dc06f006a01ec6d48e83064209b4155ce831d2a1b4c36782971bba04c61358b4480f701bc03d856f06860d1c155826d06421b142b7806f0e0a06b404480351b2a10d49028db300c2078422a813110b21cc43d580b9056a0adc61242b580ce0c840d6808906c6504416d814501e205c43ad88350ef60ad412b42ab864201bc38281ad01121b4c36286cf052e0d24155826b01a62d1c46f8b4d0a3210cc73880b903c24fa21a4c0350d8a48146118d8a868f0c8407686c50ade00d436986cf1b323a6428c893b030a0a4c7248b4704de4c146e643438ade1c140d680351b2e39e472e8e8900c2115428c826d006a365c032856f1d1202246e580d301721cd441a880f0aee153c74384d709aa384c7408147005247f2171c735017101ee037807b0a2e0ae216ec44b26d10ae612e826d808a0194966425d8da61b3c14b825d064209b4155c6d30d9e0a5c3628dcd1bca146412d8b4684db1b145a28c4504d6146474c425d8da61b3c14b86c51cf23a2428c8b7304b737140c2c049243101ee38281ad011200d46ca8dad1b2e366403080db08960c840f080b90e6221643ab877704ae099c13582691b16364c047804f256e037c6c680a701ea06040b5406f80de390471680351b2208dc07e8e2a80df01ec03786750cd206e41868e9f02f70de418840fd8092491a03dc6750cd2061403d8e6d02f60c3471082e104b603f4775425b9dda19c433486c306422eec5db861d0bae2ed2118c0350d8a1b0c6ca8d8f1b7248146d982e104b9061603781a9019619d433486c30c6a16d403d8e6d1dd606e41868e2101fa05a40de8ee881fb08dc07e416985c203e415580610d8a1b0c19081e117622eec112854b07b61dc203dc06f018619d4334817b061a01ec6fa82610576250c0de85191cae39c411b8efc80f701bc0de86750cd205ec186807b078a0ae40c2832117560d0c1708168830b1b1472e834705c22f820bdc1b900dd01ee044806f01964cb41a4933500f63af47338dd11d764e941c285bf0372386c07c817b0c0239f44a88df51c9e00ec006870110b21f2c9918ece82f7032c1a4826d0a3206f4761407b8cd201bc06583490ce2177c06186750d8601ec7368eed269e06e40c2407b80de06f403780cb069202fc06380c304620b8c03d817b04c906161868e2105c22ed460b832106763a0c0c28bc682d350644a1407b85ba3a22037c06f006a096c6c8406f80de00d412d8d9e80df01ec037809304ca007436781690c7e03be07784610199096e037809304b609920b4c06f0126099400e8df527ae0984133807b011206b40b480e702f505a699a932d02d20b8c21ec0ef0793118c066425b81ce096a171c6690ce2177c01a86c50d8636546dc8da7240a272c6d9407b80de024c132803505c6030403d825b1b2101ee03782e308de03040498265006a01ec12d8d9e863f136c68a42e38126099400e93f280f7022403d863b00de024c130826704ca4f5c6fa824d265a0d244a380c104b605a215cc6c50d8650046228d2906822f8212dc01d02f7005403c4169806a36546d68d931b160aac01d80d501f74cec04f406f8ce219a4037807b06fa06b412d8ebd1cce39f46e8933f0c02177c75d826d0b7e05a463a407b81f638d403d82b881f7096c03dd33f02f501be01a807b00de0df407d82e300d60c7c6cf8e9f01ce0de41e481d8863f19d4334830d0d8a1b0c190831f1cda388477682e117761ba494b8ee887b720443a58140863f0c841e286750cd20c34362831f07b610f463587890c020b8473b443d878a0c7c36286c30ac60d0a1edc6750cd20c341e2846d06863b044a1873906f23ada1a1c51928020b84738431f86421b143618bb1176e146430094091dfd0b8e07d806f06fa19a401a86710bbe0b8c6cf8ebd1cce3aec6e8806501ce16fc30083db04d90b8e334806f0ce2177c07d837d0cea01ec186832105c639b47108eed269e0b845da42e381f601bc1be86750cd201ec18682e2863b2ab419e8ac085c70c845d586690ce2177c1718e770c0232fc732837918510b8e1708e1f1c521e246df40fb80de0df433a866900f60c3436286c31cfa3a0c72e8e131d1a0b8407d83c5252e1b143618e89068e09763748c0a81f73a3436286710cd21ae43618e810bbe0d0c5da8c09182e305418f851b0a261b942fe85f723f101be33a866900f60c3401a80fb1c6a38ec6c88e2d1c5e383403280e705c20b8c7168e0d05c201bc30185fb0d8a1ae4361817b1c7238fc26d8c05175e2fec373831d04b903ee03d80fb087a01ac1e2846f267e1b1421a80e7019a110c75c898088870c84496443d8cea19a418686c5069205ec21e8ebd1cce) (ReplayFast.packedGroup 6 0x1b3237ec85d0d991bee43186cc8df32184366465d908a197237bc8430cb91b9e41e865c893b1fac24e400d8e1a0032372c70700191ae6381800c8d6b1c0400646b381f2017c97646b18d364a4a330c6c30f39189603591fc815f023c05745ad8d0216b2114c0690451110604a8440888b0254222422d80d208b2115c069045508be034822e84c7024c13146238d861bfa301c6c30df917fe36186f88bfb1b0c37b45f98d861bea266c683099914b6362852c8a5f1b1429745318d8a14c2295c6c50a550f7603583dc829b019c0a6408180ca0202053c08f014d02b604780ac828f019c0a345ab8d0216aa2d9c6810b6516be34085ae8b631a042d844d38d06134a267c683099d132e34184ca89a31a0c268407d80ca01f22fbc67f0d6516f633f86b482f302440bc4177812205da0bec09102f914ce362853287bf01ac1ef43e180d60f822a8c43100f5099604982648a9b00d49ba451b8d36497228bc38f24491456025921488c700d46dc4447806a36ca21ac0351b6110ce01a8dac87c700d46d443db806a369a1bec0351b450d3601a8d98868700d46cb42ff806a365216ec0351b250ae601a8d8e856f00d46c642b5806a362a155c0351b3d098601a8db68333019c0cc42579e52060c78942318f22072e41d878482ff0cac149416983724dda0a5c0670372052a054c08f01be02a20a2c06b07c504c60de8562817320443d840b38f661f8203dd2d9001500be42b8754801700bc0058091006a1b140db817f0036004c94e8da91b3e02340db92d50322060497592bb006a36646c7937d1b163634150805f036200e403d809b0e4a216439882dd017236b422a856f1b6501ee01a826704d64e7c6cb402f805e01a400580910d8a06dc0bf80270a9a08a203cc029078100be362800b012206dc0bf8013003603ac95d86750cd20c3401a802f00f2367a017c6c5012206dc0bf8013003603ac95d802f00f201be01a8d9c805f03ac1bc8079006a36546c782e104622efa005c06f25d2002c71d837d00f638e40318453016638c471a8e33006a364407292e91c5e0a9c9858069030a01e47158013005e011413481451b86383406981b101f502ce005806f006a02cc6c8400b801601bc0988e91006a367c07292e91cfa01a436986cf030a01e47278293008e011499b82691c020ae46ea4131806a367c059c0e525d201a436986cf0569002e15b806f00d204c4005816905fe19d4334830712864e44059416981ca1984334808106361424358400b826203941a6832100de4ba415b85ff035a4c2c03486d30d9e0d8c1bd8185010201e414980150026011c02293370016051412b82db28221ec43d5881110b21d740b48e951c0a37746e28183154105a60e5856f04c24fdc74e8e5b03be05a212bc0690cc219c43348317045a1ac420d85d483970c840d68e090a321ce4a02414580d206e417a8144801704c4037806901ca0adc369837b00f24a940228047002a02041f286cf25d206141498363069a0c842ff81ad261601ec115822904ae16d416d82f5272250443d687b10f5e211c40888350f9a1d743bd8e09055606b400584550a320f3ca064131869a0c8415b806f25d200d436986c50d9e36640e58131068630941598b471b3a0a4c0f483da868700d49089438826301bc369837b07b6005409841cb806a1b3c6dc9311068504c6974813101be023c01a8d9900d21b4c36286cf07b607a46c9829304d2029c5a381cb243a48121edc03500f6369c03486c504520bd49c88d8f240a4aa46d94131806a366436986cf052e04c46c5434d80de4ba415b8069006a365c0728e790da61b3c0c280790526011c02293371bf2372c6e282b983062a9215bc06f25d201a436986cf01d60adc15c82b5868e0ad49608298856b03ac03486750cd20b0415a837906990ae697480351b720d0c2b78ef6856f01bc0758069056e0ae496080eb25d21b4c36783db06f2061414c82c087b703ac03486750cd20ad41a6c015002208a4115830709360d260dc80cc868f01a4024929c85730c8401a80eb0d8a24b46229205037a11c4a2342b780de4ba401a8d97056e011c0248045266e4a940258df91c8e372c73f81831d16166c57b42b7806a4ba46cb82b581d64c4a130c44b08ae3bd212dc0bf0182158a12bc063127a237c1028e5080f711bc1a6406f80f601bc7168e31006a36440c282331c5501ee037807b1cce3a4401a8d9f030a08cc72741d180ca012403e407b80f601bc367931103a108c636182b51755074603d806f006a07446d48eed1dd21ba412d80351b52061413041d183a201ec0378035056e08c415c82571b66096e07280650126061412d807884af115c38281ad0d8a19d433486c30a321ba44a189c7061a06e417f8089006a095c06f81d9030206746c6855101ea204c0b687b30ebd095e36286c3138a4df412b42b980de01ec15b82b9068700d46cb92050e7236ca118c23106850ade01a8db9056e3a720e8c06f006a07446d48e6d1d2a06141198e5284c3394c74a86d30d861b3c741829306422d420e8c06f006a07441a38d9500ca066413043478462098413693ab26f50ade0c282b68463024c01a8d9901ca0614118825b802a011438b8262846300d490b8d9883a3074403786d300f619d433486cf017e06e40e5830d04b608c40c282932671074603d806f068e)) (q (ReplayFast.packedGroup 6 0x532423c6c1108e0ca273fcc0b053139f630b82969cf71d1c3d24e798df61cdc2cf4e77853239ce0088023043139c63458e708e2b1c541744e7185d21aac38ac71510a939be1639272920300c403b89010f6539b63f082e89cd71c4c25c47958f2a21ba733c6ff096d07e60f8822a8277500c964813a83ef07dc0fc867c9cbf07a41154e5d81d60de41604e5b848a452a13dc0e104f602aa72bc68d0dd939560758e5383760332728c0eb1c9f06f40664e49a1220ffc8464e4788de0f82722d393109138fe8fa86a89c7b15fc2d24e37862216f21a2c26b06891cae029812a868b026c39583449c6b06ac07c816a906f010441b473d880612cc39e80769c6703cc07c8ff68e7b1cf408f4e3183be09bc1a24e2b8b1638a6351867c9c4f116c2db83ce9c4b07041ac4e238516388607080aa9c3f49643dc4e1d868247b48f992789c3715f42d04e1989aa12e270ac5430dc1384e2a184ca9c231a742fb4e0f820205da094c12f002604a2706c6770b55382e2aa84409c1314146f44e0785ae381632c85a49c0718543234e018c2a1b826fdc67f07870cbc30b86e087730ee400b83c29bf319c43704df787120eea6fad25d1bdf19ac2d64ded858a1dac16946ff8eae1bfa6f4c53f093e13326f2c60f1b1937862a585229bb3127c268432786760c9a6eac1fd05a537461d884d29b9b0b1419e82e89b8f19dc2d685ab00ae0e2c1dd47818e6a1e026e2cdb90f4649649d64dc38cb60b526dfc4e9252136e6044808b1b1d36de1cc84ca9b670ec492848058112023463c8491100a1fc425c4db18d0a1aaa6d6c7010fc936a62c485870059369e24f852a98f314dc63c4da38c6236726cfc76f06cd36760e981cd0199366624a8522831b04740c647698ed209da6cbc4e91b1536569b287609b271b3432486aa9b2324743534d8f858e0ca26c6c08d011632fa6c5c91d0d5535f642686aa997f15fc3044c798922148263ac08f01be0332636c013042531ae1c38413246131a602892ee869f0c841a74c5f80a60862611cc5f0356308a62fcc5f216606cc87a4c5f836206b40da90b4984706bc0d690dc982f4d343e54c15837a0f2607683c898171a0410c4beb97d64614201918097d70fb41fb9182977f041c0a44bbb820206dc0c88176976f035401e809e976b05dc969810f0a552ebe02880aa9747108c0404b518c721b822e6c029020604140a285c78b8e173433e4b478dba18fa1c9c5470dc10e461c983910cf92c2604582a725b92b060d18946955b0ddc37043dd88c20f72550c28b01552a3e90c81b90026051a546c6310bf929e607583710581279e20d807c846308c413a49df80ce071406649dd804e04924e5c3730dc1271e01883ff00ee2716480809c937f10244dec07708fb1c84392847c935f004c90b434980ce0d2231ec63d0dc125461549332928f18f49034943809a4bba46fc0e1009e237a49ec1bb03b1240e1978617053110f60e4843c91bf0a1c055486b83924872434c37f0799219e02b83ba8603051c014923085f70c0417d867c90cb11b40a2486388da0f82430c38708da48c242fc2c70645217602a941690b30b4c42bd287109f1edc1b2428f827a48ac372428d851e0a343704847a6ca216a422c3872461210e1c383ba908300ac1de483d8cfe1b8241dc6dd0c8d20e626d8140906f12cc08f41e783ce1b9241ac387028920c600e82129057013c977482988de0e1c1ee48278dce1e2a412c049242d20761bf83ce903701149774295890a191a148c2950dba0a42053c04f01be0a340d180a6902b489c2d2481381be02aa408c04f01c64bba407c0e30155201e36687ff8eee0d9a3fec1a3034a1b821c6c38d071619f23fac1af0ef51fae02787ea8153013c05447eb851e02aa3f4c45108f11f863cb878a8fb3011c90b47d781fe051a3eac6f90fa749649d147ab809a0674054430ba6861eaa181c3030cde0c2a07dc08701f51f3604588688f8f0364a1847c180c64e1222ac45526451ef633f92208f77014c91c40ef80d603ba3d9c08728351ec636093068f5f1b049ca47ad806a48123d4c6bb25451bbe35d86ee8f3b102491946b78cfe1ada03bc05d00ed182e35e860a8c131af430446078d7a181a302c6bd0c09148e35f85228a3f1afc28f416b811205aa04fc087013d028604380a084b3022c12c416d811205b20b8c08902e10f4603183d0879f018c1e7409b810e026a21cc08d08710f3603183cc87ab018c1ea43d380c60f4a0b7c08902dd089603082248283017c0a0413d80be04f209fc05f027d04ee02f813a886f023421b409d810e0272375c6bb0dd50c8e36083228a431afc290451d8d7e1472194c6c106510c9e3608326864b1b0419246ed8d761bb23cdc06725fd1e5642788408f13213c4124787909e1e6a3a8c84f0ea11e16427881a8dfb217c37e476390be1d8a35cc8470d711cfe423873e8ef7215ca1747778f7a1eea3b8c7bd0f511dae3de87948ed31ef43c347678f7a1da23adc815100d1d5e40a87f48eab20543eb4749902a1d9a3a3c83b10611d0641d88268e7320ec3ea473790762072373c86b0dcd1cd6435882a8e671ecc41c47318f66204a397c7b30ffd1c963d987e88e2f1ecc3e3470d902220da383c8111051127641a849c8e0b20d44074703906a1ff235ac8590d691c0642c87c08d9b219c36646ff90ca) (q (ReplayFast.packedGroup 6 0x137a700c6811c0148ce34286eaa44b007c007861507793bbe34f8eeea44350d421b521b86764a3290ac385086d4846425920da50e0b4a902c207274547f692286aca307437c7d751818f1e4eb28adc06b00ca3ebc1f88fb8a1eb01ac03380651e960fc47a050f180d601942f583c71fb543be30a85aa91bb184c46e50df87e60ffc8ca50dd87e60fc47f850b787e6467a85ac2192167186437050b18d3a497242cc2c510b1209e41382d2a13308cc11a8fa6a117235416950858472055482c507f9e76054478f507180d2019c03290711e6e0554823507180d201940a981511e353ca64d08223122122067948880922b26b41118914a0ab006c007812aa09f053c86b504b8236265a824c36520871ddc4384fa984663ea2819d28705a9407e1fc90de9e53088c4514f238dc2151c1dd4f0180d601a41fc823d22b5231611d8f6a90ef231443b48fd8406081c47e4eff8a821b8277dd08b1e3e08f48364ef79d124eb277ac8a311120f1c44b4ef3847208d48894eef80d601a431685dc9ddb01ac0348ee98b0a176a73fc6d91cfd3b9e90b8ee5802a08a2771c1bf028d3b761bf83e907993b3e2a384ca8ebb011476745278712514a1a2c6a10bfd000e293929880030c84135800302d60004003834480071d7497e877d0e521f34001809a9db314640b84ed5836a0abca034345853a0d120a0c1ab01f20502769c3970cf93b3e06e807c8c4f09643bf87330c4d3b1e235839708813b1639a878a9127224c4ff811b1609224e08b811d14e921de43b811d1125231608b811b11890876033821c9d8701a4115802301993b0642588190b3d2006400818a9d7f1a6492e4ebd8c5a381e34f85fc8fe70e7c3f984bb0cae196c2d288d505a91fce3f987f70e6e1dac7034ebb8afe167a747c64d0c9e3a3a75cc6a106a617e275bc1bb08753ac634286a69d5316142d54df78b5a16ac02b8df69d4b0eb41da802c80f3004c03c4e9d867a0d9a74cc051015d3a5e7c0913f07da450274ad131228618048a64e93919a055a748d25905a5243e35e894a82af055c49648fba2e640f4135917c91ef14ec08c87ec91e71a542c191f88cc31a7c33048dd840a169a458c09501221504297489d8d3217da423c69b0bed13861c292da84e3008c1144157921e3a040ab84e103aa211c461827110f624344cd86c10d9a1dac44e93ac84e3023c0498023012214e40b382cd0d8243c480f90b104e21b343b8832505c208a4873484789c2055c0ea88c3131a25ec1288611059a023c0108011012614ec42390330306049c83f487f8d9a1dac43f46f78dee1d5c25b487f84164e8a270ce8111ba21fc27048ad8a7a22b243fc8dd02ae3a0448688fb012221fc0ea88b102ce42c409c88f689c321fc16680210022024c04888f30256046c16a878b0f2e138447b4e8785aa39f63b588550d55266e29c89809263023c00880930046086414c4919811e024c14b82910c3239ca489c503099524262d088d58e6e1e42466c32b011e024c15d8e7c91930b1408b82d4917f0b1416a489d912a243408b889c916f4a1c9d148b38afe16820abc157062d22b604a80910aae14ba43dc6111319055e0ea81568d63124425c4157804608a47408157115a1ac443d8117110521ee4868117110e22740b388991166141443d48b38176004490b8091215e3ccc11e90b690f702ec0089217018a0094048887b116643bc26c87bd21d522ce17082350f6121ee0488f5105c20dbc7ac46b1804200440928023045202ec90b88b310f6141446681390a86499c45f8dd10d62234c10c88d5040e088c85c48ad804200440928e810126024445688b3116e21ec16682d50f161e5c46684e1859a1382456c157121a00840088125004608a474088c9121222b4443490d812a024429f8e86921323240108011024a008c11480bb242e3a0448489350272411c78b823906f2412a484c8c902ae008400881251c123a62464c15700420044092890911060b1c16a87930ea61d2446485391c122462464c8c90312057c0b38075123224342838de8919313946f4818902ce24620abc89502ae242444188b312260b1c16a87930eae14ec3f68916912b232408b811d1129232643d811b1191055e49881570a76230a498c0210022049474080930122225449882cd05aa1e2c3cb899b09c31a5c09c8e9305d1055e01182291d02138445b82cd05aa1e4c3a9887b0042004409280bb242e024c048836f02ae01d445f85091d223a5a270c0210022049401182290176485c74084e1110e0b1416a87930ea60de41b7815700ea24a42848e91208e08e48254e919d2a054c170907a82af055c79182e11e3513860108011024a008c1148e8109c23a4274cce81004608a4748ce9111593a5e749904e9d2b3c8c0a990989d230b34049809105aa1e2c7488e9302720b844d4816720a93a4e824832120853a46166879726ca0c940b389a913731a5c93848ad859a024444e82d502ce1e2c821905526ca0b8419244e1804200440928023045202ec90b8e8101860254048853d0a5e14c42a4848d0aae0d8427088ad068241c4791823906f24212270c2cd09c226e416a83410f26413c791875702a612e23f6c48f09d612e2270c53b0d2e04e4275811909c21fb425c4e8f89723a3616a8e898ed61fda743c49f0a613a160088e838046084a740c0c30042) (ReplayFast.packedGroup 6 0x1942bb856f1f6a3edc26a88968acf016c1fc83f300d649442bb91aa81b706cc26d813c80b7036c02d806b0ace468420585772335036e02d84c900ce01ac2b390d5029e46e48ce856f01b6467a2b3c05b099201ac2b388311e02461420691869e0320c402d806b00d23c042068f118472457a780c06b00d208e48ae4edf803e003c439c88d087d20c6264805b0aee159c03580691062457c11c91869063102c780456790e620c42b3487387ca01ac4398577244a251e95883ff080a4752439c3e500d64af22b3c06b00ca0f6c08983e5003e003c43990ad1db6251c1dd83bd0aea133433b85ad050a159a439c57306f201ac03283db018e02f40ec86e1065e3972418c3e500d64a9c76f84051d91159e007883081b7135c44b405b80d601942648faf00b601ac0328f111fae15dc0338f410ace03cc06d829f83aa0c6a06dc06900d601947c380671e82031c05e856d03b23f641bc836f0aee06cc7d28fbd1faa0a7c06d82e1089e21cc9b64f1180ca01ac0338f4102a2225a02dc06500d64ad47ea805b0f3a3f5a446cde907750ab601c8183023d089600f800f0a860eea02dc06500d64ad47ea80671e823ebc6d283db111a04e409b85730ada3f642b392cf0dc2185c227806900d601947c38f1100b60a7c1568fa50c723f7202dd2d500d201ac0328f8700b600749999383044a43c296ac06b00ca007404590f184c63e6a788c0bd00d6019400780d501563c42112c1e1054a43c4112456787ca007c00785050776159a967c37506354ad6032806b00ce3d042b785771fb2135c7eb529d8cee13424d9c63b0bb11d563538755081d159e03580650ace4a747e345678f5a3f441f38fea899326cc26485671e4b01ac0328f251f8e15dc94ecfd507fa3f6a792c0651e4a15dc3d68fd09e4b15dc1f583e725691eb61f8929c8573152406480c700ce019400f801b0d8a0ae4a2a929b09b61eb44d349b39e4a10141ff89b30ace01ac2bb91d4a59b09cc04f4f25936613240358f25256346d420591baa54b185475451d390a21ab2850c4db112d26ce1fc83f307da13242b38577238913262b384c907ca007c00790a10776131c4d983f307f215dc85449b380ca0f9400f800f0776131c0338f171e62136c28285f31365428603580651e4a474c793d0a1254a3c9a91cc19325dd474e9588566a13b1dac16c509b8a5e14644d34f258aee159a5f5cf21211e0fcc84845678ace0f9400f801b001e15142a183bb1e4a04b45f550878d121aaa792c01b001e04b403580651e4a3c9c201909a9e4b0fdc1f48f2497d701ac0328f2d21460fb484e45678992159c2a485788acf0f948e980350ace0fb41fc83f725aa4724855922525ae481a2b3d1d300d601a42b3915d081a457a2b3c56723a600d41f2806b259a421c91c8beaa59b08e48e952c1a5161aa295ed2251db5474e03291d300d23e342b38fa704763fba8e9d1d325ae0f9403292bd254e489496083f504c21b82960c3e5257a4a9c035806507b61b8295ec06b00ca4b3495cc3f508023f1a8ebc0c9003e5154967800aa3a701ac03291d2a38f0dd4370456780d601942b391c723a73c9c79683f51e61471e2b391c707f20fdc85551c780d6428c20690a68acf4b5c2b351b9a3720fdc1f991a6a3734674204919a8acf159c264463d80d601948ed923b0c7a0fbc7f54edb9db646dc20691ba9db7100c20291d88acf0f940358567254e4b048528edb08063b22852c3ed07f20fdc8e445678a92159a31ec06b00ca48ec7f74567a57a18f42bc44c987ca42948dc91d323ae0fcc1f683f7257213248e3856723814ae685291b923a6475c96b92b88b4f184c10582d911aa169a95cc3e507da0fdc95c92d5a54e3b3295cc3f707f20fb401a83e50dc248948e451db87ee0fe41f991e0a3af46e48e9806b215a46e48e9856f00d6475c20691daa3a746e485283e500d601948e992b925aa4b847eb8fd507f64b747e352e180ca474c95c83e525c23f9c1f392dd1f994b8603291d325720f941f783e925ba3f2a96fce4527714b762649239a4724b5e00d800f033e049296ad1b90ade474a966c06b00ca4b267ed83e91fa14b0603580651b5e36941f48da0a57303240639320a5674d6c45f52a7803e003c3418681077d132600f800f09920eea8e9c06500d63f647f683f51fe146e6852806b00ca46e48e9856b1fb23fc41f592b11f9d474e85291b923a64acc95c83e70036003c95380651fa14af60648065003e515495dc55107c54ae685291b923a64acc95ac0651fd54ace03283f107d64ac47e551d3a372429403580651faa474c1fe92b11f8d1ac629b86b0a3a746e4032806b1fb546e603591b907fe0fb42bb856d23a546e68dc90a49cfb39f49d652b1898e41528dcc01b001e4a9c03592b107e615b48dc52b18aee15b48e152af8c9e0b52856d0ad0812102c8ec50ada3a210348ea50a580d601948568f27214a4284952c40b214d4296856806500d63c9c85290a7081a15ac85150ada54a0fcc1fc83f7215642a42b590aca54b0194797806525494aa626c8896a54b15b42b78f2d07de3caa951c7910eea092294ec3eb1f954a462bf860f0b4149fe2c285ac9f533ea47c847558eaa214a2eed28705b117662ee866b0bb14946928840d07ee4682928d19d07f246b2922c3ed232d48e600f800f1c020ef226fc65b0c9e)))) (q (q (ReplayFast.packedGroup 6 0x1a642fe537b8d2a17845fa5361886a4d829bcc69926eb142492e537384164dc616282d29da70e54769536fa13a1b329b6d27f0bb23d043d05361a6c211029b4c60f26d110d6015801708694d8606093608c0b160c30e8604a6d7121431f4ded9bda1b325bccd2d0c262de29b4c61116e94d9e336852ca6c30b0496b4435872e0e2421a5359823a4c2a6eac2c51ba94d5e30d82b10c814d5646a82d6a6a30ac4149530b9d1e4c2a9a7c23306c94bfe19e92fea697183c6975289a5121a9a98bd31708814d261c4922908814b5e22f92d6a68f081c70d534188be110299fc7930ed61d5c366865309794cee35085f89b87370c25e5339871e119c2205335884a012c21647ff8ffe21c2908c2c524214cb60b38ae8a5d74bac3554d7d8f461a146be4db789ca36da995c335257925d602d8974a6530cf495e5327804e0992989c0cb26254c9608982d4a6470b1416b532182360b52965d2cb0d5532fe3078cbea63f0c6c725531d8d220cf437652f98d7a160c343883f25f107d60fa885e9cdf1b04737531b8eae207a98bc397071216aa989c2650056514a95ad2b510dd4c3693b86ec837f06fc0838178a6171aac984c84b250e1fbc85253078cb612e2982d2110d594bfe3c788bea54f1aec95352f990961aa297bc685130620ba957c6fd0df2212c92c92af0d514bd62c292f48dff1bfc25e52f58d361752979d25905b14bc63c582d2a4cf04e493352ed823a046c50352eb8bba212a3cec6991519043e087879c963b047458e52e3823a046c4f952e1a42e10a2966c48f25994b7600b8218a5af11ac3214dbf891e36fa479c6bd058a23ca6c7cd8f03ea4e8a722ce450d554b561e385c08c17160c30e860aa59b04746dfc6891b7d4af66cf91eca56b21349dc52b1a4b20b52954c1b701994a9e37e884b27714a3e3b88328a4a30cec3d84eb18d761bf44258eb0a4771a148fb5225a4b60b6245ec05b1179479625f91db9d120b628ebc05b12d146e634c85f8a14b370c25c4f478d761a146c5491d923a1ab2150c6891b15000615080009c3b1a4470e4b09835a2c22112c5e1044939fe36a8e7e9dc70394040434f854e0d3a2e6c46f0b993b7e23a8f46855b03d41564edb80764b323d6c3f90f593b668528eda9d8306bc76c4e4381aa02726f0c4951bc1271e06a89c68f9b0a9c3e647c185521f0222ac06308a9244e2a189129c7b112c7604e3b83863b7a71cc60f1c7938be0838ee29c5b0cf437748058a6e2012550c0e315411ece06887b28bbf0224362808d1c76490471c808b1c5e4ba471693551c8619c433485de888f1b140be802925a6032ca2981c100150ae6063806500d60f6c36280c90d860ae42b184468007070c001490f8d82243a457c28323711da6043808b11ae22bc3b488d0a37346e4055801504c546e60608263005611022efc5bf0bbe261a8cfc46d18d5461610582768e271c4c8f74d8d8a0615e24c1c84d0d5123b630a88ed13051da66c6820b0ed220ca476c6170c1a021c04588ed0416262c13b87811b191fb608d87eca2b71a2435350f58cda4972878c49f1c2543761a98344a1ab179410286131c3542b640c8772a143009c0098218a13707a4116504f86f226821e8c37f07a1412e07180aca03f014c0964fe18a6e3f827f6d1a5236218048b94fe18a762bd27ecc54309993ef67de853714c93ef6539853913f13d8635183de9e8f0fcc4a34f418d4616142ea410f821e48ea3cec10f1fd61e747f7481b99ae0474574410fa3b642b2001c10f0005037606e881a953b01d454e4f258a7a127c2964ef58a724a3a776c58d00593b061c084368087010c1fe859b074936b61018207155126b630b82c0832f065c29e8178934303ac0ec82c1078715141e1497da1063c8407e905a91530fec06a844d06fe22a49058edc91571f9c23b48a987f600f406a84eb074636b423b4567a46a076226ec081245e0304262c01724610896343857d1d821aa202dc067098a089402d84dd07ee0fe487044dd80ce01947a383f51e9513162bb8225098a019c03290f51e89131602d822500ce0fcc80f422580b613741f683f307f213148e28577044913762628f250449132629b8491096d13164be82250ace016c26484dd029e22a4262806900ca15dc7c585bb0ada26b426d8fe8898b0f94912814f07ca22ac28284c523ae4a9c00f800f0dc20ef477686a306ea0c52455c01f001e0efc4558eed0d5e142a455c06900ca22a445585bb0aee3e2a455c11b134122a603285771fd5137611284e500b60f940358069003e003c1dd83bd0a0a225c77a88a909b613742ec8eed0c361a7c4558f018dd647cc355497d80b608942b6806521ba136c4be4edf8a5205e231ec5710dc110d610985b0844b016c31e805b044a13240a7856f112e136c02d83f907ee4792112c4c9044a016c0a892a8844b016c31e822500b601942b790a11fd90896032805b0992044c1128fcd07ce3f9c2ba856f09a63fb426d904a844b016c1f284c90226159c31e80651b5e10d406380bd1dbe48947f082250ade481c7f691c709b607640ca909b1ec1159e26480650ace3c047a0814f02a23ed27a0cf0100b6019c0328f3d07ee4362780c4c90ace019402d80671e023cf41f98577209d3c0603285670992053c2bb8f00906301bc37045678ace01944188f01a2b63eca418c56700b6) (ReplayFast.packedGroup 6 0x2f2e351944f0cf92ee65dc8bca901f203c6ff8646a9870cec5d447a986761ea2a60c5f30bd230e2779c03300ed30866108f6d1de64412982c203260952fe10193a2a97b0c24791c10b0cf936266c4825118fd38860288f231c4252f2a5bc5f3296d52f6791880f1c0552ee5b594b78bd62e72a27c2cf297549d693a86e0901f014440753eb818218d2610d4b718413c8e7918287289e4faca1054bb85a200b2a27cf23050e0cbc30a8681289d52e631a8644a89f329c3209275a4ea002a8f9c68523e53c063428f0098570c6c0374bcb98560d045e54f2380a23c8a890d147224208d47da4bc9838a0d725e3cbc90c3a2f1a63dd44f189531de63d861d18ed52de11f82331f013c8e19786150d0216b433885871e4552d692e920f0d3a0c42527ca45149d52ce7dc917d0472452aa58c4950a964a02a57c54723d600b409084cca60b313c69e82c726093e8619a8a3c984344d47798fa0978330841a08bc097730cf419d8bb8a95b151441e41038206041433e54ab8d36176aa54c2d10609529e0dd835c996332c489a823d1f4152962a0852a83eb4e8c19d81f4a4ef49dc98e54a38d12347a95ac4a70a59216619a8858996308ec1228f80994f15143704c9fa56a48ca508cb8916c613bc50844e7993e528c27a84e71511327e6a48a7d09de3372527ca4f194d291664f84e9193e13dc5224a7f996213a427b8a7ea94733a42758a5ea9431294220549f84164fb264fcc9f09e2290a658ca7309e234fa5c3d49f170e13d42758ce6949f32c42758a4e9ae7340c2768d729b6f13cc27c8a7096ff1a2c6db4a0f96fe13a427b8a0e96ff2dfc2788a0c96bf2d7c27984e916c12d7e5bf84ed16bd328664184ed193d321e65084f3190d527e6a38a7b09de336a5c3ca5d09ce2a1a50bcb87171a13ac50b549d990a2ef409c8a3ea93710b499a9216a41b082c9064427a792109a705ce0b0a6152662bc86370bf9525e2bc855b1b394afe23592bea92b121421654938a6e343a5f0c53717c1524629b8d24a91f1aeca46c6bd1ab5522e18885f6a9130044095942488f74f5423d531ba6361322a43c69d26e95166a2c885aa90b410c37647ff867a1ffc98e5483a4121f92a40c69b26e951fe69385371a2151f61cf8ccea8f7156c3014da39b4617f29e2c49127894d562a384cc9c73082c9aa8e38a80f501c2d04eed8b163bb2258c20b096151e632d851c9c8b1a1472251d3a3a616826dbc20b0c26209c246820b0d160b1416987910ed61cdc42a85a51b6e1aaaa3bd08b1c7122ce30788b2a8eb17849628e1aa8e74f5423b54718416364a9c0c62d1d7a190421e863ea3a71cdc8e951f589d24842258d381095e12c49f94b858c26183c5c248b38d4e47d4459546fa8b21e2a98dd31b1c71209e1628826a8db0c4444e5321858a4c82869c14f21a551ae7169277a4ee4dc2979c57f0c0d09de10592f304ed51a61039468a44f1af49135469a6e223544595467a11622ca856d0ad0495519611185c29da711ac7699452a8c7178c70d546191aa16925bcd36916f1517e07e8428a8bb015c10951f38d5647cc37653af88d24d7a97bd3af25ed516e96387caa8b3498c28e54578d7e1af469254178cb6505aa26c051034d4a7e02b929f07754dfe08d937ea8971aec35e8d88a89311a422054458c62120431f544389ee4e826cbc6891b2d510630a927ea87f152475e543d873250de30a85b2a86b343c3088b6e9027204c0d35423802a00ac1dd464d8c9a399a714c6810b0a38a26c9cd930ed6508c16954338bd217cc66c54318d7e1af46a7542f858a1a2c173542d85660d92a15c05b111150a60a38302a84f11a4235937ca84b024404781a69aff1afc35e8d7e9b2721546c954238caa193c6c5542187121102a0fcd3b0c222df2a0ecd390c222deaa0dc4e509a54c96246865b2649506630a883ca82f080c16954158a9648ca9d7c5e727724a9c42491f10a1f143c9d754118bb6175ca07c46f2461412698e833d20914c9699284d0a81b07f49ae52f3a5e61e0aa05c20326e150261c48444a5634ac432486551d0d48369dc91f7a3ee212c32c920ca80f193c84554058c2a4c5e22f9316a807235470d4b218c26500a555cb210c262aaa97fc11725fd500e1058dec8b1b1a8c2c6867ca803038432153ff8db618fa6b3c6850d12359a9fec40708020fd48da53fba3ea1a9a9fcc05507794bde2f392f70c094fde08988bea6c318549b052b19b161be432792b0a7eb1a143438d36a723160c9c853f3a71638e29f7c60f0c222aa29f6c90905b14fae22f846b0c894fa602b805309a110d630a8434a7c7185431f53e18c1e342a388c7110d514f5e19e88589c7f183c71f8ebaa78b12546a353bf8e6e43529dbc6130df935962478d64a76b185c31f53b38a6e3482913d2271d751c3638687d0a3f3046c25c45958b2a47e28f4c76b23d11e163c287b8a7631a1c6c553af8c3a1a3437553aba5ae4d7a9d2c60f1e8d4e8608d930aa72f121432253959096045c2ee4ee781ce3b9a746ce8d097d4e4e1628dad05a54e461e385e709da1aac42887410b814e3e16286950dcd4b562c1861d25a94e3610380751e314e2e46a82d8a7131a8c184538783fa16b23a8c7b90ea2057a9c2c11b13e94e0e1059211a42247b29c0c6ab109620649438e39096a0b62983d30705ad4dfe74687eca6fb)) (q (ReplayFast.packedGroup 6 0x512921c2431e3547de1c49448a067017c03082ea82ff185c0bf4db38a7a155c2964b7d823640ca5b8cb710c96501a5b8d1f70d5123ae08e853b2615141e5b8850716f623ac47785e90bde2ddc5ba861528824c140fe8b7d1b62212c94393a316892dc65b8850716f613b42748b5d16de17a42f78b77299e2dd2283cb710a0e490c6d99487166d36ce28392430a124dd475f8db316f9490e5ae85eb0be22ddc94f8b749b671a5c2838b6f091e19a4335869b16ee17941118b750c2a43bc2d6839903fa36cc08d8a0a9b670b1416b878b0f261e5c3ab924f05ce12f45aa83410a6a490c41e45078a0a497434d8b770bd62d74283851b25262ddc336866b0bca36cc5ba54f580ae50441138212a9e7150c2428d8c942f19dc2968531072e51223cac79524f1283e5078a169017153c0b692e71015534e27494d31b611f8634887e0a9e316fc2dc91a0a5f706dc04880ed25f553be0db8176943305b450c8076a9db06cc26b8d88a9d7116476e54e9889a136476e54e788a60e141e654e588222182a71c1071c751cf6019873c86d70dac3704839836620e291bc617246d39f63448e7ca9c30cd4a6d54df80b625aaa6ec11d117d536e1638324a9b30fb48e252538a8e494aa6bc3b121dd12fe29d84bea64b1b0416386e6a0a34a1c36082c70dce1bf429a93249e2f411c033806520a208f478b4e6b9cd61a9aa6ac61705761902a69c84b0fde4932a68c6a30e1619e418654ab8b0a01ac03494aaa53b4a742d854cf8c2a53061d88ea883ef07dc13254bb8ba208aa1a7c1ad069d4bce30792f2a94b1b0c7004ebb8c1e3aea76dc0d31db505ce2a08172841f18641074c7d8d7631f2842c235210950ce01f83f506fe166c25983a6806f0ffc01b8076a83f01549258126a83b162c9185387808e01f29b0c32f194d4c3630a9305a7021982981c11d27594b7e02a83baa53303b4981525ba4b64eb2936c1d71c41367e6cf86a8a2df0b1c743c1171d0d436631880cca127156c5464ef58a72124408c84b924da3bd2710c355019935ce31a863e9ae3424c7da814f21b133fe76c8fcd294a3fba088c66d0cde0442671c587075e16aa5d2cba519293306128885e993f14dc4c0400181a6000263dc6790cd60c1a5d0c4f109f225b250cd2e70e35173e2e7867c90630cec50c470b8d46176a140c4450015083e2c4820f0b5906560ea831b032a0cbc14086150d0215143858211245e20c251ec1b725310f8e1f18cc08f134d7c005470b8c2a126c273c58928a9126e1328298832b065495284e7075e185493f80570b0a126c27281d50d02084c0f4870b282219b40cf8fd889cf4a7c0ca423186764c349d1419583aa0654a0e8789046106560ea849b032a139c340861509ca1c2c6b9819f147a3f64163848d17424be42f38cd0974333fc2768d70947b30fc27c8a3c89cf0654273849a96bf382c79241958d0218540ea849b09ca06543858b5f193e31eca6084e5033e0f747ec87b70cee4a1c5d0427584a209d264fce21168a322e9dc8c2b8676367a385cca70e1619cc7094b5f96aa080c64593b9109622dc60f41958d02185424d854503aa065424d81d51856327c5af8c7ba96e4ee20cac6c5194e4d846508c9f18f615240ca852e993f50cc27484f30bd2338a63dd2df193e0cec63d4ca1994213a42798c84990f448c81e826f22e530ae35d8c8716aa2d6c5d292a70df2530492c94be974b14dc648470ba99230aa24dc70b254a185493f805704261a0400e802309362e942418d9c974b2d1c3178d9c8937126c653470ba2de507c0ea93050461103e03a840e846333045d28c7f0e160acc1018231297d4c165be8d3719a2179c982516f83aa45bc3c44ec59d8a181a8b7c1d5270e45bc6d894b790aa4f163bb8778a70f36c442a8777168a0f745aa47898f123274626829d86760a7215ac34d278a0ad29a7c2c7299949d60b085491e490a76101829ca2df36c44259287297e307a63ec6c10d7a31f23eac6c10fa944463088c4a97434e1c9d14b9da74609a442f4b5b8c22326a438c24d10bd1e26a5d8b4f16b62e745d0833b0d1a160c30e86ed10da21bc43892870f121ddc9d1934f0b8540e69f58644a06f025493a4e21a96e3882811d02322de40e4137911aa047408c1348273206d408e811826b2221533619d8324a5af185496b8434a997012491752b581760b020b9c173256910d621a8440a53f1854952929f24fd5326025922ea98f4fac16054558c2a16b2a16c0c105814f16961930f04d60d0a721c03d1c854d161288d8e98db009c6365275871200b26e6c4450b0e0e242d84d8981e604f260dc2bb05350a060ea8280901f515400547c18ce61b823aec78f05a50a06140880f0c2a4f1402782130b1216aa385cd891749118e3488dcc87c731fc19a8c1a87bb0cec1b3429da98e50b2140c80f254a1d7430a868104ce0cbca648545194e19c436285b1088a0a04143927507c6002c1a18643069a118c1ad870b053a0f7430082db05fe0f6c0f087c1268a0962a52c3eb1fad4f1640794369acb150425381731c161504a52852d088205cc9144d51a78a35946a847e1a6e21f846e654c98c2a161c40785aaa98f22dc3db4c8b8bd217cc6454e218bd22d9a38ac6850e2a36c2407c08f0c2a1a04710927f0a8a203c14682b90937126c6ce54c584a207d26ffc66d2821) (q (ReplayFast.packedGroup 6 0x95e0b580070186095c4ed89e1128a4a0c1ae895d06760044011822b04323e0c11b8f6e84af05ac0038da50b761794061802313a627544a0928306ba256c19d822b1f0507964628f6682d7001c6d280c300420044011816b02de16ec48d88a5029a08640f28139046e3cd20b7c0c50c6a008c11680951f12024c0b7416b804608b404a809302d6095c7c4816f82de3e4c2db89d884af1b8c06180950042024c2dd89cd123607940a685f1114a04e479c8f431e9a0a9422983850c0218ac3868e2683cb16ec4d8416b82d616ec4e689b10b76246c0618095011e00840a685f1114a04e47828f4308a60e141e7932f0fce08ec79d863b1e8a035423c416b804608b4061802102d6246c4d8814d1e6e04e4452416b8042030c011822d02d6053479b416b804608b437181411f1e1bd40b584d90ada3e320b5c0931efa02447a88f8306420a9c0d580f9012a3e2437180c3017607941f294e70f961f3c97393f102d60d2c0c0836303b107964b685e3135505060488f51035602547c4838508a6009400884db0a32154c406932f079a0f941f583bd1f090266011822d0186008404c869913b605344da85bb0b6e3cdc7c984db0de23e3a04cc023045a030c1b08099123e27644f4894b0b760d047c140999d02008c11680c5012618d404c814102de16ec48d89e1068225120b7cf7d0c023e4a0a0cf990c023f1204cc023045a02547df8f431f124564170891a800f001c7ca80c306c2264c941835c800f3e546d28063012a023c042809301223ec44aa8e811e7e079461181411e663c1479c8f491e86146422c8385086e0a9c28c83210fbe1f74059877d25fa0b7c760816f0132001c3e641e59ee6243434d8025002252047d1414192aa3a0479f85b5011e0084049809102823c547b18f9f06420a9c0f287cb26864b9c7188e351ef206040c194131e5d079604a8fe3070a114c0128011079e0f941f583bd1f9d050634d85b5012a009400880930122116426d81411eba3e7419082a703ca0f541e9837f07ca3f248b083be83cb024404a8f5d01263e740478f130f964d0c9738e311c6a3dd40c087bb04ad05062da808f012211543e592e7028209c4783832101f23b020a0c4550f9e1c1491584db08b206c404980911ea603e428c814103ca0d042a942718b6a115499784590362018c0428091054e3e5c99980d301aa3d547af827113653cfe2da809501223efc7ac92211e7e3e5c7e052218d360094008948122c23e8e92e83bf0ad61eb44b34f97870a114c28c922108a92556941867f1f4625547cb89410be252044944f978022008c10c809301220cec7cb895a92ab00440118219012602444ea89551f2f081c7cb4fa38022008c10c8f6f018a009440780c3048226847d14fb193a6004404980230122253c10c82071ede3e5e7a783211ed13e563308f95113a279404a80931f2e3ec431686011f75079604980911ea63ce47cf845503ca3b027cac62d00464c042ec4f0d9e1a3da41398f949b4b36944c94f73818a030c2b14da5811e36941ed80c30022024c011954f250608647b9955513420a42aaad2b504823e92aa7c02304523e1c008954eaaa717944e955519fba16e47c3554f846e08647b952f5818a3afc28d86349fa7024c7cd80951fa63f7430089e525ea2762951d2a305ad553630b883ca8d3183ca3453fba7f63aeaaa5c6cb2a5f17bca9754858d861b829ffc33b290a0f7208ac2cb022a0b524f7d3ff0af1078e510811d13dd04fe079813e83bb07740f182d2a6b71a2c9ad93708cb31964169553d8f921fea58ad53d162a19fc0ea831b1d651db63b694e69533187454c553b8c2654c2962d2c50b3d2c56341953b162a13dc08b8b00aa931f243df5547889a482e90594e6a44f06c46c4403781b200da6a3c60f244d2c5633f86831a8e047458a55458d16367a585c11b1615550e886863eaa7b550c33f86832a7a351aaa1c6810cfe550c08d8a86aa8717bcaa0c4f7150154fe2448646aa7b1a0434185ef1a8154ee341953993f6047453855378d460c32194c2c704a20ca2a9ac2072795519634a9464a6a30cd48f38365049a4d42939c53b24e554ce36091fa87271a0c19783928a4b08149484395872a1494a2954bd860a0c240e294bd028d54c61058b709083005442047b182ce1ec2a97c20716e144ee30c85aca21b11c47284fa9a21a3ea47bd510da21a08e411a911ca21b443411f913aaa5b0f0428183bcaa570b2416a520d8d0a184c906526b8d061b1429f86e0887b4df421e926aaa531b6c36f8296aa4f203c1c4800aaa4b0154265552386820b34191552182020414296551f8a8e1342a8ec0932531462e8c585bb2279546e1358506aa3309bc283551788c20f82a8ad515224645f4119914aaa2b5454120823722695456889823b2209410e71085f89d3b410c74e551381da15e28e7c53b0df94586282925ca2b3473c8ac85b722c1473e2dd85b9239d544600b807caa1f081c1018b3eaa1b09c4066550b845e08ac17b81f2813700c404d413d81f204f2854c0f902d9429e85483f3214d54262348526aa0f0ef40148124aa0b136427d441188224f42a81c03100ed54066c594ff8d161a245e854fd88be5082a7bc01329ed53ee1668324a9f3186c5a354f780520ef2a03c7170e592e8e0748ba283e307c41145305808e04aa949c467071e) (ReplayFast.packedGroup 6 0x5942ea43d58afe1a2c41343cf891e13a425c434b823a49ca19cd1ed24c2479a19bc99b11850a9e461853b12f509c61d88e0d122509562a185031ba1086e0478093120505062818fd8800f050400385ef1309050606280250022008c3408615028223340ab821b04aa0dc41bb880f0426481c93f8d7284ab185406280110046190431a82538426510210dc6150d021b0c75c85690ade2ab470141418282212c003889123de25fa0a0c0c30176076430a85450d02094ca42832f0436243c0a0928700fe1bf44488007012a023c0498957125a141c4c0897f131a094434484f106524e8c965851304e640d2129c6150d02030c05d81d9000e1a94062802506ba065440789a10529086e43d850682d7327c4bd4141818602ec0b581d9119a24340b58895018602ec0ec8091012a14f4298867b0cda1994297856f0ada00840a38011024e1b14012802302ae094c30a821b078205041b88cae828302ec0089217085e0502129d20306d60dd4183416b921a001c35280c3012a00840488541116214c42a481470cda19ec0ea856f115a0d74a448803132a53e40b541f59d3a38b20b5d23310de21340b5888323de245a0b5cf010ffe29120b2d2a50c2a539431f4163804a0084254414d847a091483641418176004403e816b28a20d2a003c007018a00944c992312902051204cc66f0cf2175201ac697027239b200cc3f9128d001e00380350186026433f814102c600644d08918803300640a080bb0582090c122805d012a023c04280110126008c0488213029a444c88c90e3222e4084887822b05ea0bc4229838507f203442da90bd222a0f3c0d582a70e1d058e121824500321a740a080bb0022024c01180910bee05940b182c104260534871910f05e20c8488a4163818602ec0b14165818602ec0b18243048a017405d8095011e02140088093004602441608213029a438c88b9021221e446417a82f108a60e140688031217a44544a581ab01f2238c153824f25b5058e19781d8803300640a08310829b02ec00880230582084c07d40198032030c06280bb2a1a02540108091113a211c2fb8271029a158c31a823d229243048a190e7228245342db8f9682834a0c74940fb847a09141219102813302640ea89e5000e08f402e80c50186006405d8095011e0214049809112c603eca868921129e3a041ac8335226643a481591512186453c12a825301a200c40d580f908a6138207dc963013227940038245047a017405d8095011e0214049802301f6253c0a082c1120a0944897916d22d640c48b4822b07f2114c1c280d106720cdc2da9330828300d405d808f0022024c0118e7f028226b49b04141865e246207dc09913ca001c122823d006a023c0498023129e03ec19781412a520a4414b94250c32317a0a0c32f011e004404980231cfe02ec4d68ca681f702ec04982c1120a094489782f122cd02664a788d913ca001c1218245047a008c04c822b04521a8c07d88cd120a04ce30882750fa61e0a07dc96327461e2c943926326ca1edc07d813329b6494419989eb115a17e44da89c30a9214e424a851c82670c841b240fb83ea363c4f58167115a270a04cc8d901f604cc04c808f0042024c04890e5204a44040c1941320d504ce04a808f00420244884902f21da060ca09907681f7023c0108091205a43ac8838183282641d204cc5fb000e0264047809107f203ec813901d0642059c81589c306da24344b189a30a7654ca07dc38508a60954128825300ba030c042802101220344018814101f6027c393871d0d72540c0998147215d05060b1816525b5026602e8095011e02140498091228640a4873914122620344018816302ca114c1c2825304aa4b6a003c007013205044c986150d3a191c179c57724b9091e49d8251138105be2dd8fdc828302640038681018602540b7928302824aec4d0416f929e0bcc18d89e50562091c179896302de094c4ed85eb10ea008c115809107aa450487982370642215c9d143d5818a02540478085012216dc2dd90292286439c8a68453064218ec31a918b228a1bd406a93d3229105be12389db004608ac0088093243205ba179c24713b62794011822b0176004404988cd129e2414128921702dd091e0038011004651041098007288207f404c85850e160bcc158821f07aa091c3b992872746253a1eac8cd0b0a1c2c3518681018a030c01285f705e2203c4d042f38d02030c05d808f01261854a208e852a520a5c369832f0acd02660038099018a030c00c80bb2a1a3ba42ec869b0d3e186c179416f9f3616ec7be40999d26001c0a080c507aa522c34c80990c6a05bc7e943d58626030c1ac8023045a24844b1894f13b60cd48c543619e1a0d8478482691e1d0d86135826f1ed505be0628635004608b4aa885bb02dd0d2e04780931e3a3c7ca8d8f028617030c0ab835885e724844f58691129e3a4c9ff896285c33fe42cd900482d7023c049816a84e30254048866d04af14f4298416ba0c64204a8c900a800f001c0a0c0bb0022485a003c25702d6001c6d282712aa616dc2dd86e305b6023c00880930046024444e822b04323d9c7be8f511e163e4c0ef826f02823e0c1a7830b0f99050637182f30dea3cdc0a08f8e84e300440498023012227344ed8945250625741158219040e4e8c7a78f691ece4a1c190823b109d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230e336867b060d229615d837a912b1cb41ff8fd690eb127c3428de909a213941cc93fa90af0b14743484f8cee43ba41cc6190b611cfe39f811e83df07bca0548318c36535238ac341059a04e42788714903b0944a91480d858a2df442591ee9007185c935475f8cf219ac18245fb889e06d43bd443780ca1084a5743e387c617ec19e8341145902ce02389e6800b113c06a851902da1d7c97e80b30e5210dc002809c863f146418f47d183d2397c10a945d2549173e028903680e30f9428b404380e2010c2e7407180e23ffa3e6c6010c4d0a660f887a1053107ce0f9822a80e301c46de8dbb209e40023a5c04b242d1cce23587d08deb11341f3881c8c530fe4713462388d214a4a2945d38dea096a2e7cf03048a40422e5c171082f1434a29438d8b96174c33e434f8b92173a17bc451055e4cca17ac0e9010102e61f3886880e302e48088071047a3fea171c6db0c8d02e60218f0280e301c47fa80bf01723c0c90b8015100608a205cc0711fea400417182f50f4101c617b82db00863c0c05c807100ea404c17181b7037a07a472f8e33201e52ec2da90071072136c22c874d27b20f4a17bc0bf045200540f4921705c63c0a05cd0111e0606a46de8dbb037a090c122900f1ff240047ff87a105ea0bc417782db05ee3fd480181b71cba3fdc71982790d663ff43a2874b06424b9c05c8ec102e23b54804850d1da6404a171c80d1ff101c68089001047a3fec0388ff505ea0e3216fc4170a2d01c602f80710376400c15781bd201e1ba422e81b71fee02240d482e305be4fc439986290b6a08bc0fc82db069e3ff21c6c229004e0522170c0eb0691090603482fd0cfa0e3408591eb0951010e80088571fea21d480387cd109e400c808800700ca061490c88311ff20b8400a824100863ffc8058ee70c762e8c60a822b05ee404c806900f0c463d0426c86e91ad921d63e6901101ca40040c280811ff2106c1208fff1dce0de417b925d0635215e3e68803029520c628a900d0096039403e91ff082a402c41890068f9b1f347fd484fa0020bc477292188f9b1f3411b9010901b090c80847dd82123c8a3e8c06501ce0332383c1bb134117d6009922e8087090c1208f031ffe4004418900d0a2a401407e8ff90bea0194003910d201e0dfc406844d1b7a36ec1bc89a103723fd426d83cd0f961c0402145f59062403428a900506fe203480987dd0b6e389c7ff87d101fa1c1c17085f50d4a4ea4800483181ca0f1423a84e510621094040483180964862406c3f307de0f9c781900d0a2a4012401c2f52001189e1548626872b11a41ca47ff882a020a3eec24504823c0c3e6c1851ff11cb63968fcd07e64702396c3e707da3f9a395cca9185a32dc77a8ade8ccb304c65e833518e5198e3318bc50682309a331c33d06762eca2fdc3e31f4229421f1c5fb145509be5dc83e284d3198c13782692035198e80a826b217917462e8811702362a9a2e8ca0d023a27b21fac07b134103be15d80ef101a19fc15d83f506263b9c0c2886f100608dc73043f58cfe0aec18d83f50d021a0c15d8dfd01fa392c2e88eab0a2a198c759859b1a16046c53345d187ea37f403287cd162a4f7432f86671c2e0c1c26c84d703763a8c757846d10ad0fd63e683f4889311bca5d85d1005605121fac68326090a1e00a92ee81df03bc33f82bb0636213a077c3f5050e0aec45280ef10ea1a0473987cd057a0aec13384488cc719fc44a444981b219fc34189010f661cb418d872b10621c940a784791c2e11241a440ef87ea0a1c43a82790ffe230c6ef80ef2682376a077c63b1bd609e43318de71b921a04739865f0c0219940778dd70baa16dc72f89d70fba120442b46659bd61b5c32f8665036e06ec0de8dc10a5a17fc6e98de30dd214646c048c385761f3443a88c304ce23160688900918719fc341831b0e5620c47538155116315dc75548a58cfe0c6c6e7489586363a82448c04d0259220e02b83c090eb0aec437428785760a1c437c67f263d1f76340867f0fba33f42f78cf490af1a0436c82bd0c2e396421d808f1ced213e1218eb2906319fc18d8dfc8f9b1f3434090a10cfe0aec18d8eb30486392a413c0d9137d1f3600982bd05761f323efc46f02891f763ee85b90b763b823eece750b6e39a23e9c4e919c11f3690b880c87eb0af41f287d3104e1f741fa8ef11d963b5c1fc80831b550fd641387dd0f9a3b4476483f507f23b345d18da08f9b0f943e647dd8fba209c3e983e50d021a0c1dc8eca8fbb1f7441383e50fbe4f446d047df906210343e982bb0fbd20c641383e50d021a0c1dc8ed0904f19fc15d831b104e1014759482785761f74406c67f0636366a401c67f06263aca3ffc02b002e39fa3efc67f06363aac2bb8ea68fbb0f9427047d387ca1f4c1fe83ff09c236d23e9c3e50d021a0c1dc83e51da2102c2708da08f9b1a0434183b88f0700241e6470f8e1e448c8a5877d846a3ee2387c70f047a08dc7b6470fa20a090c7c0470d9402046c5834705996252ca2fdc8311435053677d814d1e6208e483e41e5821a05da0a6c14d04763c6a07dcfa90bf603ec0f246f181d24e1a348c33d298518ae5fc8c5d066a32a22fdcfa90482090c11b8f7e8aa70fcc1f38fd08a83039c041451d87fa4742270c0e701010efe00a802b077d115629d8d0c82cb16143168ebd0d3e) (ReplayFast.packedGroup 6 0x3c773806900ca02f4160821301f53bae8b085050cda3f62773cee70572031c07789a09dcf185c0348065001e007407d8c0b0c8e0ae406380bd03b20cbc9034ee58c320e4a770c2c526fd3b7e19782929daf15f448f4e67865e1864a5640b1816201da2d4c06b00ca10b22cac5951ccd10ae15c806b00ca007c007842d0856481c2d483c09dab136c7d74ed3a09a423c26d90949d9701ac03294949b1b150c6c64ec98a8615e2760c1611b653abe08984d29d5708fc7c64ea780aa51322a9c5531fd653648ea45539dbe154c7ed46ffa67e0b5432a865b0dfd3a8e36591e49d43151c26943cf8a7604641e74e9d8b1207a42d64e9b858e4a1c9d1883f03fa15eca2a4e8b8daa18fa744c09125513a1629e854309513a0636b85789cff02ec03e451d87d6147273dd1c923b20f9c8f04e77897e047416b46f5807a0f9c1bf86f52a920e9222dc45b07a530163448c049ceb112c23b93d5013d39b630b82949cd3140c72fc54309a5396e8f584d0874f12cc02083a69b2f2bc457e8af31fc2365a72bc1bd0af1109e24284269c9f17e4232857884b3013c10c41e183c20a9412c4e4188d6110260bc0b9182e2eda719c09324391fd604487f495a7135c09e41e583820792557cccb1a1a0e7c695431d863a2abc56945a38afa081c2d14e31a78e1a9a716d3e50619389e02583c09453344429d8afc944328847138a2909d2288a713c4eb09ee300a510ca2117da13c45fb45ff8bfe44342fc4e1ba67e0b5270bc20b13193856936890095bf186456f820f1d49383610392050bca500a6ffc32f15f937f60608deb819607626f3c6a10aae17e22d1c5e50b45378e19a927b29c1377e94493ac9bb71a4461f4dd79586045c517495d837625726e9c6df08c24a523b7c3670ede4ee256fcadf0b55373e0148017025932262f785f319112b7e6d482110b652afe0b3946f27590c960b3853906490c76557831c8003060c0004aaf957e2b7c1a08aae9b93243c08e8a729b8314e40b3811724b60622585cef70d6129ee19786df0db21b4c36e9513036e159a502ca05022e2c2a502ca7b023a28126dec335100d2afe19d8335157d36ee8f88e569b6f19e40f94db583ca49540bb4dab91d62b126becc9111d62b52563cd7d269d27c66158db08ceb19d4563811b13e119d608e811714651996763852a85af3a2416b46638cc61992333c66f0cce19d433d81f682fb05f42984c058d161a1460241378a7e04da232c0ed08c9154e1f8855284eb184413a4da78bde54d26a4c0271a9133e633b8cf89837306c330418d8a760632000c1ad0001369611c8e5a9b43114c90a4a518a86294205cc44d01711cce04a8732856b4b9415a4d9b81a2540a0bfc2bb02fd36060a894ec9ae31354a754b878c2e2e1a378c53f1b4d108e21186f0848f06ec07686c5257e0ae423280071dd60244720856f1dfa146496c8e9b0da6023c367951d052e4c3c1238e8a81c7038c6344d678d9e4daa6b2c6170935358630794669a93004c6b24cf9894a37fa67ac6db2931334e309918484ef184c13b4c1b9dde4e025c3c32b183516364ec8b86859f0b3c2c64cb781be31a2654c0df247107b602981ec8dd30494094805521e104f60d5813c813709ac04d451180a20e241de41b5836a1ba428848958c2a18bc1ec936c8e5b225439683f707de0fa47e54895912a32a420183fb1fa932a68da84091f8d225644a91b6993f460c8cd4c5f8a8614142bc4c5d824604847764c2d8bde354a611c61707252a9e19a8aa6982b08ac72f85890b592ee631f87a1082217625bec2bf0c2a54fa58ac62d21b92a362af8a8c95cf185c15d89ad183520d6217883508592b5e196926a8f0b43543c28778954f0b344dc4a518a0a1332516c53902ce516209bd0f129fa369a09ac137026a4b6a515c57d28c9286e34090b288cb11947294a0d8c2e48d2389c53b02321c4c1e749ed8d0638524f5c5eb0446457a4f4c55d03ae436244ac89523a1229619588a4897f047425f410d821a53ba4f3c4850a1527866a484f7151127664ec84ed1b6d27664ec84f109ee334a4ecca5509d2295a134d5430c8d025e04b82692031275e9c58e1a93ab1a748b041f383e60c224e9c505241d27363458bf484931dcc12449c1840e16824dfc6c1059a20fa37dc03d0746501c04e45a18df61b3439b876b0b411966309820b10324a1c2d0c6590b41057602f805d02b926ce9e38db0935b085410c861727bd26a633c82d1059e3a9487749a7822e046c56b49a38afa1a4c32e499b8d3e156c31985fc931b1784343935c864b4a34436807f277651e4192417d82ee05f40e1852a812f025c13490bb04e6433a4c0c39124611c36386811d022e29da4bdc45909aa0f344b6d53d09f525761ac85f8816b1f2c38d83cd016a01da4adc3350682323a39ec0f50e792556029804f034d194637c86510b3d0c8e3038e7b0645200e19588029297081c2f793ec928f17bc67c452788d6149a48fc207123e0b624a2c6c11b150e5e1cb84449283081c163935c9277183c692492d8c2e0aec32349219ace1a2434389a71ac226a4490930d1abd2486344952f0c1e358a48fc8d50b45246e30b8646923314ec57349178052005c092490f8236045c5814903812a11a472749018dba0dea471d0d72122053c7d948d99ae2236482681551e7923660a981511e41)) (q (ReplayFast.packedGroup 6 0x30cca98820b0fba1a242f092eb1872044c60d86dd1ca116a603288e916c22da45a187dd0d1247bc2bf82c70aae2124373849516c50f3e59a8ba9143a082c9e342a18b522b8415c86830d860f0c664887f079e0a8243fc6830d860f0c43f84f1191a2dac9b9878b0f2e2a9c61e487f80ca2c845b042a18d860f0c16d8e8905420194a808ce68b532b8415c86830d860f0c66483cf0b522f645e884f11d4916a666482b90d061b0c1e186a110fe17e42ae85a890ff0d5c2d4c5a909ca21fc5d0897690ff1f741e48da88b533a2415085a919cd0a86032887f00ca0a845b54ea580ca54045ec4e8980ca30f41508c3292df155c4b74e7d8732044ca0d4a1d97b228748f78bd098eb31d42fe4bbb893e37a45dd8db29cd714e46634e67958614e461a4e5b987a323419a8bd8803b468481e91af2356436c00e919892e3434485f823f1e790c2e1a9830b12e128f62ae85f8834f28f40d34e558a8e37a426684d30946128451e8e549ca3156c7284cf799ee296c2788ce09cb313c46624cdf99e229642788cde9347268c962876b07323abc9d64e559d4e0ef2729cba927062d0a728c547284a225a727c20b16d538ce0eb89689c2b04749c242bf857e3852710c617240e24b270ac88912d251ea6dfcaed09d22b926dac1d7019936a62a2831e9b471a245fa4d9d8bca4d1a007c00f1cb536460078e3299b7003c7444c75801e393a0f6c00f03d917fe00785fe95bf003c56f4c5d801e385260bc00f18b91196007846493d3003c4f44269801e09a24d4c00f1351240e00789029797003c77645cf801e173a546c00f1ca5265e0078bca92eb003c6d44973801e4c3221ec00f087925c60078e2092d7003c94c4969801e43624b2c00f2219249600794ae9233003c6d14915801e513a488c00f1d49242e0078eb68877003c21d48fd801e3942473c00f1ca922f60078e589147003c63a4897801e36721e4c00f079121ae007886a9113003c92b40cd801e0332243c00f090d00b6007802c9103003c8f548778c2e306a383d1db0fd90c7e007949685730ae429e82b9063e1c1c34c8a8d0cfe1b0c2ab85f91d7a216c0e08177094e36d242dc5571b6652842974707863e0ae400786990aae22b46d145a9a8e22d8218fccc3001e0c7c15c8557115a14f42d4848b0906410c3368db325f614aa1a5d04b280202b218fc31f0dee1c1c1a5881b8c1e33321a5c31f185e0b1c032834b15c11c1e67b8ce1103636fa37bc53b15c10c7e61782b90d86155c4568ebd19921c1c1e187dd16f21bdc6678cc5199a332c34485e1063d1f7600786a11b451c1e00788ad0aae197c6d146f78dee019442d93651902333412891e717991bde0328b6b16ce4dec59a4599822e46022cbc251064516565da852e8b271a2424782cd0b2e16542c985990ded165e344848f1b221a9c42587ef137e165c92645a98aae142c2bc4565840e15f425ac2c5271e4bc2215d43f14590f3e3098b5c86e714dc48c431f858e38fc25a92c08573331c6178cc319923334307853700ca1be492c92048257472c8df851921f1031e6e3852a817b13a4674406b99b651f467b406984162ba2033c5570bf9019636086bd1875016e0db819103b1007e1b88706803b136c60b401b8fba051a007c01d003e02f4034806700ca0dcc187800f112e50aca4088810036016c26c90b91e6e090c866405b817a007c1b9830f001e50aca40888100b6007403480651f1a442c121916480370074035806900ca441c7c3824322bd003e02d80bd003e0dcc187925d0d36003c0638910801f007c02d80bd24ba19b400d800f1dea3f62063c05b003a01a4032801b001e12ac095831f01f5016e1b9805b017a007c187806900ce006c00785090a0a22244b494df121604ac08d81391e2d007600e800f003e084c10c94ab018e016c15c806900ca399c2a1905510ee0f3c4b988a30a120c7c0a643cf803e031c2a182b9003a003c10c82131cce21dc82a83cf00d601a42158509214641ec2dd90aa8857016c4b243738856007c28283728857007c35b805b132e22221e7c0bd003e139433f82b90036003c00e805b04260864063832b1cce150c09283cf085622221e7c01f295602f4272927d20e23ca4275891486e7483c00f436d89e239f218fc0bd00ce01941bc88d8824f19243298e6a81930b1c4c6401f803e25d4064805b003e02f415c812712d647bc4259287124a150c9d194bf040e239c4b882178656286a093d1d709ee016c05e896b210e212c3f783cf03aa22f2064c01f2855031e007801d1e0a084a00fc0bd090a24b4242800f003a0dcc36d85a90aca007c7788213017a0324034806528aa5104387866b1ae60db42fc401f80360dcc24285430b5215942a2853d018e065c007801f003a085c00d81270192514c035806710ee23f4822905f20c2414c18f906686e7121405e82b900d601a4032801f001e00741098ef11d961c3c21483731c0254b2782c0bd06560ae4007801d181642d2781c4f726b13bf608b92c09df741b478f823520b13bde2a194849da7046482340ab878602aa4cbd1d700b625ac035806700ca006c007812b11b2046c2b68ed292233ca44cb8911017a01a4033801b001e04e486590711deb07540924ef180ca01ac24284291d96007c0078e032a59376629f8dd89ddf434c8444ee79e6e08cc79a40bd803a) (q (ReplayFast.packedGroup 6 0x26ca254ce6d18fa256c6d890871345006e4f08929090a277c2e484490d4a0c6c31686a313d21b4436b853d0cfa006ca5383068037006c08580bf0952005c1c592e093d3001c4f0862f1252121444b89df08921a9418d862d0c361a8c4f48307243e4f7403c842893d30ccc24289e90af1277e4f0862d0d4a0c6c4ef82d1294e4f7418149df8d4a0c6c4f0862f0c5a186c3518007060a0c2471781c513be051c014810b140e174c29e8e0a940f0ccc00382e3112e27a627291f30e27268c2f7871293c324a49b58617090a19149688e8b1ace26824dfca8914fa118c50349b38d12268e2f78d6c933713c427c8c328b17158c06681d302f90ef62a186770b16206c1de8e128baf17642eb846d283909661498259052d1f4e2f985ef0fa5251e2f9894692df4d4c037495b96f2256a2b8c6db0ae218fa4adc6a5109648f47f086fc928b4f8461649298bde17cc664481baa4a1332401cb790df90b8e075848b05c6544a400c1ed09a11f8627c8ce88ddf4b8c985853b15b62b6437789f28f5f27843bfc4e909e229f23b7c53b2885040e2428d8d020604c2389ca951aae1c4c592475d8c5e0f642ec446188c22602243c4871b510db61b681028e6313c437747158a96486a37bc99b112d1bbe247811b0d12421c42587ef0976166c97546e99d7211c486e465d892a14e455f45938a7a33e40be454f89e213a453a44998cee175a231c53b25990f5629d85371631040e29e86c50d06140c6f486e90202285c0814373a746387c24c436d8a060db41d590f086db140c34186c5093e0db4167812312490db634186c5093e0b3ca8f83b307563524016400f8242003a192c6bb0d7a361a173c35101990b5e247811d05ae12e2166ce6b15c1093637b8cc283c30b14a0641b3999e02f61268463017a1bbc34881b303c20b3427282e7085637a43c593f685cf337c1a083250a963312166ca1d145d0936231869115d2369c56141e19b62212c424807f03c20b341a094fb0856059c1268372859b30dc16688031ca50b3673393a51875078656189f50e2a2b920d9c6910dde118c0d983d50fa6330c0f0928729b9078642585ef277106ce34886ef017a118c32e875d1b62212c03f95230f5e059c0b082cd10921e5c345834105ce087c70e91f308ba39c40d985490ede078429e852f0a5a145c246866d0cee26fc2ed857d0afe33ea0f0c68b00ca0db466a8945276e164c30781e10a9e1cc43bf476fa50e537466b475d88c602f437786910cba36c4425928729ba30c232ecdb110962ba4561834123e6186ca6a8ae300ca2a8c37b93b6817b118c05e8691179a00d415c8c2f19021dbc6f1865d06e502f63ae80bd006a0ae43e9876f19411f4e3e98cd68edf17bc3b740bd8eba00d405e8cdc8ebb2f3401a868b05721d746d888490f2e1f8416682e9265252723f0d32918391d7695e8c8e849b0d046d8884b00fe26cc9c1885f03fa09345b1446383aa118a126c24d02fd1bbe01a8bdb17aa369c5d44463979a118c01a82b90dde20041ad875d147e1c54642475d903627c418a8e9f18461d745048a5704161f8426b946a8ebb0b3438a8b6104161d7240dca5b0e2a3382231cbcd100230745178a1d145e47b44248797186604e42314801806a323c61f8a5f265613c467446ef985e1a44640858d13e11a4601a8cd088570d048f893650dde152421594fa8cbb07d493a8de2885705847924373a65a33aa1b6c37306da2b8a1eacdbf15c50db629d853919a90ae615c8bbd0572256c60e42b99bb60cd43488bda806b0ae401a83298d32458201ac035199d01a630b89ec806b200440d8801006a1974494806906523ae44b789a286530ae41b683d5059a082c169898d0f164d94194869f0c5a19840338333198233ba194ccfb19da0ca424f8ec087ab53fc5e9820b0aae2eec75e84e517ae1784718436da9fe1a0c2a1923715462d8c2ab8bbb1d7a13945b38a090bc20a8608b8dde80d300d40348967134501a6400865d12520ae434180350a8648dca7f836d13d201a40b382a1092a339410593448543059c166806508560a8470b8cfa80d30194572806915d612541ea49e9a9fe01945588bd1058e082c24a842b17ae15f4a3a436da9fe01945518b61166a12542158b670afa17841b6938f09ca27a2150c57f04a20a824f4c8490d4d24a615c8683006a150c91b88011686082c4948c350aae3af475c8c3917520b144c6492985721a0c01a8543100214344949237134601946198b43186a30ec5d4849504160f524d1ceb913d24372474c68324a5200661b865d15d2338434482c714b633dc743465d83aa00d22d4c81b19910db634482c70afa17844d1403594a6333c01a8c2f198a045c1b643cf90021482150d28f0cb900d6150803515da552c5744035879e0b6c66482b90d061b0c1e185a916d6396c6739373058a00d22d4c3cf19920ae434186c3078614d403285a909e22d84672887f8afe2dfa2d4c3cf05b6332415c86830d860f0c8f68e531096212403f87970b524e0c5a945a9954e479c5b0825119c90f3e66482b90d061b0c1e18967079e1f742ab85a916d6393c61e8d0119e24e8c12887911b1e1d1c2898cbe8b530ae434186c3078616a4474887f143b13c4619487f90fe23a6666825111d2212c8f78cc491d301fc41692f3068b186c1a2833310bd21fe15c86cb1252) (ReplayFast.packedGroup 6 0x75414a82710d0216cc2d683990ce2219c2728aad0a6a26ba120c615052a121400983b528be2442086cb7d0c2a4dac14a800713521a0475486a3288222541cb83ad06a2203c3e88ee92a6e0c1408689ca82fb006c30a86a5000e06540be854319c61cc448a872b041e2204177892d0c8e0af403e831b1bd601bc4f68e2904560902177c01b02fa1cac30a85430e621a940ca848b25de236434084831082083c115807d063601bc4f682ef0483185400388bd050a09042d648d9890618542a18731000e083c4408ce3122a38a4972863b24623d02420c2bb25ca48d2400c6151ae51cc600983b710021cc2395c01b02fa1cac503480199c61a0400385ab0cee19c433588008e57185467186a3254a51042c294f4868f0fe41f88f2a85fb23a425b417d80362824352819502fa281a177c6350c8109063af81c5061105f600d86151b8e083c34086a5000e1a8c95294410b0a492ca0f8057108237dc1c38ee904ca0d1c17e8e0301c654a414b817d0da6090471482ef0b1a142c46c8fb5233a0fe439542fd80364a941c38f410c5e51043518ee9068e001c31d828511ce1a8c774800b1c52286c17782fd0ae6043c46c872a9413006c94f8a078be627d62f48cca8207040c00549e98242547a433c86729352786237949a9223185400385b309ce24424efc589137f08ac3af49afa7ea1aac42587ef18fa362ca1a84bf0bd22be24adc5e91a8523a632d8491091e39dc58648a5a576380a433c7df0c7d210630a90ef10ce16b2184c67906111cc600385b30b5a0edc4ba472b93ea295c2318a54861319ac184470b800e1bbea6a892d08ca2292184cc1506110d5e35083571479175663084f11471153e2a795411a81162e2c58d4309e229da2c5c4f709d22a0a2acc6bd276114c629e86e088e71a142f785e919724ffc637438d8bd232e20fdc5ef03f5006e00d80798bde01e2183c5e91521096e792846904b107ee2f48d8280f317a4695401b83f6006c03c81d5025107ee00d825b0036073c00d838d077a0c1c0ea81fa860f001c1838ec8877b001c1838d8c871b006c0ea86a3003601e458a838d03f63b241de838b026218bc23685d483f7006c58a89470d0a24b45bc8c7d00f2139429886ef0aaa07ea1c6c9170a861a0c00385031b1a11cc0eb923f2892049448a949b2a6e002c251838c8a632de448b86ef0882096624f853f02fa040429841fb8d46001c24f853f2a421bc479281472672383c60b8ad70baa1c2c31c825903f50e5e00380cc80f301e400d825b8916120c0038099839e033203cc6a50132096c00d81d511d224b45bc8b1500f2251c3e98f4680f3096c00d8b15072e156403c872b0849156600389ef05c6073c31780cc872f1a9404c801b162a139412d892d16f221021a7c0070c8a0be60e7888884b7006c1c5892d042a026435280070a16096c99c841b07b20be42ac88890c8a112407d42f98a7a075417c425b80360e2c35280990a16139403c8b15000e10a412d85490ab2155444486450c363c0415ac58b13460ad43988d3084b70d3c0eb89ae80f3006c04c8b150d460ee403c838b072e096c4a2d49b0e570f64098439787160e5c395438b800e14f42bc8e570aaa36d203cc01b162a02641dc8079125a2de435284e508260e2c420c1d5108223a67f0923c908317bc4498f470b1635e45858c728e57073c0038db4871715b41a7c53d0d460754a77852d142e26cc1c542f9871614aa12cc2f9069d07ee41d94d106f60bbc1a740998132376400d8b1503f6251c34286bb0d061a8c39584830a86134426986730cee19ec25084e5130250442ea82270c6e09644748b790ddd1cae04c8dd903f6150c395856d09a51cae00d892d16f22c544a386850d7607544a28ec886db0cac57340998132006c0fd8b15128e1aec35188410e5615242b582591bd20ef420885d503aa2de430d923310da0db437e472b83f6210404c801b162a251c34286bb0d46001c20894fd0de209645bc81d50dde13941de81cf12d6175212cc2bb0656185c132825881331cac04c801b03f62c54351854303aa256c72b83bd0ac64a5c4d9c62f0ba9256e00d892d16f22c544a386850d76251627286ee8e573b2404c81fb09ca006c4968b15128e1a1435d8b7903aa1bbe6c5836d8be60b3204cc01b03f62c544a386850d4637a42728db1109247c41b68549233e49e478083330c36191404c94f727ca32ba1b6c01b1e4a0754a7b94ee83f739a4242800729e6006c49682150a0607ec183c1d706e221ac32241fb9bd2542400581fb0cee05020a1c6a3060e050c10e41fb800e0eac1d989150b92089c96181fa856b17bc54a4103a5760ad200dc01b13c218b44948103000e18bc0de86a306da158a081c0070d4624a400d89e10c5e040a36bc007117a246a2e4c6831102265a239c3b3085e011c26941039d7a225c081434f869e19121cbc62f07b211cc1cb85d488e718bc1ec84728b1717bc6ab434fa8720d3c1ebc6d50c8d0e2e25284a7088253bc297410d8da20f5c2e3810b1d09006e49489e10c5a18bc4ef8449003615b42428007085a109499a8e2700f20e2490b838b017e096c29e858a803724a44f089df089218bc316801b021a15cc254c48505c6526a086c67b000e121444b85c90af20434272852d09520ac49658ba50dae1cac4df46d79e8e1bbc4a245c98d0a)))) (q (q (ReplayFast.packedGroup 6 0x216493b877f18c90be617c92eb25da1c2a17cd1f325d60c741f1916f0ce90b3603c8617017a006c35282cd0e2639b49b582b10c360be4527904914410be68f98d7d067a0be2166c01b059a01e21a7c0bd00f2185c0f94325800e2b7c009820f0c2e0cac15d92ef04ca0a5a17cc72b11d6219a120c617000e22f44b4864083e712146b941c98bc22a0203cc1f300f2072405e8007090a363428182f9106a157407280cc83e702f40f98615052a497c05e807903e61854a22824082eb129c2b081750a6507ce0e481f303aa0c9219cd3b31a150c9600d83250a9e311c2838be3192e0ce46964325803617842c585b2860f117468541f396f207240f981f58bde153a0f9c1f503e5090600d86a5062e090217cc4850ab618c4488860284831214003824118ba18e41a74241890a001c17c864683a71a1c2f94079839202f40e980790c2a090215ac615000e151ca6b83b10e6219dc4f4897484834dac14a81d5298d01e60e4807883a702f40e4848503a618549b58d7308de09042428e030c2a4dac6b9846f08d611c49f58681298e12a490b88a50ae62ab20e9c1c903a607ea0fac6a511d1074e18381c9017a12140e98d8d0a9207bc0fa880083a70c1c0e486bb03de200419e83670f6e1ee43da88030f0e47c425881d305690c1e05e81c916f21aec00d86a5042a0c9418b85ef1002236418388070d9a36b43b588c8864b12146c6800704d21b740eb85430a06395c1de801b0d4a526c18b846d11120dea15ac455160d07be2f7838c83a70cf498e85b9285d072605e800703de07242a381d3090a140c18f41d3817a07bc0e48547090a363428188411cae074c0c8850329364f241ec9339085e158c26182568393006c15a86611d7a07241cb8358856b07bc05e80070fa20c9429a81ef017a0ad427284850af207542a4801b0d4a288452781f512e50ad615a81ef03aa220424c47d3a8162d5a24ccdb110aa1ddc42491f10d0a02f424283250a6a07bc00386ed1c8a186c2a48645056250b496881d306ca511c5d285d926721262192c0bd090a0c9431689110cc10c960f780bd000e0c943e8c895112d0c960f787d303aa2de400d86a5064a288452787d112e71dfc4d147d3864a2de43e949478f42176224cc52b0cda12624a2caff0a76344a494cc910a762b52488ca790c8923a62f788d9a47a117629d8af6836b11740da4881803617bc3314877a7de2aaa433c01b0bde2ae2420cde9090a36342a18e57028204c494b866d0cee26ca258c68b0a76141c57b84b115f50e2e5c28b830c22354a0f7c0bd000e07bc3408615299e25cc9529441073207f41c5801b0b924dac30d829510822bc429a85391a12344c36292770dc20ddc64848418a7647d457945c997ba14ec559438b8a0e1724162940b24221dac92c886709d221041c58b1290cf50d4a4786cc908304742748e1b0c22346a2e4c01b15662f7408e82d9267e18445f3438b8d7a184437c41ef83de0e2c2f78b74871714d405e85ef10821724a0584850af24a1c3db8779192e0e2c1cb81d71289172627285c89083006c5f141ef96f207bc28347d39b161a2c3e94807912604a482d41ef900217bc0f786c10d7a31c2400c01b0bde2f8a3e9c01b2a1e364a192c5ef06491cae00d85ef17e117ce344868b17fd16ce69985b317c902f62f980bd13e916ce5bb8c99067231221a8c53d06a1164e29d811d1d190d463358350842752940ca40bd842624a42c2913b017a186410794cb0d4a006c2c9831300de27b411482850e09164e3958212859b1a942d942138d4a001c4948973032a17cc05e8801288207f4952861500362ee43178435179a084c27287d3059a0ede12c8de88427006c2f98929000e25cc05e92a5288207f430a86a5032a2ee4317843510020edc1098c6d03d2164c1668f47187e2bbc5b68d0319e609440b38d8e90032d743088ccc8fa701946f647d1867a201a3d6c62f0c8907962ab81e50bf1006600c87ad1f8e0ff47ea46658a7234821cbc007049b1a7c849862d0cc23af41aa88890792191205ec0bd0036001c4b9944103fa0e5c12685f3190633745e78665058a4f5c11d878b0f2e493a126c0bd254a0e64352800712e606542f9824d198a534c668470ba4222fe2329c653096d0e5e39583968ccb4dc45e745b3862e1c2a1cbd29f017b02f42f98034817b1f4c4a38665017a1f442d983968fa324b4a6a8007039e25aa395c70b003637c2332c01b017a17cc5ea8b650b93080c90845b3a652322219cc251067102f600d86a50bda02f22acc00710ed0e5e00d85f317a90d4633b85570cca019a182c32f143504361958e20803704341ab80070d42424c066848b00361854075864683e74ac43868559140505f61d7817c838b19ac33c86710cee1a040f980ff028e07144ef42ef8d0e2e7a0bec585076e1722086c01b0c2a05f417784851ae6006c30a817d021a1a040038adf00260a5415e92170d4a1214496831b00de0f0c6fe42ef803618540be8295021a0af4242892d000e2b7c4d486a5112a0c6c5468142821b006c30a817d052a497c00d861502fa12149b58b7d021a20042378241242e0c1421483ad05dd0c1600d861502fa4dac2428b7d021a2004238846f09521a0414a846b0482485c4528aad0a6a13940ea800704e231b44ba90ef073226ba177c01b02fa18542428b7d021a) (ReplayFast.packedGroup 6 0x22fc0a882eb04660da2166d3f704a906ce352800f0366293c35283150d0611741e1835b07c63a7a0d9c00f0d4a293c35281b30a8e0cbc174821283670b1400784f909e21a2c01d86a5059a06ca174c68308ba0f0ca79835b0d8a4ebc00542cd995a049e354884b0d7a15fc71f883f073212a2007c12717ce049c0078a4d00761a2c35388490f2e212c9438a3b066a12c2007c00f024e111a007c2e9001e00ec34586a710921e5c4259287024e00ec258940b05990ba601d86a5094600ec34586a710964a1c99081270d4a0c6417482891aa5003e01d868b0d4e212c9438127001e502c5ac400f824e258401d868b0d4e212c94386a50ab232ec00793211949156601d868b0d4e212c2a7d2870513081c9b841278512049c50f449986d20ad608b855905b1049e15a82890932049a283d4b70d59049e2a7803b0a0e1ab442a87770ef22ce40938b308a0f00ec283854f0d5a21543bb884b250e15849d18779166115863568849109607f4101806128822d045988b350d0e160c03a905116760e641e387548a9f2ccc01d86ad10964a1ca5f8ba68a0f141c356884b10aa20643bb950f25221de459f45078a0e2f1215ac2890a9e00ec55982b523fa2eaa2acc23f02bd153e2a7803b0d4a128e18c84a28a9f0a2401d850717c50ba630b832f05d1141e2bf860f040e474a258c68b26e21c44119942e895312344894481a5c6269c52142898d1600ec353884b250e3754352828900760c64a20822f0901128e3408eb50785003e19785470426018456f83b1041e08440074481a35a50dc891914b0a2a1df2174c54313da12a42518eac85131204258803b0d161a9c16288490f2e0a241748335188d128e28a806e890300ec34586a710964a1c24084b109462922258c03b0d16141a240c03b0d161a9c4258819250e120425887d2890300ec34586a710921e5c2a78cad1492120409c82c508ba198c174454f8076141e353884b103212c61039290895327b4339806f09a2244c9a94481890232b2093c11b23f9046608c853b024e473a251c8c915b5126e1cf84ba8933184459b44898a7627da240c80d194511ce58788c915010f2e2c1861f0796170222ec6c3184511561e39174888f29ac18e8afa8137034404d41e58cde0792222c0291a910ef61de9336886f1b4c367849a877b004c22386d30da21b140228047034d04d602f813487371b0451643978d761e521c6c5ef12810dee0258436869f06bc405432590ee1da218ec68b10ad0c4e0aa873c800b06bc00242fd873616042cf42cd866a2d3215ac117143d0aa615484e909ee28d2154ca3309e2314212dc03b123a049ca18425984b211040658e0f04b5079633d81e51b650a961cf8a6085132f8c68b813914cd0a1e0a790e084f325742fc424195f614e469241fb94c213c468341f582924ef42518fd883e700a422041f18cca2bda05ecfe1017a14e468441d388aa2be20bacafb0a76343a05ec6c91b2d01e61628592807705d403c8617007602f43618392817b02f40ba803b056a1a0c03c801b0d4a07d4496831306b6220474f83c2807702f40ba81f500f2185c01d94450dae15746c6403b80f207d4496803b0c2e02f473682bd1bd607ca030c3b1286d00ee03c81f5125a05d430b80bd29821564341801b0d4a0c4c01d832f0a8e0a1c440835b1d3e2d440f8403b80f207d449686a500360c4c0ba8617017a53042ac83e5000e22041ad918f0076074c31781f1050a4f3413c87a1117a49ac81d9171227a06a49af808701aa0184152943b231907c630b883b22f207c411d913c83a7463c49683e5000e19144a39193057a4f3413c87a107b21144066903b22e244f40d4808701aa0aa4030939a8077006c03c81f5125a15641ad81750c2e02f4a6088810d4a0c4c88f81fb003601e40fa892d0ab20d6c0ba8617017a530444086a50626447c120883b051240ec01d918f01aa074c317826707ca08a401584411cea4632120c01b00f207d4496855906b605d430b80bd2982220435283131d3e27b20e9c01b00f207d4496855906b605d430b80bd298222043528313223e006c03c81f5125a15641ad86a5062605d430b80bd2982220432282bd03a609040fdc237227905d60ba80790c2e02f400d800703ea24b40fd868115be00a46a4844505fa032ca22835f00160f0a0fdc2cd00f207d44968617017a0bf4a2281fb26d6186c23942fd80f207d417e80ef02ea0c7436183c2863b0b341a742fd923601e2166c175000e0a1c14cc62f112d07c60f8822903d20a4a143c1f5276a01e2120c0790ab216d44968267003607c4114802b03b61104440835b231e46348c9917108a21f320fac485017907be3458687181905d603c80bd02ea02fc06084890dad05d605e807902ea032c240892d03b1074e24086170c5e1d745a38229050e0a620bac0790c2e02f400382cd0d86306c12081ef0d022b7c107801300524bbc0a2844102ea07d42428e6d0aba485c254842909ca0e6418e86e10a6a01e46b281fd0036074c355884b10921fbc3cb82fd14c2256c2f48d7d18ae2a9c5f9431d800e0a14a2a81bb0cd617fa0fac6810d8604320f7c079059a02f417c81f500f2185c0038c1b03de02f473682b10036074c96542f9857639b2166c079059a006c35280bd064a301430b834f288207f4736936b0562186c17c8a4f1442)) (q (ReplayFast.packedGroup 6 0x508c15f803b0d4a3a6442083530d42019c0e082630a160002420ce99283e1854a1187170106098c352850b204617448448f2d047e4192174c2e909f2396233ac1fb0cea13a4531483b822e29ba416c32b196e0a6a109c32d042513ce629811b146d0afe15f84bf065a003218bc3172245084e2a38061042512fe30a8681194e19c4a2a42bf905a12fc5ee883b09e6139415f800c907713cc41689d889e7139c00684f3170e0374a20800d057608b4352883a89e700ec41684bf106a2dba25fc4bf09d213cc2728843001a0afc5e844bfa882139c116800d0d4a12fc15d8b8701ba20ea2e4c11d108112fe41688430b92510401d943d097d210674793090d4d12fe25f884b0d4e193c3438593157512fe94387ef097e12dca0b8a9e857f510430a8485052a51545be863f125a19ac420863506163a4c15f4843a882139c116800d00761a2c354884b250e0b14960811d28162a9415d8b8701ba03ea420c48513c10afe51e82be907f047495740e781ce0a6a41dc317184120d63459289281520b6030882d09c220b400686150d02150c352831700de2ab2416c03b0d4a0c5c771880a9027073c719480d8ab636d2405d12322fa08fc7dc4807922e0962401cc41249a310a400c6491305194e32986fc869702b49f5834a824f049c50a440f9932324c6408a41078e103a3e9c613166d1f468888b448f9b14f429647b58d4238b499d458f804600942c747a18c2a0a522a9c55300691e5613680fd052d007647d801c8eff2554409477da69634e20fbc6c303ed1dce57e85391a4d1da63b48b01092a2c0a3b4c491091e2c323aeca1309e22e2a1aac35502ed1cf611181391da51b5e0ec80eb196e0a42035c6d700d5160623585fc83e70f1c2c041c383e653ba0e0d2d30382070c2fc449d8d4a127467b47318d121a1c6b4472b805e05c238bd3eb26310d868538f30812f025c0a783608e27391ca8b863e8e23374c1f0470b98ee31fa372c6c51dfd147628e93fd0dca47141f791ba8a3b39ec28e91c107e246da372c3fb07d2475236bc6d70dca3552315c62b17820cec19e8bac8ddf21ec47746e5873e34ba36bc39f1a211b264828251129d14c636285308ceb13dc0fd466f83ee0a42332c6c50f11180650f822314d1167e300859e850f42ac1438fee8cc714647f24651821e210c2f9c6510be6103420084071f95162e67f8ed92572162a000d18921fe45dc8d990ab00024102119cf1904663c6a328c5f30ca2100c1fd8fea8ca33f4420491c48be717cc32883fd07fe3fba328cfe7080a47822ffc5ff1f0118e62a192348c3f451c0a990c08b733e1c1f48f848b6f16dc2dc85bb234516de8a085b7229905be0b78f870b6e3e4a300c6011f16100c8aa460188120fec7c245ffa2820fcc8a245f3a39247042058fcc8bdf17bc84c8f770472446a2f7d1391d56442a2f4c5e904723bba2f4d07b029e432a2f0c8cd0ddd16ce28b92ba82df16e40b7459f9f1a455c1ff916287db3e348ab83ed22b9154e918872c808700cc0188042803300642a9458b9db24b222c0d1dd239a18048ba43db88660df41f383da8ac3327c2b092451f65158e4318e4726f9056e03a815a8ac3437c1f38fac8ab342dc8d444bda34645342dd91b089631dcc12544ad926a13c444344a997422264276888a87070e0c68a44278a86134c24294f3084e395c94b44a39ada13c454a449d89f213b454044739a2e13c45334447954a14e45b94441988a14e456243e38d1224841c1c53915e5019e1ab86a10a7a155c033859508d6110442d802902ed0da67158bcb132d0cd6344939086332f845ee4315a7462ec2175c60f17c50b36354884b109a206432842018cae12f20fac617126102f636580bc83cb1b7c36e929c81ef079433e400f893e2d7a006c00f001a03dc51384f1180103de0068a6b001e13dc278800d0d16139401d86a51a8a07d4354884b250e0c5445f815121b5003607b800d143d03de007800d09e22f7a006c00d001e00ec07b86a5141e079e34586a910964a1ca0541278c22282a006c00d024e1a2c007803b0d52212c94382cd05d10036093800f007600345334127801e079c01d82eb1336003c09384e50762213c70941e7824e003c27c84f100761a2c642825502264aca093c543001e13e427880f70d7a049c5b0887f19c1049e01d800f09e2345c34582c5024d06ce4fc84e913f503de0d9800f0076079c18c868b0d52212c94382c526b622fc0fe800d1126186407b94dd14c103de4fc927f095a4be4500400d8d161aa44259287117e4d6c01f88490f2e0b14819882d0d7a183c2bf8de51c7e080407b91cf139a20fc08a853907061b94006849d0e2e13b41d143198d1600ec354884b1032150c27282c52582044c26983991d76299c12a82e994c613b452942718c1e299a0f3c1b3001e00ec13884f109ee1a2c0f38b0084e3003c27c84f103661a2c272803b0d52212c94382e904e2232457242718c3209c2174c03b0a861a2c354884b250e11cc71f839927ee134a0f3c2c51df906ce01d800f03660ba434586a910aa1ddc4248797109601fc943832f03020b149b888bf206607f407b8a670c324d4451840f7807e1aa4425882d0d7a15fc6f28e3f040220fc07b838303ce20da174c03b001e0ba40d942eb866a5512174c68b0d5221543bb88490f2e212c94382c526e2) (q (ReplayFast.packedGroup 6 0x96e29f8874849b14ec16b4213830237220f7c3ab06f505fea85830c82d74d9c2fe40c98076075406441578afe05fc71f40c982d60324466881329a903260b5824d02ae081c58a83531bce0d5c75c854921ba032432c884b04b6358432782c70d4e0aa410984ad03dd096e12d82c7131a35bc54b8b271af6045c32e425b98c6096c8ad40c9819235841638b4481932d340648b9a849b055c10386a5062d07be40694f282af003c0b5815700ce311c1ab86e91b6a22844dd8dc111a5055e0b58157049a003c0f782bf0542080c2398e3085432aa43ae82a114250afe5a48bb30baa20d20b5c03b02d50976425884902ff0e64828416b83aa05ac0bf82bf04ba2bfc6898d3b023a15fc307894a857f09740078d3084bb07549dc884b250e05ac12e817f0d0a0afc18f84f70236081c975431f9b4e310215fc9f714624c0c530425d82d6003c0bf830711264e9c51c8acd1e0631520bfc32b0c2e0aec0bf8b8713da4ba406e825d0699096e51d84f118c505ae0b5800f04b32de4a97416b801e34c4007816b16ea006c9dc884b250e52fc62341e7822e299a0b5c03b02d5071646a88dc82d71a940b58207062d05ae0b5800f1826079c5cc416b83aa05ac007920d038905ae9dc884b250e003c5ba816b2a5d08d68788426838b4ee4425928717c6299c464939282d70a243e941199126082c2e84061a46215844b340598d021b14486849f21e20b3c0be400fa8820714007854502321b0c18282bf0d42016401d86a5046a0184a2b825902d602f43778bf484b31854242863f0d420d5c11a9093123203342e9831b04b107160078119057e1a9402c825b097e07142a286c3060a532418d831f00464ad41158c20863f1a8415ed093112d096e15f811906ae1a8400780590d021a94849850b057a02eca2a821d04b50af62a2891907920c7a11ac8ad0aae246208cc00f0a8a016401d86a50c2a065425f9455286e1e8424283b1075a0ed4197858907320ac431f8d7308e248a42bc817309ca4fd496586a7057a2e9442581191d62523437e40bd8d121a1c4d8400f857e016405e800f0c2a1a0435283571dee0714198823501261b5a11ac6a121260d5c06688bd02c3122c701400f801e02f403082e8801f003c05e80610c2a016415f803b0d4a05842d881c50ce227b20b0d3f50d4e21443a0884b250e0e6469d8c4f1a3e34dc66893a30b060f1c2e282350ea9003e0b08671017a185402c82bf0d4a003c4f681c5863607120b0c6150b62003e9fa80bd075e0e6401d86a710aa1ddc42487f923e221443a0873900c20164007840f069605841db861d25aa505466343b798921c54691434b869633320b0c3dd1885003e2a186a710a21d0439c800f02c20edc2078ac71886312496a8c2e876f1a9c42a877710a61d4c4259287076e2b1c567849914750ede5268c2922de2b721a5cd331a4a52c468d42bd96b62d5212dc31b0695049e09384f109da297a093c7e11511046608c884b0d4e192432641198fde194a05ec2bf0d4a049c05e8119057e049c15e803b04b60eda15ec6c10d7a316212dcc411a0e096c24a80671a11096e68386890d52212c3638e9a8233049c15f86a5023202f603380bc823300ec08c84e91886096c3b588550d521a1c68c425ba6062bca08cc1190c3200ec6d586ad109621243f7825b0d12123c92683990b6215ec992425b8b922bca093d3f500b200ec09386a910aa1ddc3d78a4507ba0aa2093c11927ea186402c8127057a342412d8c4102ce2bc215ec03b0d4a02f4353884b0fde111c6d583990b6215ec35388490b921da49924127824e50da12dcd7d18822b1c6894127857a1b7c01d8059024e096c494894513e2310212dc39927ea00ec353884b0fde01646be880313e2344a093d3f5024e24a40ba81d3128a14ec30e87a91589049e1cc86a710961fbc03f84b7249a35f4246865b04b612a4093816129990af615e9436895323ac58b42bd8232186427384a9057a31a46b244a985361c5c6344447899249342e48b0c84b7172456441198cea185402c86810d4a046405e83310a61046601d8447057e4a9c48e825b0d5a1af4033884b165a356c08c8a9a888f1b2ca1a93a10b9227da1dbcbf50d121a1c588883f1a85096e12d891d0d7e1af458e9430869719dc3388db684b3515427389be80b301641b88059057e5104a2a84e70cf219ac1158a8480b31e8402c42138952204a0f2c3b71bd243c41c4825880b30ba402c41a78a8e004c09181a680b351040f2805906ee0dc41a541e5a86e0164075837906ee508c34086150a62020c1159409257638042b99120824f095c8fb852c80b35104352805904260164093861906560a6c34086390ce232dc41c4127857e049c75c81bd0dd2075c2b68ee31d8617ba093c05925ae111c9fa803b0d4e049c42592870b0d07162d781c503c9111e1db856d0de10bbe3408df90b59049e093868505dd049e63e844717ea2a943e8916f024d161e2c393f518fa2fd4a5f84408b0f52fc3e8434b8c2a27b493582a79b9a002a0e0d4a927ca0c0a02cc82d0c2a07042d8858900b20cac132829280b3070435285b10b120164009922f0a1608ac2f7405983820afc2d886790b1201641a9822b0f69016609485b10b0e162401d834b0e2e020402c802d054e1bbc758899483830704416c32d097d070630a882d283e) (ReplayFast.packedGroup 6 0x25f484b823720dd090e2bc8111043a1b6c14a842f01d60b040e7837b242d087623784248223044406089e0822315e436d82950af214f42938545196e3b2409480fd01ee1b4474080eb29360e1c20a87bd140a04441fa80cd0876413c17c8007190e2412088c1cf0636416c84b82431e4103f62bc853d0a8a3b24740834d01d60f6c02b8527025203f4216846f070e220c3de846f19b603f400f84170186073c0dc92d108922b7c18d83030222087400685f904dd105e1fa80cd05f23a0a1edc34d01fa10ba1a6c5790db60a521a1c4ef25010c8620b816c85ff185c76f42b9802a2772155c08b12a108ee3d889c2843f081c1018b96804b005c01286c309ee087c11d800b255a4d8c546423b8d8a005c014802b24824d2438483da843f005c27b806f0a7e005c27b802b04520bfc11d821f0a5908ee00b84f7005614fc11482ff0d8a19c433486c304764f0413292bb0aa20aac1a192410a9a0ae419085db0b760aec3cf825116cd08ee29f801709ee08ec1a6421f8ce219a410f823b0bb616cc1a6453f802e13dc130452d9752088c61c44f78d8601f406092ab0cc913466ca818c89871b348f48bf4898326e466244b793721e1c3dc836689434a1c3f782d50cb647e21b4c61104a23b149d64133856604ca1aec84b03fa22da173c03b247504ce10181328533004473f4259aa1210fc2bc422786221a7418d4043808601da0bfc66b0cf205fc63d421d9f5644f411e919083df1854a02863f1d8e11aca1090ee83db07b40f78fdb04763e1a0f7c2451e2107b68c38fa5047a44da0f3ccfd1a0a18746804123818203a4090d25d0d3252e2052c2031705028e01d802d89da1a8c2c88061065e028c01680c90576015c4d68c2304da0982016c061005a1a9418d832f0c2e1a0c1e185310ce601bc0528141245d028e030832f0c2e00b42a386830f821342030c59104b100b60cf8121024613b434185910d4a00b426180610636028c0f682cf04324d242da912304ca46c48d2845722e63fb40ef953b0c4d028e352859109da00b4261806106361a0c09185471d6a0b3c5a882191016048c90b922f017607ba030c12102461a0c0f3862f014500b627685470b221a9401684cb0ce601840648c23042901862a384cb094219cc09081230d060c6c1e582270432249491480bb018612dc90b821d194e0d7467a862d0ade4e5c2a9402d89da1644352806103ce0c6c14c8025018a00b42b68ebc8533048c27680610d4a164426081e7063607b4090868306d20b0c272811325161ab20f6cd6712dd079e0f380c880c31a0c2768123024213042c886a50c5e028c18d862d0c5e00b40128298805b1304091802d0176485c281857700c100b609081230d06305c48a802d132e089c4078bc92711028e0648e73042a07b418e836d101e028c17344ed859a0032273c4e7290638f2273c44b0f8d133e3a187c909b611643c180da899b0a343bf44c982aa42140a99046897f15b4a7787cc896f086c95a443d8c7610f2256cdfd07c1039e30b80e68953053414384a902a2055479d823b1e6d12a62f48f8d04763e9a143c28702a205547a54499a1ea133a073c26d01ce0202244cbcd15c2330c665873d1989118e1118139208d11561f083df01825442223c69d0b7911062ac8fb683831a841a981c11d710f2e33683ca884f450422c9148881f424484683e7211d0f8e0628025028a001c04989db136a25dc1ee845483e703140128145000e025404989e513b626d40f9897687bb1b244f242538022008c466825286470b1c19143cf8bca2ca21a2d36506890f2e33b867b29790a5e1dc8018834f228c14b40a5814a069a1e4c0cb0c690d761ae88c2876f240c2c043518abe18cc70341ed83da0c7601592dc859b07540ab4235842a03220f8c5030469079ea6a821483c31a2c0f080f682af00ec07b81fd16e2183c9ad8be681ef055c00781e7060e07c436283c9059a03da0f3c00f02ae2bdc18e801b06a2079c1d54351801e055c1668d310d420d5c57b89850c1a2de484980cd117a122c321862d14ce11cc39883b6863b003c0ab8af717c6345c18e8a66859b03240078157192e2bdc1668be300364ee46158c46859b4bfc53340f79a621a8407b425b8eee0f72120c7b70f72200437e415784b60f2c2a183c90036103c1e786c30d4203dca2b82cd06a20f8c12086a90a72212c0ab8848879f006c57f8c4f058e528c1e7440f8c1e2bec69d8c4b0d861a8407b8a6b1b8224ea166c91d059a39f41d543cf90764b0212dc3cb0792006c06493b910aa1ddc20792a7277221543bb884b10921a140ab8539079e0f74625825b1889055e57d81571589103e3078c9b07ba312a1e7cc1f274e045c52043cb87960f2435283cf15fe2bec03386bd0c1e365a1e7d52f0c1e343c2318d1a87970f2400d954b2772212c3f79287254e183c6878afb023a0b642ce8dc284bb248471f42418036019c49082410d5238fc2bf825c84b7201c12d40f78d0603da1a8c683088203de24f835101ed0f26064800c859b0b3432586491cf10ede8b78c46876b122453043ad854a294a18ec4f106390eae95786490caa4b021bdc01101990d2e301890126210c7e266881b2a0e132a18bc11b0e0d0c262f28a2a85a31a4c1e5401fa5b2007a0a1c2d102850b5e2c28308857f0cbc72a42a18a720f3a0dac2af0369))))) (q (q (q (ReplayFast.packedGroup 6 0x451c07c842301664e1c8a2914107ca113405f40f9830200147c089c700bd00f621781bf09b2135c8a091490322439c07c81ab08da075401e8545030200147308e63013a1c9c3919315005e1acc0b68e350a1a4904098819f2286521452085130c1a36f20e4c4850a2d06fe01e8181037e1ca404e41bf800a48ac09e819121cd06d62b791488363366c06889c483473e040028d9b0e0a1c3c9e190288343250c814419da70e3e020c2d225030d053e2278826828f135426c914927ce4302097c7d91f0103c628b914281bf02ec3ec40b9a7ca4522057d53d09f9024e3b68d9a80b70724543400580b63e04049800500bf15dc8a2405b800a45145d18005228a00862b79149228e47fc89f825f0832452c8a08d710f961c049e4818520de50cc88240118252049408284ca800b0014008826d1f0100460088021000a02ec2b9914712860be2008c0bb0042004402d81d8802300141368011228206e486081bd2292136c01084751f0217fc30f814f20de04a42818cc480b7008400281cf01ba3e0402d92b7015e41bc009814f028e430202dce651cc202ec0028021039e0374146856705163082010c00500b6068c0d280bb1cc239943708021227e01443f58e2318410086002819321ce0674837805b1f0205548a3856d2292017c010914280bf399400281a51cc2068c370805b1f0203640ce906f0326439c07a8181002245042268063115e13348988c211612007c89e405b84da0012008c00504da001400887ab20dd00467c08011227e0ffc06c814f21824f74717802921ce016c43292930fbe45248a1914d0a3238f4a4187e880b73e040a790c103724ddc008913f01be4f7402d8e611cca0f2c002808f08ea02ec1ec81430b8e239c322405b9c5e439c28b8301228611b48a480218a32139a008c0051cc239941c387ab20de053c0aa90c1228e06e4209919f26ee38bc1e585171ec245248738533228614648a5801b081617dc6784005802244fc00280210196016c7c0861f18d640a401081bd2292016c00290c1002244fc7c0861f029e41bc26381bb227a02e402f80d5010e3984732914b025e04a40cf81a116a1016e008913f01761d2a010c005218202e4008913f205211d405d80f100b6451c30f81511f0241bc9a9914b07ca10540d8913d06e20d7c01081d88363450426c8007082e017c06a8087036206d48a48965229a16dc17b932f08b506d68a080d5010e04bc399920b228504be8a685b70369016e008913f01720014860805f2052035405d8e611cca14547c0814f20de007c89e812f03b2016c0c0819f034215b487386e1229203e42278b09226209f4961412f802244fc00290c10a2a3e040a7906f098e01540ea812e81e3398400f8302804336a4003914a800b02e4078800508ea17fc9ed906f205238bc8738183004103c60dc8147002609ca010c1b9028e008420b8039008d00169ed906f205238bc87381830372051c0788011227e00142098415037e451a002c8610a2e45240029142837f05547c040b98172452a084ca0d042902e605d8011227e1d2c6584093a28e187c0aa93db20dd011e06a8108802302ec00883e507fe02047c04011a052398400880470172007c04940b9882e035405c826728e62eda05cc41701aa02e40c080be8173398400f913d082e3e0402e80d524be11e43f181cf06ee105c06a808708ea3984732888901724534157877b0bf606c40d691492182439c2aa81be817325945a8857300ad024e89e80910126439c2219130808f004489a8da51f01004681482730022004c0248047220a41bc8a5859b04be545401e841701720e948a087c308360ea42599146874b035445540b9807a0f141bf86f5074a16dc3df89650f92452405c84db27ba4302212c74f02bd105e228844f229a25948a442738176485a135c26d2051097e05d8080821351cc04e40df82124f7205fd4731c8502ee21280bb0182037c47e913501ca3e0420b80bf04e6231205fc0e51f02097c8a3861f02aa41bc05f87d684bf15b406fd14901be40a40728f8101d644d42459145089e105c06784770fca30849a687b304ce09ac12f442fa7b64302212c0df20510be60aa906e84e7099c13982f8882f122c8a280c107ca105c8a383fb07de44fc4229140882f122c8a280c1082e452c1fe8c6b227d105e24583f5a28a45041f8914a87b73e041bdd14107f2452a1a6ce3b21cd0c364628edb04ce0be6135910504bf097c8984295a1ce38bc86042439d3a08a210ec69b0a150806989929a838f1e24370417b8eae080207ed2e90cce1ba475c826525860c340e381eb11462e1a035c11b1d461fca02bc05702f615e42a2806b1d9203f4094821c81fb01ac35280fd1d92163210ec03b2155015e2bc80fd0a8a01ac07b94cb1d92087402b8650843b03f42bc854500d603dca6585f282f73b242bc854501fa044670a8ae3022e2952035c17b1d9215e42a28a051d92344407e8ccf0af214f4693806b02221fdc35884f514d904460fe909c80d704440bd8d2f1d9203f4088817b00d60ee42bc85451d9204a4502820720b905ee2bc86db0c8e4974907869d02f504462bc86db1bea03f42bc86db2882191ca1b85411052043c66740fd8af21b6c14a82430af23b242a280fd0222109410e812901ee0ac407582bb085e01b490b8015002e52ec3de8a050636) (ReplayFast.packedGroup 6 0x1405d9145008645042338cda80870f9c22680db09b61d349ec8868806300a401e906f000a00c481480b9228201148a2800901aa060c87385151f0217fc02187191c5e430426780478ada4522022c577005100c61c48029007a41bc00280bb00a24bbc0c080311f0200cc02283e5083a451406c80770e364b1c02383c10956047c025c0f301ea0a52023c0bb175e083c2e7942100a202ec977846902e65022022c05101764bbc5d783891cca0eec77285108063014405d9213005300f40149029008e011402a804b227e1054018404b80b6060402a838f08ce012c873805f229206bc01e906f01ea451c00288370e7600bc190405b805240a4023804501764bba02ac0292052011c02280bb25de017c8a4914722821354213803d20de012c87380f5000a060402a913f069e14348a585270b6e1764541404780be45240149029228e10c47308e651f02011c02d80d7228a44d499c88df22820fdc56084d5007a41bc00280e301ee44fc25980af1ae1017e02f80172891017e8fb913f072a11a401e906f0096439c07a80292052451c00280bb1cc239949778181106e1cec01781a526be111450b850d02da06ac0d690c1227a0bec0a4405b9f020364023404b836e02ec014902900964bbc0098176809700a40c990288053451c04a803d20de001402f8f8101a201c48a083f71b3600a48738183062601f4004805b227d00a602f8431009645242b7843100be012c8a48f81228e01c48a083f701a24514004818129c600a2038c43100be012c8a48f81071e01c405f405f80be0e3c312805f08ce00f48378009030602ac873409d81761ffa02fc25f2282451c01e906f000a0f9404e805f227e452c25980b3218215bc8a484d51ae21f2c3e792c70e060ab427e90e700362efa059d14106fe00f483784b300c600e40438005017603cc26c80b3229206f406f8edd07a202dc2db8d89051e36443a2874d059244c4380872f03be0e9c4c684fc81bf12cc4b640b39b0248b46b8409da28200f48379145001203540c0818321ce0274014d0c1000a02cc8a485291c7600a491140b3889a133c942409d836e538c08381970af1012e7c080d1008f451c8a1803d20de3e040198005008e053c8a2404788be3e04a109147007a41bc0198005227e100c03b87190f9235c40e4914080630e2444692408013451406a803d20de00e40028031228e011c89f83fb0966390c37d872700121cfa023c031228e451401e906f0072012c8a1844b008e101c8a5404b813a0e1c0189147228a00f48378039000a02cc8a4844f104e3e04920804b082a2232059c09d00e20e1c05d80b3017f02540028d9b2482188c286807d21cd0276018803d20de00e48a29141089a451c00280bb104e1d2c7c040318062451406a803d20de00e405f91410836145c8a1844b08f6027205fd145007a41bc01c844d017e44fc1f38046817f00c405d8421010502e62098516815702ec66d407d807a41bc0c180f50e321c6c017934d00fa05b204dc03d20de439c0c18f8101a203d4002913f138e0c4c8a2914705be450474b837f1b36452c38c871b0f9200bc9a6862900fa45340b686370c7614349d5407d807a41bc0c180bb035e06b48a4913d08d2242c473809a80bf0e24025841f10e5016e286843e80ab35c4a2d8836809b106c040403d885e017c8a3803d000a01f408090e70156037c026914503461c643a18ad30369013606f8f8100fa016c8a08055227e3984732804d08a217348a640ab80aa44fc02f91470802452a03ec055227e017c8a380bb00fa0f94201819c80fb00f405d807d229215bc8a293c91f0202ac0d0407d80fa439c02f9147000a02ec26b8ad30e9a48ac397871f09f612ac097803d000a366c448902880fb015402f803d279e43c4094405b80aa44fc02f9147007a00141f4805b0956150c265810500fa430426c95050ff61f243a184cf29ce04f48a4834d228501f602d854300aa017c2658105095644fc1bf914707d200144bd80b880b702ec01e89432052016c8a283c527b6430403e856f084d01f601e805f228e015489f83e9000a136443487cf24561c0c09e84ff21ce03dc080901e80b7017c8a38055227e0fa405d844d01aa013423b8f810fce1e6c99794e92181015602d914500fa450402f914723fe3e041fb805f00b645148ff8f81007a038c814807d228201548a380051b361c6438f87430e0602fc255812d01fe040486090e709b204f205fc05f228e0014a82842e80b701f402d80bf00be11d406f842d25bd02fe01e8dce80b712ac8a0805f228e0fbc2268005028e331427d86b707621fec8a587c900b60f4a03ec055017602fc7c0841500f902fe05f8411228902fe07c90290157001402f91470812366c39087250e364d3406884770896450c04a830d082e44d202fc0bf0156017c42e913e80bf017c05580bf01761f647c0804d089603c207cc0bb007a250a05fc0bb0fb23e048a08577228a17fc226804d227e036401e8005017631a4814847d1b3502ae01e850302510136002803705ca1f1a01ece651cc200f481480bb009a02aa059c7ff1f01026e898809b226900f69e4803d227e06040c890e7085e00140d580310ade15dc8a4914715a61d1497390a90a1a146421f914280633e048a2914b0062001420581b0807b00f406893c91f0100f60c080bb007a)) (q (ReplayFast.packedGroup 6 0x8ac129896a8003001436f8579090a0b8c0e8804b0c2a0134142801f04fe000200fc2430e090006171868103de002c02683c303b206e40618615000a0a143208a7b04221b7c2bc848503a2012c24180a7008a230c16b801f0286265c2d58125075e16348bd8fb5048a0002026c6df0af212141718331008a07340ca81652676180c00683e312d1012e02292ce801304dc00440458c2a1a0402285770aea483c92e8669238e089a022c615008a16ac9f18647009a012c97a826900ad013696c800b08d6549a025c6150ae6191c07580050d0250645568047850a0b02022c0050c2a19c4335925d0bee15dc2b9864728320a1472e4005800a515433886151bea15cc33585770c8e1a04556948b0c2a00146fa85770c8e03ac34094550ce215cc55693e32882007c6fd82c080134c5c063400580124ea4002403f8c3618d444b85f913ca253c1ee83330645007e6fe81d906ae18d2002c01f007e0024a2086150d021214241863b0ade003c98b85ad286e01ec33b866b0b1248042fe81f311ce0b840bf822d0009007e9f180090d02007c30a80090b5a00fca20866b0ce218543408c1513421d7c0de8279079100fe004861506e20ddc00a863f007e0bba004c047008a003c00440458c2a1a041b783750a620054321803f054e380200ac6810c2a14c42418575038d00263d0804703aa075c04094411a6a073c30a86810096002432184830ade15d4037821706d610d45da8c2103f2005438581e71eae2a7403a8a98802b45fc892823f1f75002602381cf2882012c026896b0f4200fc31a847103aa11bc0eb808100de085c05692c3184208ac00a8027024a4f74022800914ba025c5b5404d818a18d2025c1d7039e012c40986311d263b0c0e0404b8d8618543408643069615d41b540478c2a19040079441008e18c4361804b0a8a225c182894f120a2794099896280970584a2080470c2a07642ae81bb1bde17e2023c7a10c2a065438b83c903b10116148844117d629b404b807512e23b545c640438aea15a402b8642807f15cc2b48056807b081c1018b9880732cac5919469157900de10f8e4a806714ec2e44031807638fa017c69b291500a615d861706560d4c3748eb90d4206f407e81a6804300ec6d14009a0b6420c11f8f20800b34d413780048007000ca7884bc800b462c8c84003800602740109147001245140149143007a41bc002913f00820e041fd84b307461f14381914b00761402010c00301760132004cba30041000e01e906f000a00bc0188003001247fc89f8ba3228e3a842598a7080133e041bd803d20de00cc0018031005e00a48a19141070a018c04680051cc2399404994e7016a40a49ec81930e42439c77980f501ae1ad489a81ff0ffa44140278aa080070fd40188181001240a48a280030072036401b40398052450c017914129ce4f643908031030200248148003007a41bc0028ef3006f06647c040318062451401791410052450c01b80dd20520354aa383e504bd00de01891450052450c8a084531f0217fc01c4031800605a42bb80031cc2399401b402f806200bc00181b91cc239949bb8037879600da01cc03d20de001401980d9137900de01e8fd9228e06e4014906f000a02ec0ec93771c5e49f48738257140a06cc53f8167055100c601780030052450c01e906f000a4f747178013021615b487391490a6615dc90c85190bfe29644fe8503042500be0018029228600f48378005030200bc7c080330062012c71790e70ada15dc8a491450bfe06bc28c80d9143100c68a38003037200f47308e6500624ddc1e5844726aa1632018d141228e13548a4802f0ade10b2017ca8f000745048608031005e00f483790c101e600a48a19141070a114c031808d0086539c001874524124d346d084390a1a00dc8a4851921ce00fc0c08193205200e405086b504ce076c1278263226100fe0db83e50bea05e201bd1410052450c860804329ce15bc2b6914507de451a001c02922864504860804329ce0f941c28453005e00f483780f300c6023400280bb1cc239946c4813f01b604f491381a905b64524873913d03a2441401f803708721f6c35c81db03be44c40018e2512164e7413183710abe1bcc969866f05061ff201bc0bb012221ac0148e61006d010e01e906f01e600a48a1838508a6001405d8e610f961f3c904922b087204fc06d813d244e0b6c8a490e7227a024443580379d2a000c9ce86f303ed00be86091410052450c01e906f000a3e04019803707b600bca734037a1824504018c4db09b245242b69146805f1f3c9ec922b0e4202c46c44029805215dc018913f012a001405d9145008a3e0402e80d9006e1c64017804b00864504233838f22960d2486080cd1206336c0d481bb2292439c09d913d089e1fd419f85ca80870014018913f008a3e0401b871d01b2017402190290052014486093dd1c5e06e400990e7011201540d7804680ab113404a80bb26660334235914d05560a8c898827b22690146014804b000a00c489f80451f0200dc38c874301b6011a025c03d009641ba022c26b008700f4014803120de010c873818300122e8c04a809a808700c489f8029007a41bc0028e2f218203cc2b69149008601148a0842701b6136c3a693d910d20fac8a5404585be00a2021c0291c5e43042b69149007a41bc0798031227e) (q (ReplayFast.packedGroup 6 0x404b82150062483c0ea8001012e1eec5418b11022e49f484d8379029902c62f289d6812f02c404b87d90f1a048a04bd20f24fa075405882b9045a025a058c1d50002298c68c8d1715e61794103811720d1026e93e822f03aa026c9e1882b102202c2049c379012502c606081208137483c136809786f203ea02dc20704062dd202cc22f012d009e0aa85e8804b078c08b811b1569008693e8cc51a3200845118223045e009422a92a10135009693e8021144634641118027045e331402d805926a60bd4012405b804249f45118027117e1e4439b8d190732168c0008a80804f075401089fb022604747758a708043331468c85eb03aa49f403a802100b6088c771811324fa02bc116802702920a1a057cf8d02a205a479b405b822e2ada012d07920f60fec8394021998a0084a64845505ea1472010ccc500ea34640ea927d004204a479684f517da088c1178f1a8043331468c85eb24fa00840128b3b04060b640008791277e2ff2012c54324fa300402d82d90f221cdc948802480b7150c93e8207004b2ff402d8216804349f490785431a320dbc010802500f900861628cc50bd601d411192a300020082056d4c926a6134a049c0930bdd008610380208157043c95085f2814f09b4412829a81431214a4d409d80020ee204dd5170b3d01f6195954c80b30fb42dc840307ee454a015c3df005608b2026c67f021900c6136804906d900861018b8a801f0004010803100b2003c01d84a3009a4a9a010c059013a01640188001009a1af4007803b0042007c261404d84e213c468b4021809a000436180310d7a016433a800f09ca07541c9800d0c1a0d5c01089ab090d013600080310d7a0164007803b26d2013407b8bf50d121cc44d586f680630164000803080b3016403e84f114d501f668d80598c1e19d400784e50076351c1cc807d1cbd00c66b584f11525003e33a800f0006139401d8de921e2044c01880590d52212c943809b0002028427893ad146102869d38c608137128c1d8812680b3139434293f5180a0164251400f801e0284018c4e501361b2c05584f112fe346c2bf80a7073208940188d190d0a1bdc68f40ab807629ac531857f0d1238fc1cc80a79d42044c4a5400f85d20284272809b0a6a00ec239800f1ba207f408982d90ed621549dc86a90d121a1c4bf8d1f0dee3462050c0a100020ce2050c0a12926358c2748d4e814300ec0fd84af0a6e097204dc09b0706026c27889f70a72299204ec0010939026e27281e501360004183409b80061b2c07b8175128a07f42bf82e68127025c264809302a23b9a04bcefb046608fc11c90568127132483f406b873e01aa03ec113075501ee2be8289040e1794484405580aa282a03bc591040e085489540438ae6010a02ac67f0b2201dc2a1850500aa0f0c15f867309964fe4a64831d040e0b7202ac5430b22141402a40778cfe01dc1e1859114a60a941dc8ee306f901de2c88a5300ee0ee415286170cfe081c2f8807b09c20df48939199063a0a14113883d24ba15c431e940f003101ee52985f10b2201dc1dc82a50c2e191c8cc822705e501de52985f10cfe185c19585311f7a0a9453089f700e30474033c20705b2247c0bd879280bf47ec3ea86cd056207f43b888710525017608b8af080b714142a186730d8a384c528825929921eac08140578002015618f866d22c1014e362820080a3015c4f7404f86b600963628025050101360fe84c2809700046644047800200d2022d4cb01cd0106105857f0c220b1c12893a31b1e51dc3c8878b0082072c3a3936519a609d4303860910be034c0c182af08ae06b499e403f84a24eb41b483450f15007e0fe80f6803b081c15986590961004e8ed84ba8007000c45685570fba019a001c0130376000c1ac4013915a155c29e85f90c0619b4318852b1b66225c0e14003915a000c0e78db480070d4406580c1003a155c75c853d03aa1654056845f08d6119ca1383b70af24b0c0b586030cda12fc5df836f06e2009c009822d000648bc00f4003803e1084001401f98da308200ec5570a7a1b141958a1b003e075401f852b008a032c23581770c06009c0098ca906e209948508290800710a400e8003007634d2022c1d50a7a155c00f803f038614aa01fc66d094e0d542fc401f8aae14f46d9852f02d612947204015a6ea089c35b40118762150c12a850300a60042005c25b0d99002608e86fe800f044438683c72a7100162b58ebe8003001430a8681000215dc2b986470012497c14286e1290a529c00340098c2a00042bb86470ae61a041b88aad000f07bc0054001800a185434080010ade15a413486470c7e025403d8aad16a20a1495a4001808a1854340801f090a120c2ba9317001200543698001066606ec1b580470c361194003804b065e06541ac86ef02ca1a8401f89890d0e01346cf8960809b001c34385831b3e239449182c70b2d00fe69a89e50b0600fa025c6810da618541b58333000a01140fe83370096529c0b2804d009e37fc11d894e809f001c05e8d9e809b248c45d87b112b1012e00386ef1326255c1208366808f185400f85750d024c5c00a86d300020dac00282e3008e190200ac6150d02481c00a824700f6190200fc0570c7d000602586150dbe15e424182e3000a00040e783770c82007c74980cc803f1784636942903d2) (ReplayFast.packedGroup 6 0x22c371804d000a4ad401485f1015210f41f2808d00ed02a6371802907ca158a045c6e3005202ac2f180a9009a0014103808b10421dac9d18c25000a081c37180290156178c0548591042a44741f2856322560f1c1598b88815702a4055804d000a164465a8b9104160854159911c81571b8c2f8802881531a6492e8ebd0c5a15ac322408da25a13841f98f7a81174a446bd90d517250136003800503ae15b40464005800a1b8c026889d00520f942c883110116198417880168117185c1f286990ac60f94323916109c20a5a026c6c30099005e34c8ebd0c5a175a002c0050dc61644014832923722274045831106ae0bb417883e50d321b0c33f801708c218b42ec40178d3219fc2459093019a39cc0b1801681171b8c045892d0ade46e2045cd29000e0c3c0148207011602a475e862d0ad64992054c93b28c6348a045c8210ed6022a050c0071c6d026e27a806a812f1414003409385b21b2c3c887371b3900a66948029000200d49bc8d26811b1e7418591b8805302340ea80f70002024c16680290429024e0fe800118ce2c646af82c70126352c274824c8127000436186830a860422046c08d011f0004690408d988a00eca9d89210d52212c94393a303fa03dc0068b730d42086c15e408ba6e20c52044c03b0d52212c94393a31889021e8b0822713a5021611185eb0a9e081c124405982361282029cf911fb616fc7f9404380021df2020c023008100ae40381288047262c021802300763794417884d0055010e0008043109601fc0294057803600aa029cdb9127d010e011803b0057003c3564023804600ac43e80230056000447f80430112021c08b81870eca4964028c20705b1008e10180430112021c0008023022e0612021c04300560004192402b80a2010c029802b00ae233c29b88c680af14e429d899c805702144c8802b0d32014c29a850518ea1524028804300ae22d429c893880af26440218089011a36e46e287a702261d6c528848d0a4601644674053932200ac34c805100860214044808d00a6150c2828c750a92015c404851f119e24e46e28059822e226a02bc0430ece1dc46dc8089010e062c45a40538112023402b876124c64d9402980511b7224e202bc051008602240438057119e06344ce405780860224043818b118e21e408d880509d6232a029cc790a4212544cc402b8056010c46d8051139202240468087136e1254150405180060144015895280a3010c01580510006236a028c99100a238240898dc480a3000c0158089010e26942688db8805700ac044808b00a225244af83270f4649640009205139d01460288db912550146028808d01161e943d387470e923794305898700b2264434d8089010e06340299161133d014e044808b0c32014a028c0430112023404588b511ae014430b87a50e8e379430588d1130e014e93f81fd1b1d0146021802b0112022c45a83271171010e4c8854500a237ec04680870116177c0298dcb00863772029d3990bbd0146043808b00a2177c9cf93991b9501464768053010a1424242826900a1014e049805700a50166000893e80af015c04b8545011e028402c809b126613bc49340a1810a022404688f511c236e46e287a702261d6c7048fd911f219b46cc8de10a9231d4483409b80b2146c49389330112021c4c38711078e40fc0cd90fa80b302240458058812714140494057812e046c6e288e10002015a04bc087011621f44428db90f4a072c6698001113d024e047888f02363714495408f8112022c478892f00b3080c6c74057810e022c08d82771b8a24fa029c8ed2959010e9938052805700ac0038505008625e2011c8a70046227a021c00709ca010c0ea88c0808714ec021876524b21fc408e90a480870224043818c805700ac4f18de510661dc46dc894c805700044e84023810e022c6f2878119a500869f48218802f008c047858f086e19f2003c1d5000e150c00b8056800f075493e81690a36005c010927d000e137401592a12a2e010c52986010b3d010e09484890086499c01240078252005c010927d000e1c340e98a6900b23b8c021405999b23b845eb404380ea13bc7964007802e008493e8043000e294c02c83c72846287c11689ea800f483c00b804305ea04a493e83790126426c0034093a41e04a400b804305ea49f40494059802e0bd42c58a528087483c094801724fa010c13680970e5a04441bc80a900b1025e1368129284631a411680e1000d010e094801724fa010ca649423045a025c0558a52812f483ca6483790951010e9078129002e49f404d80431dc6024e11780928087483c094802124fa532c84d872d0086118c1bc8bcf09d6025a04dc01714a63b8c3964043804a1c3411181392196431c86290171152432200bd20f002e1b6c1bc8042806308dc92140178002005c0eb80a0802f483c1bc948124fa08bc0188017063a486407d4031a90200c40a2847f0af1001e0f6814d0952001a04bca53022217a4796403188da1ef2013c1c526e5008628d80b324fa483c0ea8001012e2f7c11180312142052484d87bb016a00840578379004d008605a8001012e08540ea87bb013600844fd811d06da29c41d98498816b02cc93e81d50002025c0fe8bdf044600c48508149042a426c3dd93231e3641ec823879102a61d045408831061100c601882148167)))) (q (q (ReplayFast.packedGroup 6 0x3434e8b8f26ea085401a8075040e00345088ee300d63ddc2828b80802b00340088545065e023c00a80351dc655342f88260802b0034a43802306c600540064023801a00441978545000a1b8c1b1804f2a9900160068d29000a023a006c0111a4e003469480290066000422e804700e61a1c2f380771376301c5c780571096214442492870e821fe46bb858306ae003c3ee855b1516357c2a480cd078e0cd41a182d1092e033c2e284df011a18840ee82d30412008a03bc073001a00a469385e7002234a4019845d2a762dca039c011001a34a4693803308ba00a403985ed014654ec5c84073808e00440068d291a4e00cc22e8001009a32cc6038b8f1aea015c330884b10aa0ccc943807f0eee0d945ce8c66808f349c0268046801b0134693800d188a349c00d8c8b192a01360ea801080730cf43c7401f873e00d2008ca65007200d4039801f009a03dc0fe801100fa2c649ca8056809b007c026801f016e01ca00fcaf500e6055c02b884b250e045c00f82d880e700e401a8d2700f6005201cc0391a4e02a449084f900e601dc96586ab1096214c9438753056901de03d808880e713e449080a9022e055c2f680571bbe212c42988190ec64a1c32c85dd0ea60454a95820d02ba057c0ac8073017201dc17e86cb031e062404f81ab0e561c8a05cc7270eb21ecc0c381ab02e102de000876f1a9502a601c8b1f124213e4355884b250e000458c9205159500e605b804d007202dc58684ef00f60f9405c84ad16360f1c2f18075040e02a47ed40b98072146a05bc0b700f6021a05bc129022e00e41f28075016e13d468440b79dc63cb2053c06b01130004659403980ea00dc03d85050252243c04486af09ca0f940af874f250e0b5416180a7056e37f42bb89810071029e1f28ee281130f946fe857701123c8428a922f098a103a044c3e500da39244228bea80f701ec69380b51a521a1400f808880f74a0c000807b00fb055c603803b03c101ee69380070a0a012c01a84e500f62fec5868d3f058a00042c9839f1abd01ee003804b09ca01ec03e89fd144a0b14000824d1516082c02a407d80f6001c025803509ca01f40008c0700d7081c035407d800201f203dc0070a0a012c01a84e516062fbc53982130272232403d879280fb046c24793211dc21e4c1ea8757093501ee3a9815a809b000458c404b8a12001a024cd31252234ea023c2db001900de02586810db21b5401b8049042a302c0f58794806f00dc03d807d0cfe1a0c502867f053d00de02593c90daa00dc36c804d053601ec340867f008d01ee03e804b01ca00dc34086d90cfe1b54053823506350136136804b817201ec05b86810d060ee401a804d009501ee242807a80fb01ec03e88b100f502e603d867f0d06279a05bc07b0cfe1a0c03e89e71b5d01f633f8683090a163203dc03707ad0196076890a809b10342018ed080973b342028ef8806f19fc9d4803700763aca01bc67f0d0200dc077821e806f03bc3408215006e0de443740378d0219fc10a8036808f087c6f94035806a075401a804d000e294c025850502224eb43c98757008e3314163878b0f2e0194941804d198a294c2828bcf11ee2ac2032c68f068249c2025c04d006a001c28280650222294c662804b18722b0c61888f70fee01f484e406583aa00d6617807b1902011c662868f006a019403ec03503fa081c93f8cc880f7012c665406586e64d5c118404b800233242f2804b00ca16a44e0404b8096011e0238cd08097012c3658001199201f403d8d9d040e205c41091f10e6a1dac16c8dd7009a14d43658dfb0d8a30ec61a850f0c0901ee0008cc9058e1b2c03d407d800233243658e0d168501ee103908b1b39012e025804d0002332486a88210ed608141338535006a52fc16c821517521e1460e830f1c9a20f41968dd68097012c365807a806b1b7436d86cf009a02dc2c88691006a320405e8b5d04163334a628c2e806b333405c86db0d9e0134617800100fa33241038a53058e4e8c748878b0f461e5c5e68035017e207434840bf858e2db41a084c0817b1b7402686cf0db6553205cd283009902dea0c8cc8809b333c0008cc9009a13b2004c53b001100e61b083471e4d00ce01980bb00ae212c05b80392126000419781f5112d02de05c801b103200040018b79016e515c37e40b7a9224ecc05b92908173006c0008003071602e4a1886fc81730ce432c8b6e806702ec00780f703fa015c425928700364e8c01940b7840e0ce201cc0bf0d321a8405d80010072304410380bc80731b0c32f83c30d321a8405d80030d3e34d400080b91afe354405b938f0f16537459183cf007102fe34c86a101761a7c69a80010172000c6bf8d51043e12d405ec6990d4202ec001947f016e300c18b8a6c816f000400186990d421a7c05e8d351aa22fdc05b8d54817b1a8405dc0b5001902e62be85831b0902de2b286c700f502d6000823529aa0cac0fa881281670bac60740afa6e24e8c5d5405382de014a055c00729690106a438310802f082c00b403f808200fa054d4cb225101161978044811b1a242714033988200cc5624023804604d2045c0230d6901de01186b8809b081c00d804d1096015a026c819250e4a449d18c3a802f184c2d040058b221b8c01483e5000a013410a8017040e01da00bc661108e005c178946c80ef) (q (ReplayFast.packedGroup 6 0xc0c0807f0a96008e03b80688043012406c808500120a7403d400b801201ec0398049007e0084035400981320214000805d00fa028c000800f0afe184c00193f3293e0e6401180b8800700240ea80028013000400180990146017401f808d0066034a001c08b001600cc004876b0092000400786c10d9a000c29b80770052029c04240098002003c902807b0002003c005803f00660184004802d0086082c9e282d310423812016c0010d76003c014807d00ee15fc29b8207102900260058033001200e2005c07b0116002c0198037005201dc02480a90a6e00b201bc399006e01f4042803f00d65314024403783fa50dc051400b801600040518003013600cc072936e8017000c01f8033011a00dc02b800b007500de01f808d0c2e000c019805101aa00dc08e833b011e017a028c03f011a000c01980db0df2000492c8051001d02fe06380bf01923eca063c0d11f7100d601a8fad018e465201ac03501863eba072c03f011900de01b805681c743f48f1851923bd03867ef85191fd1037e01f903881bb36ec3c540a784160b1c05340db8072047401d40d9807e01aa06ac0031cdd02d61d68a668107425c05a908d2542423c05f80c91e4242440748082816b02dc05a90912a2e423a01bc11d006d01760ea80d501b202640ea80d50002224c05c8119042a224c1dc9127003e01741d640d98096026a06ac1d501a9035e7f886631ec9035604b80a9022e025c03940d380064dba068c0c72355033e285821d0bed005e35d8016819b0f941e6403587ce00d2064c3f10069031e1f98034818b0fdc01a40c387fe00d2060c40b006902fe1fc8034817b100c01a407580ea00d205dc5eb006902e62f88034816f0ff401a40b587d600d2057c405006902b627a803481430fa401a409f89de00d2044c3c700690016297800480ef1b14002402b8d2a49ba011c03f03e1008619d85990151000e05086c5013e127c03b8003004601cc4868535005637646f48141015205f428a8035022e003c010938c805700ac050400380e6000c04f80a101120124215878b119202a2053d47700f901de03b80a680070284001806a80ef1b2c000800f1c1a0122032cf19047a415a01fc06500220004007807d0afe000c0028077010a01fc024803f00921254105857f01121a5c992878b015d019600180050022019403f84950a921b0c01480730002003c03e860f07360122032c01100ca004475e80a70d8600a400180a10002003c03e860f000a4cec03f8089092a23ca034c08f00d101960dd806501324b6400a406580ca026418d4065923602b40728485090601940e8829105fe0372056c09900de00a448d848b12790266466892d0906122c04c401980320012007c00f1a5d02a60078a6c814f003c69a40a3801e087a050c00f0ee5027e0078a288137003c502408f801e37fa046c00f2895022e0078d108113003c5f44085801e2dea03fc00f1a3901f60078d3880f7003c64e4077801e263a039c00f15f901ae0078d3c80c3003c63f4057801e3572024c00f1899010e0078b4e8077003c62d4039801e2b4201bc00f165d00ce0078042805b046c737401b9a62311c5ba829d192d003e000800f005a006c698402d806603dc0fe800f00764ee44258819005900ce00d8c4703aa006c007803b1a62322c64b402d8076006c02493cb188d003e05a8001006600b422e803b001e006c64b850716e900b600080bb0d420d5c84980f7042a39cc30b80cd117a24da00dc02d006e00ec00d80611886117434480f7001e07f44598c4a805b00dc0168c4e806f00b401c80371a3e1a241c6403982ae03dc1ae8056806f018422e801a805b1b8c039803b2772212c94388190dc6006c030860f1d764a441cc81fd01ee0cbc30b8037005207c401680050ce600d4a8f92f702264eb4624401b89da006c02b884b103200e403080f7065e01ac30b86a500520c6c037826d077a491c14d40739896369c69d4019865e0062035c0c900ae212c40c801b007307f49488d0f03fa006c02b884b10324a442ee811b14d5006630b803880233afc2b680110d3217e444e836f291500469be86990bf201ac75f8509006a00440398ee3003101ce75f85090a0a0272008c6990d86503c44e82ed002101ae2bb8ebe809f3d6c28c8fc8809b00d40008296808f022c3e54037806e14c201cc0370dc900a601b83c2804700dc1674015806e2682008c0370721003610380a4800b00040268005196600140268a47002a00d403a8011178600341888085108e32d2008c00d2506001400a8035148e01d40118cb5001a00442a280290a0a02b465584ef078e3f5c431951718bd00a60028015006a291c64884f5014d008e0028089002a001401a800d0a361394523806b010e324200ac00d0a12483c0068509000e0102002c08f00520054105800514ca00340119481006a026c62994c51a9d008e014800d002a082c3098a650072008c28480350136518c6a6402394ca001400a86130416003401480390d76008c023876b0d9a013c04d8035290e0c62027d0d51a99011e00682d9023642c45f7403990421dac9d184f305b100a600680150416184c002802313aa0034282851b00220284604866d0afa294476781130732518416c402380724dca00ac0151712001400a8023167a0cf416284b714c9008e000801514ca) (ReplayFast.packedGroup 6 0x4036805f023a022c09480990176007400d83b9213d003e00e8001002600fc00b80070056009c4498b25001e2b3419d80dd2759009e0148057017601141304009815a002200bc01d005a00fc0008181002200ac00b8a950092009a016c01d0302004408e853b00561aec01692870fde473ca6e82d50cb612e40188001016500b6007868d10da1bb419d8017009228c400e81810022009e0178026801301d40134007803a00ac0038013011600fc0008b99152a342c02d803d02360acc16c87910eea026405d8008800f000401586e3000d00ae00e802b00fe00b4007868d040e08c4620402d805600b2017c09900e900b600e803f1a2500ae015803f023629bc007868d0056046c1038a31046201aa015c021005600fc10380b1005a179410385dd0afa1b1c3078ed7002a0b641ce83a10f161e4c3ab802f1512123c25c84e50072022c60c402f90da208c346800f0dd61704019802f091e3862019c2cb09261b9a015c02d002e00fc024802a805b081c049402b8056179410385dd0afa00b42d1839d07423a3c16c87930eae1fb425c84931a3e00be4368823001e1bac2e085c308b2018c1108047019900b640f88210eae1dac983402b8bca15f400f891e804f14ec01640158172013a007c0130c3a015c007807514d5003e30d861d001e004c2da8057004e02ec0158fdb00a6022400a8fc30676318a013c08109c20bd406f400f8c3a0194013802f011202ec2da861b00ea003c0158fdb17461384322402baa2e0f8438986450c2e0272013c057004216d404d402185b6004a00ac2f10029005e0458012800b002c2bb80010016021c00e80990ada15cc77180210a2e005c1dc8037000a06dc04f8bb4802f002c0108017004e31aa00bc00b010e026401085171dc615cc2b68017000a06dc5da8897004f02743d64021810e007404c8ee30099005e048809505320012009c0170029003600a8267000208540518099001a004c0108129056601d40118205014a02b43a88778804741642708f18801b005400b8057002a005c006802101460004011400d801a27e2011c20305b21e4439b802313fe014400f88dc804714ec0138a668027005401080a300fe004c033853b004a008c013c051009d00960208014804700040344013802a008400b820300ae0b643c9875700fe02b4017848f11ee004c00f800100d900860508021004600ec04b80430406280c30886bd076a1682011c02114060acc1338001012e224c08c8075008642b429240218e1a00043c28892802b00ac00a40058066001200ac023011a3b8c0118577002a008c013808d019e008200ac025004601bc013808d006a033c1f0822f01960054382401b80fe007c0394007800e006a001c0550005028e00382268143001c240409f9bf6000a04ec0072859026e0038bc681334dd40014097a902000a047c007125100560038014811b1424001408b8d3a000a043c69b000502160038cba8107001c60f407f800e324203ec007193501ee0038ad480f3001c64c4073800e325a036c00715b501ae0038a4080d3001c5244067800e27ca032c007149901860038a4a80bf001c5e2405d800e2d5202dc007197901660038c2680af521c0014041800e0104001405180064dd405c404b80222c12024c4e500734974001403180061394858402f800e324a012c0030d6e00948d38031005e466a018c031007211547d94039806200948d380bd2542465a018c003004a146a017c0c501423ecca649196804b00040179197004e009405a402f813a009e2828002804b000c0138fb31c220092013c02700573844001402780064f240a58ee32122435c0a88509234d0096036802502d2238a012c003004a14249a980751f65009600191a7088e009484893bd21ae054c9e48fb2804b05540a88fb30296435a011d20f0005007600380870005005e00383108023000c003800d0022005c3158003000e00445fc801d005600bc6ac401d8f324a1c14480011a15005e00b801d0002001c64892ff14e9007600b800d000e000c64892ff005e001c648833d05121e2c3cb802b14ed005e5ee800d8002342c0038003290e008c00b80751922341c05c801d022e003200bc0030002004453a8a7d00aa02e400b400d8006081c006805480470ed400180011a0e045c1839487040e003604f807524d20b62003c00300960264000805b0006003410a803903aa04a40038023008602dc0578f191746418a011c21500720754094805d20d100360018023042a00e40ea8129061e001c00680490a2a0efc0189069004a224c01385d08063000c011803903aa04a41878043045200c2024c03903aa04a482e8043224d003600181d500460c3c00384e52a1e003403c8dac801b00e400640238006008c0258048809f007c033404983aa00e402e8129010500c60188064808702e401dc0011125008695080208073025c001403784c20df405b8432806700cc01b8039007602bc0708f5e807746f428c90f68073030405b804e806f00dc06080b71f9d00de7f480af238500ce06b812b0186038a010c0bf1f5e02fc01091a0805b046c02c84248047211c00140218182466a007c0ab0005002e28d80038002000a004c0750495000e01f806b001201ec0058021000606040118049067600b4163800f00fa15fc03f868f092a0e5a016c0210016))) (q (ReplayFast.packedGroup 3 0x2b408d800b00322c2c637400b800e2a4408d8075001608545ca82030566008c9a9800d1ee20074557400d803a4922004c01d1a19000e00e80090006004429d811d0029000e00e800907720074578801d001a04a4001801f023602e484f400995ee299c00e80090095002e0058007012e01e2005c01d00fe001c00784e5015a002c030400f803a01cc03f801f001e023c03d80b900e1003e00e807f003e007403f806b0106046c163807d1c72017400e807f0032081c98d4007803a00ac003800f00fe004c000803f00d2016c08d868d0052007403f807700b2021424893ad0b064c943c5401380420074007807f0056) (q (ReplayFast.packedGroup 1 0xc056811b001a006400782c7275a3a343c887930d961cdc3ab84bb0cae081c2d2400f800e2d2c05c85a6801b046c00585370029002e00180071522) (ReplayFast.packedGroup 0 0x128001000a001c0048003000e29a2001c00b003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35380 : (runProg 6 (evenMask 217) (s35380,get4 s35380 0) p35380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h64 h76 h80 h84 h87 h90 h93 h102 h107 h112 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35380 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R Z6891 u28 28),(R u1 Z5 1)⟩,⟨(R u26 Z873 26),(R Z4746 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1832,(R (R Z5477 u107 107) u117 117),Z1832,Z1832⟩,⟨Z2735,Z6136,Z2735,Z2735⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3990 u76 76),Z7113,(R (R Z192 u76 76) u84 84)⟩,⟨Z1108,(R (R Z4870 u76 76) u107 107),Z1108,Z1108⟩,⟨(R u120 Z2062 120),(R (R Z5587 u38 38) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6468,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4239 u117 117),Z7489,(R u65 Z418 65)⟩,⟨Z1386,(R Z5012 u107 107),Z1386,Z1386⟩,⟨(R Z2268 u48 48),(R Z5703 u117 117),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3319,(R Z6712 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z652,(R (R Z4524 u38 38) u102 102),Z7705,Z652⟩,⟨(R u1 Z1666 1),Z5269,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R Z5834 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3527,(R Z6808 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,Z6948,(R u65 Z28 65)⟩,⟨(R u20 Z921 20),(R Z4803 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1859,(R Z5511 u93 93),Z1859,Z1859⟩,⟨Z2838,Z6212,Z2838,Z2838⟩⟩,⟨⟨(R Z272 u38 38),(R Z4028 u76 76),Z7153,(R Z272 u38 38)⟩,⟨(R u7 Z1137 7),(R Z4923 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5609,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),(R Z6538 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z473,Z4364,(R Z7527 u28 28),Z473⟩,⟨Z1461,(R Z5043 u117 117),Z1461,Z1461⟩,⟨Z2320,(R (R Z5726 u38 38) u102 102),Z2320,Z2320⟩,⟨Z3359,(R Z6738 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z691 80),Z4570,(R (R Z7752 u28 28) u116 116),(R u80 Z691 80)⟩,⟨Z1732,(R Z5308 u117 117),Z1732,Z1732⟩,⟨(R Z2582 u58 58),Z5998,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3591,(R Z6829 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R Z7032 u116 116),(R u1 Z44 1)⟩,⟨(R u20 Z983 20),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R (R Z5532 u38 38) u93 93) u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6288 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4079 u38 38) u102 102),(R Z7217 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z4966 u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2166,Z5652,Z2166,Z2166⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6588,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z519,(R Z4400 u93 93),(R Z7590 u28 28),Z519⟩,⟨Z1566,Z5217,Z1566,Z1566⟩,⟨(R u126 Z2384 126),(R Z5755 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,Z6757,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z745 71),(R Z4636 u117 117),Z7808,(R u71 Z745 71)⟩,⟨(R Z1763 u102 102),Z5433,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2634,Z6038,Z2634,Z2634⟩,⟨Z3633,Z6853,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,Z7089,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z4849 u38 38) u76 76) u102 102),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R (R Z5553 u93 93) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2950 121),(R Z6410 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4199 u93 93),(R Z7288 u116 116),(R u71 Z363 71)⟩,⟨Z1358,(R (R Z4991 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2212,(R Z5674 u107 107),Z2212,Z2212⟩,⟨(R (R u126 Z3210 126) u128 128),Z6650,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z599,(R Z4456 u117 117),Z7622,Z599⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5249 u107 107),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨Z2443,(R Z5791 u107 107),Z2443,Z2443⟩,⟨Z3451,Z6775,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),Z4708,(R Z7844 u116 116),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R (R Z5456 u38 38) u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2668,Z6084,Z2668,Z2668⟩,⟨Z3670,Z6870,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,Z6895,(R u1 Z16 1)⟩,⟨(R u26 Z881 26),(R Z4772 u76 76),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1836,Z5483,Z1836,Z1836⟩,⟨Z2744,Z6160,Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4002 u76 76),Z7124,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R (R Z4875 u76 76) u107 107),Z1116,Z1116⟩,⟨(R u120 Z2075 120),Z5592,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3021 57),Z6484,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4316 u93 93),Z7495,(R u65 Z427 65)⟩,⟨Z1391,(R Z5017 u117 117),Z1391,Z1391⟩,⟨(R u112 Z2285 112),(R (R Z5709 u38 38) u102 102),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3325,Z6717,Z3325,Z3325⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4536 u38 38) u102 102),(R Z7728 u116 116),(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1692 65),(R Z5277 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z5871 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,Z6812,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R Z6961 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z4811 u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1867 u116 116),(R (R Z5517 u93 93) u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2850 u56 56),Z6232,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4042 u76 76),(R Z7165 u116 116),(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),Z4931,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u107 107),Z5616,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6552 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4376 u93 93),Z7548,(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1472 u30 30),Z5049,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2336,(R (R Z5731 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3376,Z6742,Z3376,Z3376⟩⟩,⟨⟨Z705,(R Z4592 u107 107),(R Z7760 u28 28),Z705⟩,⟨(R Z1738 u38 38),(R Z5419 u93 93),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2605,Z6008,Z2605,Z2605⟩,⟨Z3596,(R Z6837 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,Z7041,(R u65 Z64 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4832 u76 76),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1977,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1977,Z1977⟩,⟨(R u57 Z2938 57),Z6360,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4084,Z7222,(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z4970 u93 93) u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2180,(R (R Z5657 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u62 Z3182 62),Z6602,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4407 u93 93) u117 117),(R Z7594 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1574,(R Z5229 u93 93),Z1574,Z1574⟩,⟨Z2401,(R Z5760 u107 107),Z2401,Z2401⟩,⟨Z3427,Z6761,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),Z4647,(R Z7813 u116 116),(R u71 Z751 71)⟩,⟨Z1779,(R Z5439 u117 117),Z1779,Z1779⟩,⟨Z2652,Z6054,Z2652,Z2652⟩,⟨Z3642,Z6857,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R Z7093 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R (R Z4854 u38 38) u76 76) u102 102),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5561 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6422,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4208,Z7323,(R u71 Z367 71)⟩,⟨(R Z1364 u28 28),Z4996,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,(R Z5679 u107 107),Z2245,Z2245⟩,⟨Z3231,Z6664,Z3231,Z3231⟩⟩,⟨⟨Z615,Z4474,Z7634,Z615⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5254 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z5802 u107 107),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3458,Z6794,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R Z4720 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z5462 u38 38) u102 102),Z1820,Z1820⟩,⟨(R u20 Z2675 20),(R Z6096 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3696,Z6875,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z6899 u116 116),(R u65 Z20 65)⟩,⟨Z909,(R Z4776 u76 76),Z909,Z909⟩,⟨Z1845,Z5497,Z1845,Z1845⟩,⟨(R u62 Z2781 62),Z6184,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4008 u38 38) u76 76) u102 102),(R Z7132 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R Z4889 u76 76),Z1123,Z1123⟩,⟨(R u57 Z2089 57),(R (R Z5598 u38 38) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),Z6500,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z436,Z4330,Z7508,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5024 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2299,(R (R Z5715 u38 38) u102 102),Z2299,Z2299⟩,⟨Z3333,Z6724,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4547 u38 38) u102 102),(R (R Z7739 u28 28) u116 116),(R u80 Z679 80)⟩,⟨(R u65 Z1700 65),Z5287,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z5968,Z2560,Z2560⟩,⟨Z3568,(R Z6816 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,Z6971,(R u1 Z36 1)⟩,⟨(R Z969 u87 87),(R (R (R (R Z4815 u38 38) u76 76) u93 93) u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1871,(R Z5522 u93 93),Z1871,Z1871⟩,⟨(R u120 Z2859 120),Z6252,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4056,(R Z7178 u28 28),(R u7 Z304 7)⟩,⟨Z1182,Z4954,Z1182,Z1182⟩,⟨Z2149,(R Z5623 u107 107),Z2149,Z2149⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6560 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R Z4384 u93 93),(R Z7568 u28 28),Z493⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5208 u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2346,(R (R Z5742 u38 38) u102 102),Z2346,Z2346⟩,⟨Z3384,(R Z6746 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R Z4604 u107 107),(R (R Z7768 u28 28) u116 116),(R u7 Z722 7)⟩,⟨Z1752,(R Z5423 u93 93),Z1752,Z1752⟩,⟨Z2611,Z6016,Z2611,Z2611⟩,⟨Z3611,(R Z6842 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R Z7051 u116 116),(R u65 Z68 65)⟩,⟨Z1032,(R Z4837 u76 76),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R (R Z5542 u93 93) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),Z6376,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4099,(R Z7238 u28 28),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),(R Z4977 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,(R (R Z5662 u38 38) u102 102),Z2187,Z2187⟩,⟨(R u126 Z3198 126),(R Z6622 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z550,(R Z4418 u93 93),Z7599,Z550⟩,⟨Z1585,(R Z5234 u93 93),Z1585,Z1585⟩,⟨(R Z2425 u48 48),Z5766,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3434,Z6766,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z798 80),Z4687,Z7823,(R u80 Z798 80)⟩,⟨Z1789,(R Z5445 u107 107),Z1789,Z1789⟩,⟨Z2658,(R Z6064 u28 28),Z2658,Z2658⟩,⟨Z3649,(R Z6861 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3886,Z7098,(R u20 Z158 20)⟩,⟨Z1086,(R (R Z4859 u76 76) u107 107),Z1086,Z1086⟩,⟨(R u71 Z2023 71),(R (R Z5573 u93 93) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6440,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,Z4215,(R Z7333 u28 28),Z387⟩,⟨Z1372,(R (R Z5002 u38 38) u102 102),Z1372,Z1372⟩,⟨Z2252,Z5685,Z2252,Z2252⟩,⟨Z3254,(R Z6682 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z625,Z4490,(R Z7643 u28 28),Z625⟩,⟨(R u80 Z1640 80),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u112 Z2491 112),(R Z5810 u107 107),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3505,Z6798,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4737 u76 76) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z5467,Z1824,Z1824⟩,⟨(R u20 Z2682 20),Z6108,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3710,(R Z6881 u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,Z6905,(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4799 u76 76) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1851,(R Z5505 u117 117),Z1851,Z1851⟩,⟨(R u126 Z2816 126),(R Z6196 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z261,(R (R Z4016 u76 76) u107 107),Z7141,Z261⟩,⟨Z1127,(R (R Z4899 u76 76) u117 117),Z1127,Z1127⟩,⟨(R u57 Z2100 57),(R (R Z5603 u38 38) u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3045 121),Z6524,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z453,Z4340,Z7516,Z453⟩,⟨(R (R Z1445 u76 76) u84 84),Z5030,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2310,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2310,Z2310⟩,⟨Z3351,Z6734,Z3351,Z3351⟩⟩,⟨⟨Z683,(R Z4555 u107 107),(R (R Z7746 u28 28) u116 116),Z683⟩,⟨Z1712,Z5302,Z1712,Z1712⟩,⟨Z2572,Z5988,Z2572,Z2572⟩,⟨Z3574,Z6820,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,Z6988,(R u1 Z40 1)⟩,⟨(R u20 Z976 20),(R (R Z4820 u76 76) u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1894 u38 38),(R Z5527 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2908 120),Z6268,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4071,Z7202,(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),Z4960,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2159 u58 58),Z5638,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3124,Z6572,Z3124,Z3124⟩⟩,⟨⟨Z503,(R Z4391 u93 93),Z7584,Z503⟩,⟨Z1556,Z5212,Z1556,Z1556⟩,⟨(R u62 Z2358 62),(R (R (R Z5748 u38 38) u102 102) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3390,Z6752,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4620 u107 107),Z7800,(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1759 u102 102),(R Z5429 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2620,Z6028,Z2620,Z2620⟩,⟨Z3616,(R (R Z6846 u28 28) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z87,Z3868,Z7084,Z87⟩,⟨Z1046,(R Z4841 u76 76),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z6396 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4116,(R Z7253 u28 28),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z4982 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2198,Z5667,Z2198,Z2198⟩,⟨(R u126 Z3206 126),Z6636,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4440,Z7612,(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5243 u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u112 Z2431 112),Z5782,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3445,Z6770,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4696 u117 117),(R Z7828 u116 116),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1797,Z5452,Z1797,Z1797⟩,⟨(R Z2662 u116 116),Z6076,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3663,Z6866,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3975 u76 76),Z7102,(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,(R (R Z4864 u76 76) u117 117),Z1103,Z1103⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5580 u93 93),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2962 121),Z6452,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4223,(R Z7375 u116 116),(R u1 Z398 1)⟩,⟨Z1378,(R (R Z5007 u38 38) u102 102),Z1378,Z1378⟩,⟨Z2262,Z5697,Z2262,Z2262⟩,⟨(R Z3259 u128 128),(R Z6694 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z647,(R (R Z4515 u38 38) u102 102),(R Z7688 u28 28),Z647⟩,⟨(R u80 Z1649 80),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R u112 Z2501 112) u128 128),Z5827,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3521,Z6803,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),(R Z4741 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z5472,Z1828,Z1828⟩,⟨Z2723,Z6124,Z2723,Z2723⟩,⟨Z3716,Z6887,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z6892,(R u1 Z6 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R Z4747 u76 76) u117 117),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1833,(R Z5479 u107 107),Z1833,Z1833⟩,⟨Z2738,Z6144,Z2738,Z2738⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z3992 u76 76),(R Z7118 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1112,(R (R Z4871 u76 76) u107 107),Z1112,Z1112⟩,⟨(R u120 (R u112 Z2064 112) 120),Z5588,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6472,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4240 u117 117),Z7490,(R u65 Z421 65)⟩,⟨Z1388,Z5013,Z1388,Z1388⟩,⟨(R u112 Z2279 112),(R Z5704 u117 117),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3321,Z6713,Z3321,Z3321⟩⟩,⟨⟨Z657,(R (R Z4531 u38 38) u102 102),Z7708,Z657⟩,⟨(R u1 Z1668 1),Z5271,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),Z5856,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,Z6809,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,Z6955,(R u65 Z29 65)⟩,⟨(R u20 Z926 20),(R (R Z4804 u76 76) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1862,(R (R Z5512 u93 93) u107 107),Z1862,Z1862⟩,⟨Z2839,Z6216,Z2839,Z2839⟩⟩,⟨⟨Z287,(R Z4030 u76 76),Z7154,Z287⟩,⟨(R u7 Z1139 7),Z4925,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5611,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z6542 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,(R Z4372 u93 93),(R (R Z7529 u28 28) u116 116),Z484⟩,⟨(R Z1469 u30 30),Z5045,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2321,(R (R Z5727 u38 38) u102 102),Z2321,Z2321⟩,⟨Z3372,Z6739,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z692 80),Z4584,(R Z7753 u28 28),(R u80 Z692 80)⟩,⟨(R Z1734 u38 38),(R Z5309 u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2584 u58 58),Z6000,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3593,Z6830,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,Z7037,(R u1 Z45 1)⟩,⟨(R u20 Z986 20),(R Z4828 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6292,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4080 u38 38) u102 102),Z7218,(R u71 Z324 71)⟩,⟨Z1235,(R Z4967 u93 93),Z1235,Z1235⟩,⟨Z2171,(R (R Z5653 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6592,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z531,(R Z4402 u93 93),(R Z7591 u28 28),Z531⟩,⟨Z1568,(R Z5223 u93 93),Z1568,Z1568⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z5756 u107 107),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3422,Z6758,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),Z4644,Z7809,(R u71 Z746 71)⟩,⟨(R Z1764 u102 102),Z5435,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2635,Z6040,Z2635,Z2635⟩,⟨Z3635,(R Z6854 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,Z7090,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),(R Z6411 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4200 u93 93),Z7309,(R u71 Z364 71)⟩,⟨Z1359,Z4992,Z1359,Z1359⟩,⟨Z2214,(R Z5675 u107 107),Z2214,Z2214⟩,⟨Z3211,Z6652,Z3211,Z3211⟩⟩,⟨⟨Z602,Z4464,Z7623,Z602⟩,⟨Z1606,Z5250,Z1606,Z1606⟩,⟨(R Z2453 u107 107),(R (R Z5792 u107 107) u117 117),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3452,Z6776,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z825 1),(R Z4715 u117 117),(R Z7846 u116 116),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),(R (R Z5458 u38 38) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2669,Z6090,Z2669,Z2669⟩,⟨Z3689,Z6871,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3752,Z6896,(R u1 Z17 1)⟩,⟨(R u26 Z882 26),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1837,Z5487,Z1837,Z1837⟩,⟨Z2745,Z6168,Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4004 u76 76),(R Z7126 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z4877 u76 76),Z1118,Z1118⟩,⟨(R u120 (R u112 Z2076 112) 120),Z5593,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u57 Z3022 57),(R Z6488 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4322,Z7497,(R u65 Z428 65)⟩,⟨Z1392,Z5019,Z1392,Z1392⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5711 u38 38) u102 102),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3326,Z6718,Z3326,Z3326⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R Z4539 u38 38) u102 102) u117 117),(R Z7734 u28 28),(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1694 65),(R Z5279 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z5956,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,Z6813,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,Z6962,(R u65 Z33 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4812 u76 76),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1868 u116 116),(R Z5519 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2851,Z6240,Z2851,Z2851⟩⟩,⟨⟨(R Z296 u102 102),(R Z4046 u76 76),(R Z7168 u116 116),(R Z296 u102 102)⟩,⟨(R u7 Z1146 7),(R Z4933 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z5617 u107 107),Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6554 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4379 u38 38) u93 93) u102 102),(R Z7550 u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R Z5052 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2342,(R (R Z5738 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3378,Z6743,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R Z4600 u107 107),(R (R Z7761 u28 28) u116 116),(R u7 Z716 7)⟩,⟨Z1740,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1740,Z1740⟩,⟨(R Z2607 u116 116),Z6010,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3608,(R Z6839 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,Z7042,(R u65 Z65 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4833 u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),(R Z6362 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4087 u107 107),Z7223,(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z4971 u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2183,(R (R Z5658 u38 38) u102 102),Z2183,Z2183⟩,⟨(R u62 Z3191 62),Z6610,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4408 u93 93) u117 117),(R (R Z7595 u28 28) u116 116),(R (R Z544 u76 76) u107 107)⟩,⟨Z1577,(R Z5230 u93 93),Z1577,Z1577⟩,⟨Z2413,Z5762,Z2413,Z2413⟩,⟨Z3428,(R Z6762 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z787 80),Z4648,(R Z7815 u116 116),(R u80 Z787 80)⟩,⟨Z1782,Z5441,Z1782,Z1782⟩,⟨Z2655,Z6056,Z2655,Z2655⟩,⟨Z3644,Z6858,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,Z7095,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R (R (R Z4855 u38 38) u76 76) u102 102) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R (R Z5562 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6424,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4210 u38 38) u102 102),Z7325,(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1365 u28 28),(R Z4998 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2246,Z5681,Z2246,Z2246⟩,⟨(R Z3232 u64 64),(R Z6668 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z620,(R Z4478 u107 107),Z7636,Z620⟩,⟨(R u80 Z1635 80),Z5256,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u112 Z2485 112),(R (R Z5803 u107 107) u117 117),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3500,Z6795,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z843 65),Z4732,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R (R Z5463 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u20 Z2676 20),Z6098,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3703,(R Z6876 u116 116),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,Z6900,(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4778 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1846,Z5498,Z1846,Z1846⟩,⟨(R u62 Z2790 62),Z6188,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4010 u76 76),(R Z7133 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R (R Z4890 u76 76) u117 117),Z1124,Z1124⟩,⟨(R u57 Z2093 57),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3032 57),Z6508,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,Z4332,(R Z7512 u28 28),Z440⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5025 u107 107) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2304,(R (R Z5716 u38 38) u102 102),Z2304,Z2304⟩,⟨Z3337,Z6725,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4548 u38 38) u102 102),(R Z7740 u28 28),(R u80 Z680 80)⟩,⟨(R u65 Z1701 65),(R Z5288 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2561,Z5976,Z2561,Z2561⟩,⟨Z3569,Z6817,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3809,(R Z6972 u28 28),(R u1 Z37 1)⟩,⟨(R u20 Z971 20),(R (R Z4816 u76 76) u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1885,(R (R Z5523 u93 93) u107 107),Z1885,Z1885⟩,⟨Z2868,(R Z6256 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z305 7),Z4064,Z7179,(R u7 Z305 7)⟩,⟨(R u20 Z1193 20),(R (R Z4955 u38 38) u102 102),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2151,Z5626,Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6562 u28 28) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z494,(R (R Z4387 u93 93) u107 107),Z7569,Z494⟩,⟨Z1553,Z5209,Z1553,Z1553⟩,⟨Z2347,(R (R (R Z5743 u38 38) u102 102) u117 117),Z2347,Z2347⟩,⟨Z3385,Z6748,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R Z4614 u107 107),(R Z7792 u116 116),(R u7 Z723 7)⟩,⟨Z1753,(R Z5425 u93 93),Z1753,Z1753⟩,⟨(R Z2612 u116 116),Z6020,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3613,(R Z6843 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,Z7054,(R u65 Z69 65)⟩,⟨Z1038,(R (R (R Z4838 u38 38) u76 76) u102 102),Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z5543 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),Z6380,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4100,Z7244,(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z4978 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2188,(R Z5663 u107 107),Z2188,Z2188⟩,⟨(R u126 Z3199 126),Z6628,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z555,(R Z4419 u93 93),Z7605,Z555⟩,⟨Z1586,Z5235,Z1586,Z1586⟩,⟨Z2427,(R Z5775 u117 117),Z2427,Z2427⟩,⟨Z3437,Z6767,Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),Z4688,Z7824,(R u112 (R u80 Z799 80) 112)⟩,⟨Z1790,Z5446,Z1790,Z1790⟩,⟨Z2659,Z6066,Z2659,Z2659⟩,⟨Z3651,Z6863,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z159,(R Z3939 u107 107),Z7099,Z159⟩,⟨Z1088,(R Z4860 u76 76),Z1088,Z1088⟩,⟨Z2024,(R Z5576 u93 93),Z2024,Z2024⟩,⟨(R u121 Z2959 121),(R Z6444 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4216,(R Z7355 u28 28),(R u1 Z389 1)⟩,⟨Z1373,(R (R (R Z5003 u38 38) u102 102) u107 107),Z1373,Z1373⟩,⟨Z2256,Z5686,Z2256,Z2256⟩,⟨Z3256,(R Z6684 u116 116),Z3256,Z3256⟩⟩,⟨⟨Z632,Z4494,(R (R Z7650 u28 28) u116 116),Z632⟩,⟨Z1643,(R (R Z5260 u38 38) u102 102),Z1643,Z1643⟩,⟨(R u112 (R u80 Z2493 80) 112),(R (R Z5813 u107 107) u117 117),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3509,Z6799,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z851 65),(R Z4738 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z5468,Z1825,Z1825⟩,⟨(R u20 Z2686 20),Z6114,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3712,(R Z6883 u116 116),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,Z6906,(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R Z4800 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1853,Z5508,Z1853,Z1853⟩,⟨Z2825,Z6200,Z2825,Z2825⟩⟩,⟨⟨Z268,(R Z4019 u76 76),Z7145,Z268⟩,⟨Z1128,(R (R Z4900 u76 76) u117 117),Z1128,Z1128⟩,⟨(R u57 Z2102 57),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),(R Z6528 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4352,Z7518,(R u26 Z456 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5031,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2313,(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),Z2313,Z2313⟩,⟨Z3352,Z6735,Z3352,Z3352⟩⟩,⟨⟨Z686,(R Z4556 u107 107),(R Z7749 u28 28),Z686⟩,⟨Z1715,(R Z5303 u117 117),Z1715,Z1715⟩,⟨Z2576,(R Z5990 u28 28),Z2576,Z2576⟩,⟨Z3575,Z6822,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R Z6992 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z977 20),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1895 u38 38),(R (R Z5528 u93 93) u117 117),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u120 Z2914 120),Z6272,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4072,Z7203,(R u71 Z318 71)⟩,⟨(R u120 Z1223 120),Z4961,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2160 u58 58),(R Z5639 u117 117),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6576,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z514,(R Z4392 u93 93),(R Z7586 u116 116),Z514⟩,⟨Z1557,(R Z5213 u107 107),Z1557,Z1557⟩,⟨(R u62 Z2367 62),(R (R (R Z5749 u38 38) u102 102) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3412,Z6753,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4628,(R Z7801 u116 116),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1760 u102 102),(R Z5430 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2623,Z6030,Z2623,Z2623⟩,⟨Z3619,(R Z6847 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3873,(R Z7085 u28 28),Z88⟩,⟨Z1047,(R Z4843 u76 76),Z1047,Z1047⟩,⟨(R u7 Z1996 7),(R Z5549 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z6400,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4119,(R (R Z7255 u28 28) u116 116),(R u7 Z344 7)⟩,⟨Z1341,Z4985,Z1341,Z1341⟩,⟨Z2207,Z5670,Z2207,Z2207⟩,⟨(R u126 Z3207 126),Z6638,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z570 u28 28),Z4448,Z7613,(R Z570 u28 28)⟩,⟨(R (R Z1601 u87 87) u93 93),Z5245,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u112 Z2435 112),(R Z5785 u117 117),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3446,Z6771,Z3446,Z3446⟩⟩,⟨⟨Z811,Z4704,(R Z7830 u116 116),Z811⟩,⟨(R Z1813 u107 107),Z5453,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2663 u116 116),Z6078,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3665,(R Z6867 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3976 u76 76),Z7103,(R Z189 u76 76)⟩,⟨Z1105,(R Z4866 u76 76),Z1105,Z1105⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R Z5582 u93 93) u117 117),(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u121 Z2963 121),(R Z6456 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4224,Z7379,(R u1 Z404 1)⟩,⟨Z1379,(R (R (R Z5008 u38 38) u102 102) u117 117),Z1379,Z1379⟩,⟨(R Z2264 u48 48),(R Z5698 u117 117),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3260 u128 128),Z6700,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4516 u38 38) u102 102),(R Z7693 u28 28),(R Z649 u93 93)⟩,⟨(R Z1654 u128 128),(R (R Z5266 u38 38) u102 102),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2507,(R Z5828 u117 117),Z2507,Z2507⟩,⟨Z3522,(R Z6804 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z859,(R (R Z4742 u76 76) u107 107),Z859,Z859⟩,⟨Z1829,(R Z5473 u107 107),Z1829,Z1829⟩,⟨Z2729,Z6128,Z2729,Z2729⟩,⟨Z3725,Z6888,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,Z6893,(R u1 Z7 1)⟩,⟨(R u20 Z877 20),(R Z4749 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1834,(R Z5480 u107 107),Z1834,Z1834⟩,⟨Z2740,Z6148,Z2740,Z2740⟩⟩,⟨⟨Z194,(R (R Z3995 u76 76) u93 93),Z7119,Z194⟩,⟨Z1113,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1113,Z1113⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z5589 u107 107),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 Z3019 57),Z6476,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4248,(R Z7491 u28 28),(R u65 Z422 65)⟩,⟨Z1389,Z5015,Z1389,Z1389⟩,⟨(R u112 Z2280 112),Z5707,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3322,Z6714,Z3322,Z3322⟩⟩,⟨⟨Z661,(R (R Z4532 u38 38) u102 102),Z7714,Z661⟩,⟨(R u1 Z1672 1),(R Z5273 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z5858 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,Z6810,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,Z6959,(R u65 Z30 65)⟩,⟨Z943,(R Z4805 u76 76),Z943,Z943⟩,⟨(R Z1865 u116 116),(R Z5513 u93 93),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2842,Z6224,Z2842,Z2842⟩⟩,⟨⟨Z290,(R Z4032 u76 76),Z7155,Z290⟩,⟨(R u7 Z1141 7),(R (R Z4926 u38 38) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z5613 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R Z6548 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4374 u93 93),(R Z7530 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1470 u30 30),Z5046,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2332,(R (R (R Z5728 u38 38) u102 102) u117 117),Z2332,Z2332⟩,⟨Z3373,Z6740,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z693 80),Z4587,(R (R Z7757 u28 28) u116 116),(R u80 Z693 80)⟩,⟨(R Z1735 u38 38),Z5312,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2585 u58 58),Z6002,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3594,Z6832,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,Z7039,(R u65 Z62 65)⟩,⟨(R u20 Z989 20),(R (R Z4829 u76 76) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R (R Z5534 u38 38) u93 93) u102 102),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6352,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4082,Z7219,(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2173,(R (R (R Z5654 u38 38) u102 102) u107 107),Z2173,Z2173⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6596 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4404 u93 93),(R Z7592 u28 28),(R Z540 u76 76)⟩,⟨Z1569,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1569,Z1569⟩,⟨(R u126 (R u112 Z2390 112) 126),(R (R Z5757 u107 107) u117 117),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3424,Z6759,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),Z4645,(R Z7810 u116 116),(R u71 Z748 71)⟩,⟨Z1765,Z5437,Z1765,Z1765⟩,⟨Z2637,Z6048,Z2637,Z2637⟩,⟨Z3637,Z6855,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,Z7091,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z4851 u38 38) u76 76) u102 102),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2013 71),(R (R Z5558 u93 93) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),(R Z6412 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4204,Z7320,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1360,(R Z4993 u107 107),Z1360,Z1360⟩,⟨Z2242,(R (R Z5676 u107 107) u117 117),Z2242,Z2242⟩,⟨Z3229,Z6656,Z3229,Z3229⟩⟩,⟨⟨Z605,(R (R Z4470 u38 38) u102 102),(R Z7628 u116 116),Z605⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5252,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u112 Z2481 112),(R Z5794 u107 107),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3454,(R Z6777 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z828 1),(R Z4716 u117 117),(R Z7849 u116 116),(R u1 Z828 1)⟩,⟨Z1818,(R (R Z5459 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u20 Z2670 20),Z6092,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3690,(R Z6872 u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3753,Z6897,(R u1 Z18 1)⟩,⟨(R u26 Z884 26),(R Z4774 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1838,Z5494,Z1838,Z1838⟩,⟨Z2772,Z6172,Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4006 u38 38) u76 76) u102 102),(R Z7129 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z4879 u76 76) u117 117),Z1119,Z1119⟩,⟨Z2083,Z5596,Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z6492,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4324,(R Z7499 u116 116),(R u65 Z430 65)⟩,⟨Z1393,(R Z5021 u107 107),Z1393,Z1393⟩,⟨Z2295,(R (R Z5712 u38 38) u102 102),Z2295,Z2295⟩,⟨Z3327,Z6719,Z3327,Z3327⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4540 u38 38) u102 102) u117 117),(R Z7735 u28 28),(R Z677 u30 30)⟩,⟨(R u65 Z1695 65),(R Z5283 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z5960,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,Z6814,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,Z6964,(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R (R Z4813 u76 76) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1869 u116 116),(R Z5520 u93 93),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 Z2856 120),Z6244,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4048 u76 76),(R Z7170 u116 116),(R Z297 u102 102)⟩,⟨(R u7 Z1148 7),(R Z4952 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,(R Z5619 u107 107),Z2140,Z2140⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6556 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7559 u116 116),(R Z491 u90 90)⟩,⟨(R u126 Z1542 126),(R Z5053 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2344,(R (R (R Z5739 u38 38) u102 102) u117 117),Z2344,Z2344⟩,⟨Z3380,Z6744,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R Z4602 u107 107),(R (R Z7764 u28 28) u116 116),(R u7 Z719 7)⟩,⟨Z1741,(R Z5421 u93 93),Z1741,Z1741⟩,⟨(R Z2608 u116 116),Z6012,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3609,(R Z6840 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R Z7043 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z4834 u76 76) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z6364 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4088 u107 107),(R Z7225 u116 116),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1248 57),(R Z4973 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2185,Z2185⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6614,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4415 u93 93),(R Z7596 u28 28),(R Z545 u107 107)⟩,⟨Z1578,(R (R Z5231 u93 93) u117 117),Z1578,Z1578⟩,⟨Z2415,Z5763,Z2415,Z2415⟩,⟨Z3430,Z6763,Z3430,Z3430⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),Z4676,(R Z7821 u116 116),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1787,(R (R Z5443 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2656,Z6060,Z2656,Z2656⟩,⟨Z3645,Z6859,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z7096,Z141⟩,⟨Z1080,(R (R (R Z4857 u38 38) u76 76) u102 102),Z1080,Z1080⟩,⟨(R u71 Z2021 71),(R Z5565 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6428,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4211 u38 38) u102 102),Z7326,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1368,Z5000,Z1368,Z1368⟩,⟨Z2250,Z5682,Z2250,Z2250⟩,⟨(R Z3233 u64 64),Z6672,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z621,(R Z4480 u107 107),Z7637,Z621⟩,⟨Z1637,Z5257,Z1637,Z1637⟩,⟨(R u112 (R u80 Z2487 80) 112),(R Z5806 u107 107),(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3501,(R Z6796 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z845 65),(R Z4734 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5464 u107 107),Z1822,Z1822⟩,⟨Z2680,Z6100,Z2680,Z2680⟩,⟨Z3707,Z6878,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z6903,(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4780 u76 76) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1848,(R Z5499 u117 117),Z1848,Z1848⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6192,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4012 u76 76),(R Z7134 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R Z4893 u76 76),Z1125,Z1125⟩,⟨(R u57 Z2095 57),(R (R Z5600 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z6512,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4334 u107 107),Z7513,(R u26 Z446 26)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5027 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2306,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2306,Z2306⟩,⟨Z3339,Z6728,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4552 u38 38) u102 102),(R Z7741 u28 28),(R u80 Z681 80)⟩,⟨(R u65 Z1703 65),Z5298,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,Z5980,Z2563,Z2563⟩,⟨Z3570,Z6818,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z6976,(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R (R (R Z4817 u76 76) u93 93) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1888,(R Z5524 u93 93),Z1888,Z1888⟩,⟨(R (R Z2877 u87 87) u117 117),Z6260,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4067 u93 93),Z7185,(R u7 Z306 7)⟩,⟨(R u20 Z1194 20),Z4956,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2154,Z5627,Z2154,Z2154⟩,⟨(R Z3120 u128 128),(R (R Z6564 u28 28) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z497,(R (R Z4388 u93 93) u107 107),(R Z7578 u28 28),Z497⟩,⟨Z1554,Z5210,Z1554,Z1554⟩,⟨Z2348,(R (R Z5745 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3386,Z6750,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R Z4616 u107 107),Z7798,(R u7 Z725 7)⟩,⟨Z1754,(R Z5426 u93 93),Z1754,Z1754⟩,⟨Z2613,(R Z6022 u116 116),Z2613,Z2613⟩,⟨Z3614,(R Z6844 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,Z7055,(R u65 Z70 65)⟩,⟨Z1041,(R Z4839 u76 76),Z1041,Z1041⟩,⟨(R u7 Z1992 7),(R Z5545 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),Z6384,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4104,(R Z7250 u28 28),(R u7 Z338 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z4980 u38 38) u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2194,Z5664,Z2194,Z2194⟩,⟨(R u126 Z3204 126),Z6632,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z561,(R Z4420 u93 93),Z7607,Z561⟩,⟨Z1589,(R (R Z5236 u38 38) u102 102),Z1589,Z1589⟩,⟨(R u112 Z2429 112),Z5777,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3441,Z6768,Z3441,Z3441⟩⟩,⟨⟨(R u112 (R u80 Z800 80) 112),Z4692,(R Z7825 u116 116),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1791,Z5448,Z1791,Z1791⟩,⟨(R Z2660 u116 116),Z6068,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3656,Z6864,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3966,Z7100,(R u20 Z161 20)⟩,⟨(R Z1098 u30 30),(R Z4862 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,(R (R Z5577 u93 93) u117 117),Z2030,Z2030⟩,⟨(R u121 Z2960 121),Z6446,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4219 u107 107),Z7367,(R u1 Z392 1)⟩,⟨Z1375,(R (R Z5004 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2257,Z5693,Z2257,Z2257⟩,⟨Z3257,Z6688,Z3257,Z3257⟩⟩,⟨⟨Z638,Z4506,(R Z7671 u116 116),Z638⟩,⟨(R u80 Z1644 80),(R (R Z5262 u38 38) u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u112 (R u80 Z2495 80) 112),Z5823,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3512,Z6800,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z853 65),(R Z4739 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R Z5469 u117 117),Z1826,Z1826⟩,⟨(R Z2687 u56 56),Z6116,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3713,Z6884,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,Z6919,(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4801 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1855,(R Z5509 u93 93),Z1855,Z1855⟩,⟨Z2836,Z6204,Z2836,Z2836⟩⟩,⟨⟨(R Z269 u38 38),(R Z4020 u76 76),Z7148,(R Z269 u38 38)⟩,⟨(R u7 Z1132 7),(R Z4903 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2105,(R (R Z5606 u38 38) u102 102),Z2105,Z2105⟩,⟨(R u121 Z3048 121),Z6532,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4354 u117 117),(R Z7520 u116 116),(R u26 Z459 26)⟩,⟨Z1458,(R Z5032 u117 117),Z1458,Z1458⟩,⟨Z2318,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2318,Z2318⟩,⟨Z3353,Z6736,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z689 80),Z4559,(R Z7750 u28 28),(R u80 Z689 80)⟩,⟨Z1720,Z5305,Z1720,Z1720⟩,⟨Z2579,(R Z5992 u28 28),Z2579,Z2579⟩,⟨Z3579,Z6823,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R (R Z6999 u28 28) u116 116),(R u1 Z42 1)⟩,⟨(R u20 Z980 20),(R (R Z4825 u76 76) u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1897,(R Z5530 u93 93),Z1897,Z1897⟩,⟨(R u120 Z2920 120),Z6276,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4074,Z7204,(R u71 Z319 71)⟩,⟨(R u120 Z1224 120),Z4964,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2161 u58 58),Z5642,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6580,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z515,(R Z4397 u93 93),(R Z7588 u28 28),Z515⟩,⟨Z1560,Z5214,Z1560,Z1560⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z5752 u38 38) u102 102),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3413,(R Z6754 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4630,Z7803,(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1761 u102 102),Z5431,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2629,Z6032,Z2629,Z2629⟩,⟨Z3620,Z6849,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,Z7087,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z4847 u76 76),Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z5550 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6404,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z4196,Z7262,(R u71 Z361 71)⟩,⟨Z1352,(R Z4987 u117 117),Z1352,Z1352⟩,⟨Z2209,Z5671,Z2209,Z2209⟩,⟨(R u126 Z3208 126),Z6644,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4452,Z7614,(R (R Z571 u16 16) u28 28)⟩,⟨(R (R Z1603 u87 87) u93 93),(R (R Z5247 u38 38) u102 102),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R u112 Z2437 112),Z5788,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3447,Z6773,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z814 1),Z4706,(R Z7832 u116 116),(R u1 Z814 1)⟩,⟨Z1814,(R (R Z5454 u38 38) u102 102),Z1814,Z1814⟩,⟨(R Z2664 u116 116),Z6080,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3666,Z6868,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3983 u76 76),(R Z7105 u116 116),(R Z190 u84 84)⟩,⟨Z1106,(R Z4867 u76 76),Z1106,Z1106⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5583 u93 93) u117 117),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z2964 121),Z6460,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4230,(R Z7390 u116 116),(R u1 Z405 1)⟩,⟨Z1381,(R (R Z5010 u38 38) u102 102),Z1381,Z1381⟩,⟨Z2266,Z5700,Z2266,Z2266⟩,⟨(R Z3261 u128 128),(R Z6704 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4518 u38 38) u102 102) u107 107),(R (R Z7695 u28 28) u116 116),(R Z650 u93 93)⟩,⟨Z1659,(R (R Z5267 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z5831,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z6806,Z3524,Z3524⟩⟩,⟨⟨Z864,(R Z4743 u76 76),Z864,Z864⟩,⟨Z1830,(R Z5475 u107 107),Z1830,Z1830⟩,⟨Z2731,(R Z6130 u28 28),Z2731,Z2731⟩,⟨Z3729,Z6889,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z6894,(R u1 Z15 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4750 u76 76),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1835,Z5482,Z1835,Z1835⟩,⟨Z2741,Z6152,Z2741,Z2741⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3996 u76 76) u93 93),Z7121,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z4874 u76 76) u107 107),Z1114,Z1114⟩,⟨(R u112 Z2074 112),Z5590,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3020 57),Z6480,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4251,Z7494,(R u65 Z424 65)⟩,⟨Z1390,Z5016,Z1390,Z1390⟩,⟨Z2282,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2282,Z2282⟩,⟨Z3323,Z6715,Z3323,Z3323⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4535 u38 38) u102 102),(R Z7716 u116 116),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1689 65),Z5275,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z5859 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,Z6811,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z6960,(R u65 Z31 65)⟩,⟨Z958,(R (R Z4809 u76 76) u117 117),Z958,Z958⟩,⟨Z1866,(R Z5515 u93 93),Z1866,Z1866⟩,⟨(R Z2848 u56 56),(R Z6228 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z294,(R (R Z4035 u76 76) u117 117),(R Z7156 u116 116),Z294⟩,⟨(R u7 Z1143 7),Z4927,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5615,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6550 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4375 u93 93),(R Z7544 u116 116),(R Z488 u76 76)⟩,⟨(R Z1471 u30 30),(R Z5047 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2334,(R (R Z5730 u38 38) u102 102),Z2334,Z2334⟩,⟨Z3375,Z6741,Z3375,Z3375⟩⟩,⟨⟨Z703,(R Z4590 u107 107),(R Z7759 u28 28),Z703⟩,⟨Z1736,(R Z5418 u93 93),Z1736,Z1736⟩,⟨(R Z2586 u58 58),Z6004,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3595,Z6835,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z7040,(R u65 Z63 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z4830 u76 76),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R Z1923 u117 117),(R (R (R Z5536 u38 38) u93 93) u102 102),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6356,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4083,Z7220,(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4969 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2177,(R (R Z5655 u38 38) u102 102),Z2177,Z2177⟩,⟨(R u62 Z3181 62),Z6600,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4406 u93 93) u117 117),(R Z7593 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1571,(R Z5227 u93 93),Z1571,Z1571⟩,⟨(R u126 Z2393 126),(R Z5759 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,Z6760,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),Z4646,Z7812,(R u71 Z749 71)⟩,⟨Z1773,Z5438,Z1773,Z1773⟩,⟨Z2651,Z6052,Z2651,Z2651⟩,⟨Z3641,Z6856,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,Z7092,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R (R Z4853 u38 38) u76 76) u102 102),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5560 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6416,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4206,(R Z7322 u28 28),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),Z4994,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,(R Z5678 u107 107),Z2244,Z2244⟩,⟨Z3230,Z6660,Z3230,Z3230⟩⟩,⟨⟨Z609,(R (R Z4472 u38 38) u102 102),(R Z7633 u28 28),Z609⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5253,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u112 Z2482 112),(R Z5795 u107 107),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,Z6793,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z830 1),(R Z4718 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1819,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1819,Z1819⟩,⟨Z2674,(R Z6094 u116 116),Z2674,Z2674⟩,⟨Z3691,Z6874,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,Z6898,(R u65 Z19 65)⟩,⟨Z897,(R (R Z4775 u76 76) u107 107),Z897,Z897⟩,⟨Z1842,(R Z5495 u117 117),Z1842,Z1842⟩,⟨(R u62 Z2777 62),Z6180,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4007 u38 38) u76 76) u102 102),(R Z7130 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z4882 u76 76),Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z5597,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),(R Z6496 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4328 u38 38) u102 102),Z7501,(R u65 Z431 65)⟩,⟨Z1427,(R Z5023 u107 107),Z1427,Z1427⟩,⟨Z2297,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2297,Z2297⟩,⟨Z3328,Z6720,Z3328,Z3328⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4545 u38 38) u102 102),(R Z7736 u28 28),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1698 65),Z5286,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),Z5964,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3566,Z6815,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3805,Z6965,Z35⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z4814 u76 76) u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1870 u116 116),(R (R (R Z5521 u38 38) u93 93) u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2857 120),Z6248,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4055,Z7175,(R Z298 u102 102)⟩,⟨(R u7 Z1149 7),Z4953,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2147,(R (R Z5621 u107 107) u117 117),Z2147,Z2147⟩,⟨Z3107,(R Z6558 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4383 u93 93),Z7567,(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),Z5056,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2345,(R (R Z5741 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3382,Z6745,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z4603 u107 107),(R (R Z7766 u28 28) u116 116),(R u7 Z720 7)⟩,⟨Z1746,(R (R Z5422 u93 93) u107 107),Z1746,Z1746⟩,⟨(R Z2610 u116 116),Z6014,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3610,(R Z6841 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,Z7044,(R u65 Z67 65)⟩,⟨Z1030,(R Z4836 u76 76),Z1030,Z1030⟩,⟨(R u7 Z1986 7),(R (R (R Z5541 u38 38) u93 93) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6368,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4091,Z7227,Z334⟩,⟨(R u121 Z1276 121),(R (R Z4975 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,(R (R Z5661 u38 38) u102 102),Z2186,Z2186⟩,⟨(R u126 Z3197 126),Z6620,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z548,(R Z4416 u93 93),Z7598,Z548⟩,⟨Z1579,(R Z5233 u93 93),Z1579,Z1579⟩,⟨(R Z2423 u48 48),(R Z5764 u117 117),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3433,Z6765,Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u80 Z794 80) 112),(R Z4679 u117 117),Z7822,(R u112 (R u80 Z794 80) 112)⟩,⟨Z1788,Z5444,Z1788,Z1788⟩,⟨Z2657,(R Z6062 u28 28),Z2657,Z2657⟩,⟨Z3647,Z6860,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3883,(R Z7097 u28 28),(R u20 Z155 20)⟩,⟨Z1082,(R (R (R Z4858 u38 38) u76 76) u102 102),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z5572 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6432,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4212 u38 38) u102 102),Z7328,(R u71 Z370 71)⟩,⟨Z1369,Z5001,Z1369,Z1369⟩,⟨Z2251,(R Z5683 u117 117),Z2251,Z2251⟩,⟨(R Z3234 u64 64),Z6680,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z623,Z4484,Z7639,Z623⟩,⟨(R u80 Z1638 80),(R (R Z5258 u38 38) u102 102),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u112 (R u80 Z2489 80) 112),(R (R Z5807 u107 107) u117 117),(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3503,Z6797,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z847 65),(R Z4736 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z5465,Z1823,Z1823⟩,⟨(R u20 Z2681 20),Z6104,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3708,(R Z6879 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,Z6904,(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z4782 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1849,Z5502,Z1849,Z1849⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6194 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z247,(R (R Z4014 u76 76) u107 107),(R (R Z7135 u28 28) u116 116),Z247⟩,⟨Z1126,(R (R Z4894 u76 76) u117 117),Z1126,Z1126⟩,⟨(R u57 Z2097 57),(R (R Z5602 u38 38) u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),Z6516,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4336 u107 107),Z7515,(R u26 Z452 26)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5028 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2308,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2308,Z2308⟩,⟨Z3341,Z6731,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z682 80),(R Z4554 u107 107),(R Z7743 u28 28),(R u80 Z682 80)⟩,⟨(R u65 Z1704 65),Z5301,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2566,Z5984,Z2566,Z2566⟩,⟨Z3572,(R Z6819 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,Z6978,(R u1 Z39 1)⟩,⟨(R u20 Z974 20),(R (R Z4818 u76 76) u93 93),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1893 u38 38),(R Z5526 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2907 120),Z6264,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4068 u93 93),(R Z7186 u116 116),(R u7 Z315 7)⟩,⟨(R u20 Z1199 20),(R Z4957 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2157 u58 58),Z5631,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6568 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z500,(R Z4390 u93 93),Z7581,Z500⟩,⟨Z1555,(R (R Z5211 u38 38) u102 102),Z1555,Z1555⟩,⟨(R u62 Z2354 62),(R (R Z5746 u38 38) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,Z6751,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4619 u107 107),Z7799,(R u80 (R u71 Z733 71) 80)⟩,⟨Z1758,(R (R Z5427 u93 93) u117 117),Z1758,Z1758⟩,⟨Z2619,(R Z6024 u116 116),Z2619,Z2619⟩,⟨Z3615,(R Z6845 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,Z7082,(R u65 Z71 65)⟩,⟨Z1044,(R (R Z4840 u76 76) u107 107),Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R Z5546 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z6392,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4107 u117 117),(R Z7252 u28 28),(R u7 Z340 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z4981,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2196,Z5666,Z2196,Z2196⟩,⟨(R u126 Z3205 126),Z6634,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R Z4428 u38 38) u102 102),Z7608,(R (R Z567 u16 16) u28 28)⟩,⟨Z1598,Z5241,Z1598,Z1598⟩,⟨(R u112 Z2430 112),Z5778,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3443,(R Z6769 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u80 Z804 80) 112),(R Z4694 u117 117),Z7827,(R u112 (R u80 Z804 80) 112)⟩,⟨Z1794,Z5449,Z1794,Z1794⟩,⟨(R Z2661 u116 116),Z6074,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3658,Z6865,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z163,(R Z3974 u76 76),Z7101,Z163⟩,⟨(R Z1101 u30 30),(R Z4863 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5579 u93 93),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z2961 121),Z6448,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4220 u107 107),Z7372,(R u1 Z396 1)⟩,⟨Z1376,(R (R Z5006 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2258,Z5696,Z2258,Z2258⟩,⟨(R Z3258 u128 128),Z6692,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z646 u93 93),Z4508,(R Z7683 u116 116),(R Z646 u93 93)⟩,⟨(R u80 Z1646 80),(R (R Z5263 u38 38) u102 102),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u112 (R u80 Z2498 80) 112),(R Z5824 u117 117),(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3519,Z6802,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4740 u38 38) u76 76) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z5471,Z1827,Z1827⟩,⟨Z2722,Z6120,Z2722,Z2722⟩,⟨Z3715,Z6885,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3782,(R Z6922 u28 28),(R u65 Z27 65)⟩,⟨Z917,(R (R (R Z4802 u38 38) u76 76) u102 102),Z917,Z917⟩,⟨Z1857,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1857,Z1857⟩,⟨Z2837,Z6208,Z2837,Z2837⟩⟩,⟨⟨(R Z270 u38 38),(R Z4027 u76 76),(R Z7150 u116 116),(R Z270 u38 38)⟩,⟨(R u7 Z1135 7),Z4922,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z5608 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),(R Z6536 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z462,(R Z4356 u117 117),(R Z7522 u28 28),Z462⟩,⟨Z1459,Z5034,Z1459,Z1459⟩,⟨Z2319,(R (R (R Z5724 u38 38) u102 102) u107 107),Z2319,Z2319⟩,⟨Z3355,Z6737,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z690 80),Z4567,(R Z7751 u28 28),(R u80 Z690 80)⟩,⟨Z1726,Z5306,Z1726,Z1726⟩,⟨(R Z2581 u58 58),Z5996,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3589,Z6826,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,Z7018,(R u1 Z43 1)⟩,⟨(R u20 Z982 20),(R Z4826 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1919 u102 102),(R Z5531 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6284,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4076,(R Z7205 u28 28),(R u71 Z320 71)⟩,⟨(R u120 Z1228 120),Z4965,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2162 u58 58),(R Z5649 u117 117),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6584,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z517,(R Z4399 u93 93),(R Z7589 u28 28),Z517⟩,⟨Z1564,Z5216,Z1564,Z1564⟩,⟨(R u126 Z2380 126),(R Z5753 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z6755,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),Z4632,(R Z7806 u116 116),(R u71 Z742 71)⟩,⟨Z1762,(R (R Z5432 u38 38) u102 102),Z1762,Z1762⟩,⟨Z2632,Z6036,Z2632,Z2632⟩,⟨Z3632,Z6850,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,Z7088,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z4848 u76 76),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2007 71),(R (R Z5551 u93 93) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),Z6408,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4197 u93 93),(R Z7285 u116 116),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1353,Z4990,Z1353,Z1353⟩,⟨Z2210,(R Z5672 u107 107),Z2210,Z2210⟩,⟨(R u126 Z3209 126),(R Z6646 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4455 u117 117),(R Z7616 u116 116),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1604 u87 87),Z5248,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2441,(R Z5790 u107 107),Z2441,Z2441⟩,⟨Z3449,Z6774,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z817 1),Z4707,(R Z7835 u116 116),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R (R (R Z5455 u38 38) u102 102) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2665,Z6082,Z2665,Z2665⟩,⟨Z3668,Z6869,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z3984 u76 76),(R Z7108 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1107,(R (R Z4868 u76 76) u107 107),Z1107,Z1107⟩,⟨(R u112 Z2061 112),(R Z5586 u93 93),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6464,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4231,(R Z7393 u116 116),(R u65 Z415 65)⟩,⟨Z1384,(R (R Z5011 u38 38) u102 102),Z1384,Z1384⟩,⟨(R Z2267 u48 48),Z5701,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3263,Z6708,Z3263,Z3263⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4520 u38 38) u102 102) u107 107),(R Z7696 u28 28),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5268 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z5833 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,Z6807,Z3525,Z3525⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R Z4745 u76 76),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1831,(R Z5476 u107 107),Z1831,Z1831⟩,⟨Z2732,(R Z6132 u28 28),Z2732,Z2732⟩,⟨Z3732,Z6890,Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35380 ok35380)
