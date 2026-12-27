import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s34751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159246352395) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 16040714443) (lf 136354877866086) (lf 16040714443) (lf 16040714443)) (node (lf 1007715) (lf 828743704692031500) (lf 1007715) (lf 1007715))) (node (node (lf 95118293082253) (lf 954868683179196480) (lf 95118293082253) (lf 95118293082253)) (node (lf 909359) (lf 123151745351732) (lf 909359) (lf 909359)) (node (lf 66526963769417) (lf 138001460477974) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056413) (lf 7305649324896429572116) (lf 2056413) (lf 2056413))) (node (node (lf 46732801122309) (lf 864776894657544220) (lf 46732801122309) (lf 46732801122309)) (node (lf 12684992669) (lf 123157516910646) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212121) (lf 138002669437008) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178785) (lf 828753601236353050) (lf 3178785) (lf 3178785))) (node (node (lf 103914386137229) (lf 954863182198259752) (lf 103914386137229) (lf 103914386137229)) (node (lf 15503777987) (lf 8634103152771341254720) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394310) (lf 972852292208476168) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244369) (lf 909828290939273254) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 94560953106443) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 981879282807144492) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085556881) (lf 1103472077786349576) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 7453178237092054122508) (lf 2056419) (lf 2056419))) (node (node (lf 647199) (lf 15301640199) (lf 647199) (lf 647199)) (node (lf 368681) (lf 1035951066443415604) (lf 368681) (lf 368681)) (node (lf 50033349713947) (lf 1130522264061280282) (lf 50033349713947) (lf 50033349713947)) (node (lf 3187075) (lf 1044943975133790228) (lf 3187075) (lf 3187075))) (node (node (lf 12416458901) (lf 105563585773596) (lf 12416458901) (lf 12416458901)) (node (lf 105015575691422) (lf 125351037042746) (lf 105015575691422) (lf 105015575691422)) (node (lf 9445746397716005191840) (lf 1103496271203270726) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522861) (lf 7969903251635556663322) (lf 3522861) (lf 3522861))) (node (node (lf 10805829787) (lf 954868679756480552) (lf 10805829787) (lf 10805829787)) (node (lf 120410416455883) (lf 15435874376) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355992209000642732106) (lf 7969714090555602108424) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3490139) (lf 1044953871946547238) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122437) (lf 136348502523944) (lf 1122437) (lf 1122437)) (node (lf 1035927981531652230) (lf 9150593961442522431532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728707) (lf 134705744773128) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 855785093665898508) (lf 8121147447) (lf 8121147447))) (node (node (lf 139277) (lf 981870486713860124) (lf 139277) (lf 139277)) (node (lf 1387172460461588500) (lf 12214288438) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305051) (lf 1130494776941264932) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 972865486348091414) (lf 3293449) (lf 3293449))) (node (node (lf 50029859676187) (lf 9150566931048665137180) (lf 50029859676187) (lf 50029859676187)) (node (lf 1153027620096901280) (lf 14630469690) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15772442819) (lf 1103512764549021776) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 936849888300892192) (lf 3391803) (lf 3391803))) (node (node (lf 87046201075363972919820304) (lf 981901273039798312) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1495254455284244554) (lf 9150639015030982262860) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 7315693613) (lf 7969741112153366380552) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 1071971072872398928) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40134926016521) (lf 425991) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 116553870164020) (lf 1417261) (lf 1417261)) (node (lf 14564352199) (lf 1103496267310956556) (lf 14564352199) (lf 14564352199)) (node (lf 141303956185305) (lf 8781623033578455236620) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 855785096552530086) (lf 8633995060882726027318) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101321435) (lf 138001058676774) (lf 15101321435) (lf 15101321435)) (node (lf 3293461) (lf 936857579513495574) (lf 3293461) (lf 3293461))) (node (node (lf 15944730714125) (lf 981879282806915112) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867525) (lf 8265060184905422045248) (lf 14295867525) (lf 14295867525)) (node (lf 61029808136231) (lf 5903624711100845686792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 7674593222366639472676) (lf 3227975) (lf 3227975))) (node (node (lf 15101075617) (lf 819749693805723692) (lf 15101075617) (lf 15101075617)) (node (lf 5436465227) (lf 8486511200076538052698) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994831) (lf 7969885227341442498568) (lf 131407411994831) (lf 131407411994831)) (node (lf 3473785) (lf 1071984267414585406) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 155659) (lf 85770966990876) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 1026915279751823404) (lf 29140078370853) (lf 29140078370853)) (node (lf 8781650092566125297862) (lf 137999850315814) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811059) (lf 7674512144379207122956) (lf 811059) (lf 811059))) (node (node (lf 112710479093893) (lf 589835) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433767) (lf 1008918473160097844) (lf 1433767) (lf 1433767)) (node (lf 16711885013) (lf 138003205521430) (lf 16711885013) (lf 16711885013)) (node (lf 2105533) (lf 7674593213570546450452) (lf 2105533) (lf 2105533))) (node (node (lf 14295408787) (lf 981870486714007580) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244527) (lf 136351656640566) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345490649) (lf 138004682702958) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326241) (lf 855785094605422618) (lf 3326241) (lf 3326241))) (node (node (lf 8117414157133615890572) (lf 12214255656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453641) (lf 126456722931776) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835916005) (lf 6125012661583527231496) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391829) (lf 127555698212902) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 100059182333959) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 8265060173910305767468) (lf 30239724216359) (lf 30239724216359)) (node (lf 1008921229322190992) (lf 134702523547656) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859763) (lf 7010483400919983849484) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 15704580202) (lf 1433745) (lf 1433745)) (node (lf 335889) (lf 1117018059967332404) (lf 335889) (lf 335889)) (node (lf 12765696388194831515674) (lf 1130493677161185312) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260675) (lf 8191327227616722354196) (lf 3260675) (lf 3260675))) (node (node (lf 14564139157) (lf 1035913683047874588) (lf 14564139157) (lf 14564139157)) (node (lf 106115691421881) (lf 1026932871938015290) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 1103512763877933126) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 8781623041275036631066) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 1053947873035026472) (lf 14966579355) (lf 14966579355)) (node (lf 129207314784459) (lf 8634031101774372962380) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819)) (node (lf 3342687) (lf 127556101013566) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074183301) (lf 94561892663307) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 126455380754476) (lf 2751782921) (lf 2751782921)) (node (lf 1744981) (lf 666609718516678668) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 127555697999884) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957257) (lf 1053928081825529884) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 8265006136212335362102) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 1130512369127571492) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 101166210138134) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 8634085118581622439964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1663171) (lf 1117018059967332410) (lf 1663171) (lf 1663171)) (node (lf 13134604257418382426148) (lf 134706148212846) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244351) (lf 7305766425083811184672) (lf 3244351) (lf 3244351))) (node (node (lf 106113677910173) (lf 14227767336) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027432139) (lf 8486484175180238897236) (lf 14027432139) (lf 14027432139)) (node (lf 15906726061) (lf 909828288926007304) (lf 15906726061) (lf 15906726061)) (node (lf 3457387) (lf 130857454469230) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740205152083120300038) (lf 918834384642424843) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 59926403915789) (lf 105557948629044) (lf 59926403915789) (lf 59926403915789)) (node (lf 14967005383) (lf 137998641578004) (lf 14967005383) (lf 14967005383)) (node (lf 9445854497302812229816) (lf 936830091722407956) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403094675) (lf 1008892084880834588) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974287311014) (lf 8412670160794827784246) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967070927) (lf 1130517866820010022) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 972888576092618774) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635340) (lf 100059182432296) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 116561924341892) (lf 8412670166292385923136) (lf 116561924341892) (lf 116561924341892)) (node (lf 135805726957799) (lf 7305577260705321746440) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457353) (lf 891813892295540772) (lf 3457353) (lf 3457353))) (node (node (lf 3422855203) (lf 981879282806980652) (lf 3422855203) (lf 3422855203)) (node (lf 5302214727) (lf 125358956118106) (lf 5302214727) (lf 5302214727)) (node (lf 1076488969238724782) (lf 7969903241739952013320) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3219847) (lf 1044949476047454278) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 85765799510027) (lf 548883) (lf 548883)) (node (lf 55528894275589) (lf 864785691287486508) (lf 55528894275589) (lf 55528894275589)) (node (lf 53331750395977) (lf 1130480481410842632) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056437) (lf 8781316788803793485836) (lf 2056437) (lf 2056437))) (node (node (lf 918820095555379332) (lf 1008922873824018516) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452263) (lf 13690830900) (lf 16040452263) (lf 16040452263)) (node (lf 2040025) (lf 1130491477735243802) (lf 2040025) (lf 2040025)) (node (lf 1941693) (lf 972878684514615316) (lf 1941693) (lf 1941693))) (node (node (lf 14295408773) (lf 864776895194464284) (lf 14295408773) (lf 14295408773)) (node (lf 11732417495893667069982) (lf 1008911876090232890) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 141302345490593) (lf 936853183950094398) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309861) (lf 127555698114586) (lf 3309861) (lf 3309861))) (node (node (lf 4228128799) (lf 116553870164008) (lf 4228128799) (lf 4228128799)) (node (lf 1477229061188665352) (lf 13690830920) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 136355080093924) (lf 7969687068957837836296) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539285) (lf 7674737338654227218470) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 105562176487464) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 112161729380396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 1130512367248523272) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 7969714092754625363980) (lf 958565) (lf 958565))) (node (node (lf 1695879) (lf 774704900767809564) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 16643981364) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 891800695001890848) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 101165404733462) (lf 3482023) (lf 3482023))) (node (node (lf 14564139145) (lf 8412634117704157593628) (lf 14564139145) (lf 14564139145)) (node (lf 141300197744801) (lf 13690830906) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181492323) (lf 1130522267282505802) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 828753601639006240) (lf 3473717) (lf 3473717))) (node (node (lf 53328528793629) (lf 116553870278696) (lf 53328528793629) (lf 53328528793629)) (node (lf 981897982156300482) (lf 119860458373196) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 893035) (lf 7674584199774221926408) (lf 893035) (lf 893035)) (node (lf 3514795) (lf 127556637884486) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 11543085067) (lf 73735) (lf 73735)) (node (lf 15772016813) (lf 100060390408244) (lf 15772016813) (lf 15772016813)) (node (lf 1531287650886656020) (lf 137998104707084) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 2039929) (lf 7674737324360576057356) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 6715389547731715719196) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 954863182198407222) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 1130517866685792292) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 108863999754262) (lf 3211535) (lf 3211535))) (node (node (lf 86871888846994) (lf 125354795368476) (lf 86871888846994) (lf 86871888846994)) (node (lf 14161600707) (lf 16643981370) (lf 14161600707) (lf 14161600707)) (node (lf 15906709733) (lf 6124949611188743929864) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 1044943975939096608) (lf 3375425) (lf 3375425))) (node (node (lf 10805813393) (lf 14630469672) (lf 10805813393) (lf 10805813393)) (node (lf 14832771277) (lf 8634085149367948017748) (lf 14832771277) (lf 14832771277)) (node (lf 1957999) (lf 127555697967112) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 7969903271426765963326) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 112155286781963) (lf 221195) (lf 221195)) (node (lf 15906218149) (lf 1008911876090232884) (lf 15906218149) (lf 15906218149)) (node (lf 135254830153938) (lf 1130507970007253012) (lf 135254830153938) (lf 135254830153938)) (node (lf 1007707) (lf 7305604288900155785236) (lf 1007707) (lf 1007707))) (node (node (lf 14161240211) (lf 10469408796) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 116560447045686) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018385) (lf 1130534359494672422) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195163) (lf 999917870841004054) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397517) (lf 112155286732840) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358554316932) (lf 8265123235300205346880) (lf 125358554316932) (lf 125358554316932)) (node (lf 128108608413863) (lf 8191020976244990836744) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342667) (lf 7305766427282834440228) (lf 3342667) (lf 3342667))) (node (node (lf 1351843) (lf 1116987273641361452) (lf 1351843) (lf 1351843)) (node (lf 7449731143) (lf 8634103170363527299168) (lf 7449731143) (lf 7449731143)) (node (lf 909421) (lf 8781587002582412951560) (lf 909421) (lf 909421)) (node (lf 3441021) (lf 1044949476315889738) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 1053928081825431563) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 9150449846254446313516) (lf 125905692565637) (lf 125905692565637)) (node (lf 53331750363153) (lf 137997836271624) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056439) (lf 6051225687487578062860) (lf 2056439) (lf 2056439))) (node (node (lf 385041) (lf 14630469643) (lf 385041) (lf 385041)) (node (lf 4362461225) (lf 14227767348) (lf 4362461225) (lf 4362461225)) (node (lf 16711950553) (lf 1130507970409906202) (lf 16711950553) (lf 16711950553)) (node (lf 17249018049) (lf 7453376399873705295892) (lf 17249018049) (lf 17249018049))) (node (node (lf 1252030384766599174) (lf 8265006121918684200988) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105565935550638) (lf 1116998268757737530) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709622460577) (lf 1130525565012131902) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 1044939577489866778) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 126450682773544) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 1053965465221333064) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084363) (lf 828750301493461000) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359067) (lf 7969903258232626429990) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 123154362794024) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 9150539918246993887276) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698586323) (lf 1130517864806744072) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 7305658327697637818380) (lf 2007269) (lf 2007269))) (node (node (lf 927837191354318982) (lf 864776894657396764) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12282388627) (lf 1008906378532044854) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 1130517866417356832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 999883785980035094) (lf 3178761) (lf 3178761))) (node (node (lf 118759605043336) (lf 116558702215196) (lf 118759605043336) (lf 118759605043336)) (node (lf 1153027620231151800) (lf 1117009263874179130) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789603) (lf 1103500669920936016) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 1044926383752790048) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293661) (lf 954875276826345512) (lf 53330676293661) (lf 53330676293661)) (node (lf 1053962173398212802) (lf 9150611993433217990732) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 893029) (lf 7010510420318724866056) (lf 893029) (lf 893029)) (node (lf 3457381) (lf 127556906319946) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122439) (lf 123154362794036) (lf 1122439) (lf 1122439)) (node (lf 128654538801314) (lf 1035927976698888244) (lf 128654538801314) (lf 128654538801314)) (node (lf 14564368533) (lf 1130507969470382092) (lf 14564368533) (lf 14564368533)) (node (lf 206716307144792) (lf 7969903243938975268876) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14026940553) (lf 8043555121041219354652) (lf 14026940553) (lf 14026940553)) (node (lf 135802505339063) (lf 12214403126) (lf 135802505339063) (lf 135802505339063)) (node (lf 12913153249393756454942) (lf 1130534359360454692) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 15570763798) (lf 3326223) (lf 3326223))) (node (node (lf 119857371898002) (lf 136349911810076) (lf 119857371898002) (lf 119857371898002)) (node (lf 14295867587) (lf 1026926274868215872) (lf 14295867587) (lf 14295867587)) (node (lf 1892455) (lf 7674476113383164837896) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 8191327234213792120864) (lf 3522881) (lf 3522881))) (node (node (lf 123705863938193) (lf 15301640232) (lf 123705863938193) (lf 123705863938193)) (node (lf 14832738445) (lf 125358553464916) (lf 14832738445) (lf 14832738445)) (node (lf 7449927759) (lf 1044939576281907208) (lf 7449927759) (lf 7449927759)) (node (lf 3375481) (lf 8781587032269226901566) (lf 3375481) (lf 3375481)))) (node (node (node (lf 80999653353768227677749252) (lf 475143) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062952877763625100) (lf 1116998268757737524) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1777753) (lf 137999446966294) (lf 1777753) (lf 1777753)) (node (lf 1007725) (lf 7010483405318030360596) (lf 1007725) (lf 1007725))) (node (node (lf 46732801122323) (lf 8043600157037493141532) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957909018) (lf 8412724203990356328502) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457315920) (lf 138002266783818) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391773) (lf 7305631313796454940698) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230797) (lf 426024) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027628456416746422278) (lf 8412724209487914467392) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805726941383) (lf 738665108095549448) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 1044949473765752868) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 7527091331768779194412) (lf 12013854883) (lf 12013854883)) (node (lf 14966989007) (lf 136354475212896) (lf 14966989007) (lf 14966989007)) (node (lf 1007735) (lf 5682263784414951669772) (lf 1007735) (lf 1007735)) (node (lf 3383707) (lf 1071984268622544976) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 123154362793995) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 918828887084318764) (lf 29139809902627) (lf 29139809902627)) (node (lf 14966972615) (lf 136355146301546) (lf 14966972615) (lf 14966972615)) (node (lf 1007699) (lf 7010429357724455305228) (lf 1007699) (lf 1007699))) (node (node (lf 112710479126669) (lf 1008911878707740736) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 136347495497780) (lf 4228243495) (lf 4228243495)) (node (lf 1549291054346960968) (lf 138001997414422) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2056381) (lf 7674584206371291693076) (lf 2056381) (lf 2056381))) (node (node (lf 10182836931262867980292) (lf 85766739279900) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105565801250972) (lf 125356540198966) (lf 105565801250972) (lf 105565801250972)) (node (lf 123710025212113) (lf 118759604838488) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 7305658335394219212826) (lf 3211553) (lf 3211553))) (node (node (lf 8117414157133615939732) (lf 981884780365135912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15503843527) (lf 9150611986836148224064) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394278) (lf 127552475807752) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260753) (lf 936849888703545382) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597575) (lf 3489988615) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 1008900880974020652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123159329751244) (lf 1130493675550572552) (lf 123159329751244) (lf 123159329751244)) (node (lf 2056403) (lf 7674539165976971395084) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 532525) (lf 1117015860944044084) (lf 532525) (lf 532525)) (node (lf 12765696389844703002698) (lf 1130525562596212762) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195139) (lf 7674755343157132083220) (lf 3195139) (lf 3195139))) (node (node (lf 14563942549) (lf 918820090991411228) (lf 14563942549) (lf 14563942549)) (node (lf 1581121) (lf 589882) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005126304) (lf 1130517868967493702) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178801) (lf 1044949473094664218) (lf 3178801) (lf 3178801))) (node (node (lf 12819112095) (lf 981890277923356712) (lf 12819112095) (lf 12819112095)) (node (lf 129206509478091) (lf 15704342600) (lf 129206509478091) (lf 129206509478091)) (node (lf 13355992207901063921738) (lf 8191075019440519381000) (lf 13355992207901063921738) (lf 13355992207901063921738)) (node (lf 3539291) (lf 891817192172601406) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000375941) (lf 1105960) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 123156845821996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728659) (lf 138004279656456) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 936849886958714892) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 1008892084880736284) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 864791188845625398) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 138001058660388) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 891802890870751254) (lf 3326217) (lf 3326217))) (node (node (lf 50029725442067) (lf 119857237147676) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 1026943867054456890) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 1130534362313244752) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 972878685319921696) (lf 3440955) (lf 3440955))) (node (node (lf 10625756967207516225552) (lf 1008922871206674472) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12249124497688531386380) (lf 128656551526476) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315497005) (lf 1044926382142177288) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 999917876880851032) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740061023700435124228) (lf 425995) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3020201997) (lf 119852807700532) (lf 3020201997) (lf 3020201997)) (node (lf 14967054535) (lf 1130525561656688652) (lf 14967054535) (lf 14967054535)) (node (lf 141303956185273) (lf 693635708220522516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 819740897712701468) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 112162400469046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195679) (lf 1130507971215212582) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162391) (lf 972886377069330454) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 1026915279751708712) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609349) (lf 9150503900445091135552) (lf 15369609349) (lf 15369609349)) (node (lf 13208400242012121219110) (lf 6124985639985762959368) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260743) (lf 7969741127546529169444) (lf 3260743) (lf 3260743))) (node (node (lf 8265006124671624773776) (lf 864785690750517292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436465223) (lf 9150593986731289870426) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994799) (lf 8191246156226359771144) (lf 131407411994799) (lf 131407411994799)) (node (lf 3506553) (lf 1044946177512521798) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286731) (lf 85764591550475) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 1053936877918699564) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712209) (lf 138001997799494) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7969660049559096819724) (lf 679987) (lf 679987))) (node (node (lf 112711552835717) (lf 1053954470104891403) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564847) (lf 1026932871938015284) (lf 1564847) (lf 1564847)) (node (lf 1777877) (lf 138003608223766) (lf 1777877) (lf 1777877)) (node (lf 2007277) (lf 1044926382947483668) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670547) (lf 1053928081825677340) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244511) (lf 105557948629050) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025179297) (lf 891817187676307518) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178789) (lf 936849887898239002) (lf 3178789) (lf 3178789))) (node (node (lf 1302559) (lf 105557411708968) (lf 1302559) (lf 1302559)) (node (lf 48933166964745) (lf 128655746220096) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093924) (lf 828747002958528520) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424597) (lf 1071957877524906022) (lf 3424597) (lf 3424597)))) (node (node (node (lf 873787397950718084) (lf 100064618266664) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 8412634126500250615852) (lf 56628540153895) (lf 56628540153895)) (node (lf 123159329751184) (lf 138001058430984) (lf 123159329751184) (lf 123159329751184)) (node (lf 1728691) (lf 7305631306099873546252) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 15704342539) (lf 1695889) (lf 1695889)) (node (lf 11215908652483279650832) (lf 15301640244) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 122610379350219) (lf 1130494776672829472) (lf 122610379350219) (lf 122610379350219)) (node (lf 3285391) (lf 1044953870738587668) (lf 3285391) (lf 3285391))) (node (node (lf 12416458889) (lf 1116978477548503068) (lf 12416458889) (lf 12416458889)) (node (lf 106115691421857) (lf 1035940071326974010) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 1130534361642156102) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 6125057710773940551712) (lf 3375413) (lf 3375413))) (node (node (lf 14966841503) (lf 1116998268757737512) (lf 14966841503) (lf 14966841503)) (node (lf 129206509461699) (lf 9150539935839179931724) (lf 129206509461699) (lf 129206509461699)) (node (lf 15772442827) (lf 828752500516749320) (lf 15772442827) (lf 15772442827)) (node (lf 3408225) (lf 936857586492899398) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1220741) (lf 918828887084204043) (lf 1220741) (lf 1220741)) (node (lf 2751766537) (lf 128654404042796) (lf 2751766537) (lf 2751766537)) (node (lf 1531287650886656082) (lf 1103463281961631756) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2023655) (lf 7453340366678639755276) (lf 2023655) (lf 2023655))) (node (node (lf 270353) (lf 1116978477548240924) (lf 270353) (lf 270353)) (node (lf 65425170161703) (lf 8486367065097252634678) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101305037) (lf 1130514568150859812) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 891803990382395414) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 9150593952646429409308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1728707) (lf 15301640250) (lf 1728707) (lf 1728707)) (node (lf 1603345246266892324) (lf 5460866824533992112136) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 3277119) (lf 7674701306558673305632) (lf 3277119) (lf 3277119))) (node (node (lf 123705863954589) (lf 1008926169741606952) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912724082829) (lf 119860995244116) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 936849886690279432) (lf 15906676941) (lf 15906676941)) (node (lf 3285391) (lf 7674737351848366751806) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907717) (lf 105557411708935) (lf 9731907717) (lf 9731907717)) (node (lf 1351139264859242508) (lf 918839882200645684) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 16577716423) (lf 1130488178797658132) (lf 16577716423) (lf 16577716423)) (node (lf 9187586568371679461560) (lf 972858889278242836) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013707411) (lf 1026906483658752028) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 8486457137089800208438) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967070879) (lf 1130522264866586662) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 972891874627551254) (lf 3293463) (lf 3293463))) (node (node (lf 1279038238836817932) (lf 3892740136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125358017364100) (lf 8634031095177303195712) (lf 125358017364100) (lf 125358017364100)) (node (lf 131407277777095) (lf 7453151213295266594824) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162443) (lf 936849888569327652) (lf 3162443) (lf 3162443))) (node (node (lf 3422871587) (lf 1008900880973856812) (lf 3422871587) (lf 3422871587)) (node (lf 6375989323) (lf 9150621008329054142554) (lf 6375989323) (lf 6375989323)) (node (lf 131407344681134) (lf 1044946173351772168) (lf 131407344681134) (lf 131407344681134)) (node (lf 3375485) (lf 8191327255104513048646) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548899) (lf 864776894657298439) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 7822284272944942678060) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436448841) (lf 1130484879457419272) (lf 5436448841) (lf 5436448841)) (node (lf 2007267) (lf 891789696731103244) (lf 2007267) (lf 2007267))) (node (node (lf 918828891648401540) (lf 1117009264881107028) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583343) (lf 1008922871206674484) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930389) (lf 1130493676758532122) (lf 136904298930389) (lf 136904298930389)) (node (lf 1810621) (lf 127555698065428) (lf 1810621) (lf 1810621))) (node (node (lf 954848892909928580) (lf 7527136358968959959068) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732412989545260630046) (lf 1026926274868150330) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709890961617) (lf 1130517868430622782) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162407) (lf 7305766421785276301338) (lf 3162407) (lf 3162407))) (node (node (lf 6375612447) (lf 119852807700520) (lf 6375612447) (lf 6375612447)) (node (lf 1477229061658451976) (lf 1053958868151468104) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16644907238) (lf 1044919785072312328) (lf 16644907238) (lf 16644907238)) (node (lf 3178841) (lf 7969885243834116915238) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483101701) (lf 105557411561483) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 8265096202707324796972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5704933443) (lf 1130514566271811592) (lf 5704933443) (lf 5704933443)) (node (lf 958549) (lf 828752500785184780) (lf 958549) (lf 958549))) (node (node (lf 1433759) (lf 85765396955164) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 864791188308705334) (lf 3557187603) (lf 3557187603)) (node (lf 122610245001371) (lf 891800695404544032) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 855768595756695574) (lf 3514795) (lf 3514795))) (node (node (lf 101165808386184) (lf 8633995046589074866204) (lf 101165808386184) (lf 101165808386184)) (node (lf 106115557171361) (lf 981901273039798330) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504023779) (lf 1130525565817438282) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 7305658338692754096160) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293663) (lf 123151745351720) (lf 53330676293663) (lf 53330676293663)) (node (lf 1053955576194228418) (lf 9150593979034708475980) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7315742821) (lf 7969732104954111623176) (lf 7315742821) (lf 7315742821)) (node (lf 3539297) (lf 936859785516154954) (lf 3539297) (lf 3539297)))) (node (node (node (lf 188423) (lf 105557411659787) (lf 188423) (lf 188423)) (node (lf 15772000419) (lf 918834384642424884) (lf 15772000419) (lf 15772000419)) (node (lf 14564368595) (lf 1130488178260787212) (lf 14564368595) (lf 14564368595)) (node (lf 1693419988264583256) (lf 7969885229540465754124) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805715085) (lf 774704902646890524) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 981884780365283382) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832738461) (lf 1130525563267301412) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 114361557975062) (lf 3244303) (lf 3244303))) (node (node (lf 981871590655615122) (lf 126454307012636) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 15235342531) (lf 918839882200711232) (lf 15235342531) (lf 15235342531)) (node (lf 15638241445) (lf 828739306377019400) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 7674755349754201849888) (lf 3408193) (lf 3408193))) (node (node (lf 12953329821) (lf 1053965465221333032) (lf 12953329821) (lf 12953329821)) (node (lf 15906513101) (lf 9150593983432754987092) (lf 15906513101) (lf 15906513101)) (node (lf 7449960551) (lf 1071957875511640072) (lf 7449960551) (lf 7449960551)) (node (lf 3359091) (lf 7969930293024530235454) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 116557292929082) (lf 614411) (lf 614411)) (node (lf 12684992653) (lf 1026926274868150324) (lf 12684992653) (lf 12684992653)) (node (lf 135254427451590) (lf 1103490770289606676) (lf 135254427451590) (lf 135254427451590)) (node (lf 1007675) (lf 7674539170375017906196) (lf 1007675) (lf 1007675))) (node (node (lf 945853788618653843) (lf 7084369465202851627036) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 136352328261814) (lf 8265123229802647207990) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 104465953677374) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 127557845057558) (lf 3244315) (lf 3244315))) (node (node (lf 103914654638235) (lf 119852807651368) (lf 103914654638235) (lf 103914654638235)) (node (lf 1630279) (lf 8412697187890150195264) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 1044916486537379848) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375437) (lf 7674737337554715590692) (lf 3375437) (lf 3375437))) (node (node (lf 12013838499) (lf 11543150636) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 125359358771296) (lf 7449862223) (lf 7449862223)) (node (lf 909393) (lf 8191327221019652587528) (lf 909393) (lf 909393)) (node (lf 3473789) (lf 8191327260602071187536) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335429) (lf 1116978478555529244) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 105564659515436) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436416017) (lf 693629117660348424) (lf 5436416017) (lf 5436416017)) (node (lf 2023651) (lf 828747003226963980) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 1117015861950873696) (lf 647185) (lf 647185)) (node (lf 385065) (lf 1008926169741606964) (lf 385065) (lf 385065)) (node (lf 1794139) (lf 1130512368456482842) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 7674737328758622568468) (lf 17248821441) (lf 17248821441))) (node (node (lf 1252030385236402182) (lf 8412580074508629049372) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 105565935550622) (lf 12885426234) (lf 105565935550622) (lf 105565935550622)) (node (lf 141302345375905) (lf 134705745215550) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309863) (lf 7453376403172240179226) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 128649974464552) (lf 4228112407) (lf 4228112407)) (node (lf 99739700883462732043010058) (lf 1117015860944044104) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 7305631303900850290696) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391835) (lf 7969930279830390702118) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 125353386082344) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 116559775957036) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916739) (lf 1103500665089097736) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 7453232280287582666764) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 85766739132444) (lf 1187857) (lf 1187857)) (node (lf 100067571941522) (lf 1026920777309962294) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956933029609626) (lf 1130525562998865952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 127553683800086) (lf 3211529) (lf 3211529))) (node (node (lf 118759605141640) (lf 8265123215508996046876) (lf 118759605141640) (lf 118759605141640)) (node (lf 9445602264933595545760) (lf 14227767354) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772475619) (lf 972891876976427088) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 855785095008075808) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293649) (lf 1008918473160097832) (lf 53330676293649) (lf 53330676293649)) (node (lf 1679437) (lf 125358016593996) (lf 1679437) (lf 1679437)) (node (lf 893005) (lf 7305658325498614562824) (lf 893005) (lf 893005)) (node (lf 3539301) (lf 972891881070067792) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 123151745187851) (lf 1368199) (lf 1368199)) (node (lf 15704899756) (lf 12214255668) (lf 15704899756) (lf 15704899756)) (node (lf 14832803989) (lf 1130512367516958732) (lf 14832803989) (lf 14832803989)) (node (lf 141303956300009) (lf 1044949472155140108) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14027071633) (lf 8412490002516081475612) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669479) (lf 7822338321638029361206) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913153249393756454942) (lf 101166210785318) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178773) (lf 936853181466918934) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 94561490010152) (lf 1286173) (lf 1286173)) (node (lf 15369609411) (lf 1116998268757803072) (lf 15369609411) (lf 15369609411)) (node (lf 61029808365607) (lf 7969624018563054534664) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 1044953871543894048) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454621) (lf 15435874344) (lf 123708011454621) (lf 123708011454621)) (node (lf 15906480269) (lf 126458065109076) (lf 15906480269) (lf 15906480269)) (node (lf 7449927727) (lf 8781505937789120135176) (lf 7449927727) (lf 7449927727)) (node (lf 3408249) (lf 8191327250706466537534) (lf 3408249) (lf 3408249)))) (node (node (node (lf 81000833945388945089052676) (lf 475147) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 12885426228) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 137999715434518) (lf 53332287332425) (lf 53332287332425)) (node (lf 208915397509228) (lf 7305631310497920057364) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 29139004465157) (lf 8264961085922410414108) (lf 29139004465157) (lf 29139004465157)) (node (lf 1414197357163462682) (lf 8486511180285328752694) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1585320401457315872) (lf 114361558278224) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440925) (lf 7969714100451206758426) (lf 3440925) (lf 3440925))) (node (node (lf 88521223348365) (lf 100059450884136) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 8634085138372831739968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 101164196741128) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539277) (lf 8191327236412815376420) (lf 3539277) (lf 3539277))) (node (node (lf 15235080355) (lf 7822239236948668891180) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 9150639028225121796196) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 5903624713299868942348) (lf 974947) (lf 974947)) (node (lf 9060024331) (lf 1044957173836922968) (lf 9060024331) (lf 9060024331)))))) (node (node (node (node (node (lf 286725) (lf 1105931) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 954857684640153644) (lf 29140078338083) (lf 29140078338083)) (node (lf 16040714439) (lf 16845283350) (lf 16040714439) (lf 16040714439)) (node (lf 1007667) (lf 7305577262904345001996) (lf 1007667) (lf 1007667))) (node (node (lf 112711552868493) (lf 12885426187) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 589876) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956297300) (lf 138002265882646) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2105581) (lf 828753600833699860) (lf 2105581) (lf 2105581))) (node (node (lf 10182981046450943836164) (lf 918820090991296540) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 126456051843126) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 138003608961118) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244321) (lf 7969741122048971030554) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615939724) (lf 1008906378532012072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177349128326) (lf 125357211287616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076843046387410583718) (lf 5903651732698609958920) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342673) (lf 972878685722574886) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 9060122664) (lf 1335443) (lf 1335443)) (node (lf 125355869642884) (lf 11543314476) (lf 125355869642884) (lf 125355869642884)) (node (lf 1008921229322190992) (lf 1103473177297993736) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056371) (lf 7969687071156861091852) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 1117019160485757030) (lf 1187975) (lf 1187975)) (node (lf 4362412049) (lf 15033172020) (lf 4362412049) (lf 4362412049)) (node (lf 12765696389844703002650) (lf 138004279803930) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227907) (lf 7969930269934786052116) (lf 3227907) (lf 3227907))) (node (node (lf 12416360585) (lf 954848888547246108) (lf 12416360585) (lf 12416360585)) (node (lf 4362592289) (lf 954875276826345530) (lf 4362592289) (lf 4362592289)) (node (lf 9445746397715736690848) (lf 1130525565549002822) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244337) (lf 8191327230915257237530) (lf 3244337) (lf 3244337))) (node (node (lf 14966595743) (lf 1008911876090232872) (lf 14966595743) (lf 14966595743)) (node (lf 120410282221763) (lf 16643981384) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962059) (lf 1044923083607244808) (lf 131407411962059) (lf 131407411962059)) (node (lf 3277151) (lf 936853188446388286) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074117765) (lf 327691) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 9150611975841031946284) (lf 2751782949) (lf 2751782949)) (node (lf 14698569923) (lf 1103512759717183496) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 972878683977744396) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 1026906483658653724) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 7527136373262611120182) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832853197) (lf 1130507971080994852) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 936838887815544854) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 8412724189696705167388) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1117015860944044090) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1130534362850115672) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 999900283084193824) (lf 3506491) (lf 3506491))) (node (node (lf 10625756967207516209168) (lf 1026937269984591912) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1495254455082893324) (lf 136353133035596) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 15906726117) (lf 855785093397463048) (lf 15906726117) (lf 15906726117)) (node (lf 3391851) (lf 127557845844056) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205138888510980100) (lf 864791188308672523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234853) (lf 136347495383092) (lf 7315234853) (lf 7315234853)) (node (lf 16577716441) (lf 134705744805900) (lf 16577716441) (lf 16577716441)) (node (lf 136904835801273) (lf 720657306387398676) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3422724115) (lf 864776894657495068) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974287311026) (lf 8043735279319965663286) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101321423) (lf 1130512369261789222) (lf 15101321423) (lf 15101321423)) (node (lf 3211543) (lf 127556636950550) (lf 3211543) (lf 3211543))) (node (node (lf 10477894764999764770828) (lf 1116987273641295912) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369674885) (lf 112163071557696) (lf 15369674885) (lf 15369674885)) (node (lf 131407277777123) (lf 828743704423596040) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293511) (lf 1044926384021225508) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 94562832252972) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 123159932829786) (lf 6376005711) (lf 6376005711)) (node (lf 131407344877774) (lf 1044943974328483848) (lf 131407344877774) (lf 131407344877774)) (node (lf 3539321) (lf 7969930297422576746566) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548875) (lf 85765396856843) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 1116987273641410604) (lf 55528894308389) (lf 55528894308389)) (node (lf 53331750412361) (lf 138002266234954) (lf 53331750412361) (lf 53331750412361)) (node (lf 111830139851395718072385586) (lf 8191020978444014092300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112711552966797) (lf 13690830859) (lf 112711552966797) (lf 112711552966797)) (node (lf 1958063) (lf 1035940071326974004) (lf 1958063) (lf 1958063)) (node (lf 16711950553) (lf 16443572246) (lf 16711950553) (lf 16711950553)) (node (lf 2007229) (lf 891813891221798932) (lf 2007229) (lf 2007229))) (node (node (lf 10537312389) (lf 1116978477548388380) (lf 10537312389) (lf 10537312389)) (node (lf 35738356211759) (lf 954868679756480570) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345490641) (lf 1130512370872401982) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195173) (lf 972878684917268506) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 4832313384) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 136352327729216) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080093924) (lf 7010456377123196321800) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473749) (lf 7969849215037097885734) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 100059182333963) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 8633995055385167888428) (lf 56628540203047) (lf 56628540203047)) (node (lf 123159329734800) (lf 1130507969201946632) (lf 123159329734800) (lf 123159329734800)) (node (lf 9224480056518695862450) (lf 7453205258689818394636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 15435874356) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 855771898385514528) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 8781623037976501747732) (lf 3318163) (lf 3318163))) (node (node (lf 14563942537) (lf 10469572636) (lf 14563942537) (lf 14563942537)) (node (lf 106115691389089) (lf 1053954470104891450) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181475939) (lf 1103496271471706186) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 7305649331493499338784) (lf 3391797) (lf 3391797))) (node (node (lf 999903581619609754) (lf 12885426216) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 129207314800843) (lf 116561923440716) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234498250) (lf 7010501413119470108680) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3440993) (lf 972886383511928902) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1351813) (lf 954857688062918700) (lf 1351813) (lf 1351813)) (node (lf 1333088032240467976) (lf 136350985551916) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12544308436063486623764) (lf 666609718919331852) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577781943) (lf 7674701295563557027852) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436088337) (lf 10469310492) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161687) (lf 105565330604086) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101304989) (lf 1103496268921569316) (lf 15101304989) (lf 15101304989)) (node (lf 3326221) (lf 936839987327189014) (lf 3326221) (lf 3326221))) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (node (lf 1859779) (lf 15435874362) (lf 1859779) (lf 1859779)) (node (lf 15638241507) (lf 5903588682303826657288) (lf 15638241507) (lf 15638241507)) (node (lf 3309887) (lf 7969849211738563002400) (lf 3309887) (lf 3309887))) (node (node (lf 12953329823) (lf 1026940568519524392) (lf 12953329823) (lf 12953329823)) (node (lf 14832738507) (lf 8412724220483030745172) (lf 14832738507) (lf 14832738507)) (node (lf 15906676909) (lf 972878683709308936) (lf 15906676909) (lf 15906676909)) (node (lf 3408241) (lf 7969885257028256448574) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79174032212100) (lf 105562176487482) (lf 79174032212100) (lf 79174032212100)) (node (lf 12684992677) (lf 954868679756480564) (lf 12684992677) (lf 12684992677)) (node (lf 1108007568621060294) (lf 1130491477332590612) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2056315) (lf 828747003763834900) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 1053928081825628188) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 8634031089679745056822) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708908190) (lf 1130525563401519142) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 999913472794427414) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305586188) (lf 105557411659816) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125358554235012) (lf 9150539929242110165056) (lf 125358554235012) (lf 125358554235012)) (node (lf 131407277777063) (lf 7674512142180183867400) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195211) (lf 972878685588357156) (lf 3195211) (lf 3195211))) (node (node (lf 6644097059) (lf 1026915279751774252) (lf 6644097059) (lf 6644097059)) (node (lf 7449731147) (lf 128657491050586) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 7969930263337716285448) (lf 131407076245678) (lf 131407076245678)) (node (lf 3391869) (lf 1044953874094030918) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770967253020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8412580083304722071596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6510223437) (lf 74774642606088) (lf 6510223437) (lf 6510223437)) (node (lf 2007251) (lf 936825693675896844) (lf 2007251) (lf 2007251))) (node (node (lf 918828892453707908) (lf 14228185172) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3154485289) (lf 1026937269984591924) (lf 3154485289) (lf 3154485289)) (node (lf 15101272277) (lf 1130494776270176282) (lf 15101272277) (lf 15101272277)) (node (lf 9445858999802391134396) (lf 7674701299961603538964) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10256632915856606773254) (lf 7822284264148849655836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 1035933474257109050) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709890896033) (lf 972881980969123902) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211559) (lf 7969849208440028119066) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 123151745237032) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 14227767368) (lf 1663051) (lf 1663051)) (node (lf 16644907236) (lf 6051252706886319079432) (lf 16644907236) (lf 16644907236)) (node (lf 3227993) (lf 8191246172719034187814) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1409392645) (lf 9060286504) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 8412670155297269645356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704933395) (lf 1103496267042521096) (lf 5704933395) (lf 5704933395)) (node (lf 958517) (lf 7969732107153134878732) (lf 958517) (lf 958517))) (node (node (lf 1695903) (lf 819740897712603164) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 918834384642457654) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 1130512368859136032) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 891797393312530454) (lf 3547567) (lf 3547567))) (node (node (lf 118757994430600) (lf 9150503880653881835548) (lf 118757994430600) (lf 118757994430600)) (node (lf 141300197695649) (lf 1008922871206674490) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772459235) (lf 134705745313866) (lf 15772459235) (lf 15772459235)) (node (lf 3522869) (lf 7674593220167616217120) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732817) (lf 136347495497768) (lf 35736342732817) (lf 35736342732817)) (node (lf 1053962173398221003) (lf 123158993305676) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7315742797) (lf 1044925282630533128) (lf 7315742797) (lf 7315742797)) (node (lf 3391845) (lf 972888582535184458) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 112155286732811) (lf 319495) (lf 319495)) (node (lf 15772016803) (lf 981884780365135924) (lf 15772016803) (lf 15772016803)) (node (lf 14295916693) (lf 1130491476795719692) (lf 14295916693) (lf 14295916693)) (node (lf 206716307161204) (lf 8191246158425383026700) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14026940557) (lf 7527046286976412385308) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 1008906378532159542) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 134705745002532) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 118759604551702) (lf 3260687) (lf 3260687))) (node (node (lf 119857371906203) (lf 9150638988642703196188) (lf 119857371906203) (lf 119857371906203)) (node (lf 14161633475) (lf 954868679756546112) (lf 14161633475) (lf 14161633475)) (node (lf 15906676901) (lf 7305541231908302716936) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 7969930276531855818784) (lf 3440961) (lf 3440961))) (node (node (lf 15100813469) (lf 15033172008) (lf 15100813469) (lf 15100813469)) (node (lf 14027432077) (lf 123159530176596) (lf 14027432077) (lf 14027432077)) (node (lf 7449960527) (lf 7305766411889671651336) (lf 7449960527) (lf 7449960527)) (node (lf 3391859) (lf 8191291221909447508030) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155085) (lf 116553870163979) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 1035933474257109044) (lf 15906218125) (lf 15906218125)) (node (lf 135254830153926) (lf 1130514567077117972) (lf 135254830153926) (lf 135254830153926)) (node (lf 2056427) (lf 7969687075554907602964) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 819740898920677404) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 9150566945342316298294) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332689952801) (lf 138001461477438) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 828750302701420570) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 123151745187880) (lf 86322065875085) (lf 86322065875085)) (node (lf 56629748359235) (lf 9150566950839874437184) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526567) (lf 693629111150755848) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391821) (lf 7969885242734605287460) (lf 3391821) (lf 3391821))) (node (node (lf 15235063971) (lf 819749694074175532) (lf 15235063971) (lf 15235063971)) (node (lf 14027448523) (lf 126458870415456) (lf 14027448523) (lf 14027448523)) (node (lf 893009) (lf 1044953869933281288) (lf 893009) (lf 893009)) (node (lf 3506557) (lf 1044953874765119568) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597573) (lf 10469212171) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 918828887084433452) (lf 125355869642914) (lf 125355869642914)) (node (lf 101553310987325458780586000) (lf 1130488177992351752) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635))) (node (node (lf 253963) (lf 15033491552) (lf 253963) (lf 253963)) (node (lf 532527) (lf 1026940568519524404) (lf 532527) (lf 532527)) (node (lf 52232909905947) (lf 1130514567479771162) (lf 52232909905947) (lf 52232909905947)) (node (lf 141303889002688) (lf 7969885233938512265236) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10256632915856606773254) (lf 8633941003393546321948) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935485086) (lf 116553870278714) (lf 105565935485086) (lf 105565935485086)) (node (lf 9445746397716005191888) (lf 1130534361105285182) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457321) (lf 7674737332057157451802) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 136347495383080) (lf 6375596055) (lf 6375596055)) (node (lf 99740291179273090748661770) (lf 15033172040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 7453205256490795139080) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440987) (lf 1044949473899970598) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 126452897726504) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 8265123224305089069100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 1130522262853320712) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7969741114352389636108) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 918820090991149084) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703204) (lf 1053942375476838454) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224362949183415074970) (lf 1130534359092019232) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 891800691847462934) (lf 3227913) (lf 3227913))) (node (node (lf 972878685320413320) (lf 8486484144393913319452) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1153027620231151776) (lf 1008926169741606970) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15504007363) (lf 1130525566220091472) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 891813892027105312) (lf 3522871) (lf 3522871))) (node (node (lf 10625612834976808796176) (lf 1053954470104891432) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535388921869) (lf 8634112166567665778764) (lf 44535388921869) (lf 44535388921869)) (node (lf 892973) (lf 7453232278088559411208) (lf 892973) (lf 892973)) (node (lf 3359079) (lf 999913478834339920) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1630343) (lf 125351036878859) (lf 1630343) (lf 1630343)) (node (lf 15704883362) (lf 105557411708980) (lf 15704883362) (lf 15704883362)) (node (lf 9003002018649834406036) (lf 1130514566540247052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303956299993) (lf 8191327223218675843084) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 936836693155217544) (lf 8633850931400998748188) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 105015642841255) (lf 8043699250522946633782) (lf 105015642841255) (lf 105015642841255)) (node (lf 1576312652513787934) (lf 134702523793446) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195157) (lf 972881979022753814) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 819749693805658152) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674947) (lf 12885491776) (lf 15369674947) (lf 15369674947)) (node (lf 65428391780423) (lf 1044912088490803208) (lf 65428391780423) (lf 65428391780423)) (node (lf 3162439) (lf 828753601907441700) (lf 3162439) (lf 3162439))) (node (node (lf 12953329809) (lf 15704342568) (lf 12953329809) (lf 12953329809)) (node (lf 8707854109071898132620) (lf 128657088397396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076833871) (lf 7453376393276635529224) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424633) (lf 1044953873557159998) (lf 3424633) (lf 3424633)))) (node (node (node (lf 81000834017446539126980612) (lf 105557948628999) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 385063) (lf 112155286896692) (lf 385063) (lf 385063)) (node (lf 66526963769429) (lf 137999849668630) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105595) (lf 7674566191972782178324) (lf 2105595) (lf 2105595))) (node (node (lf 46731190509573) (lf 8633895967397272535068) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559213) (lf 8634085132875273601078) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457250336) (lf 134704134553680) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490077) (lf 7305649328194964455450) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638221) (lf 100060390408232) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736546106405347334) (lf 9150593972437638709312) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143297191) (lf 891787497707847688) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 855785095410728998) (lf 3178833) (lf 3178833))) (node (node (lf 1466531) (lf 8264961094718503436332) (lf 1466531) (lf 1466531)) (node (lf 13893198023) (lf 128658162139236) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931)) (lf 100064618266635))))) (node (node (node (node (node (lf 548869) (lf 85764591550471) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 981879282807029804) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040845519) (lf 137999045009434) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 7453151215494289850380) (lf 811091) (lf 811091))) (node (node (lf 95118293049477) (lf 1105992) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 954875276826345524) (lf 7449600047) (lf 7449600047)) (node (lf 15101272277) (lf 138002668584982) (lf 15101272277) (lf 15101272277)) (node (lf 2105565) (lf 7305658332095684329492) (lf 2105565) (lf 2105565))) (node (node (lf 10537312403) (lf 954848888547131420) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244535) (lf 128655075131446) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179345) (lf 16443572408) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277089) (lf 1044926383350136858) (lf 3277089) (lf 3277089))) (node (node (lf 8117414155484147122316) (lf 1053942375476805672) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933703852103) (lf 9150620994035402981440) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 6051225685288554807304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 999900283486847014) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 3489988619) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 7822338316140471222316) (lf 1368103) (lf 1368103)) (node (lf 114912791199888) (lf 1130494775062216712) (lf 114912791199888) (lf 114912791199888)) (node (lf 1859795) (lf 828750301761896460) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 15435874315) (lf 1302673) (lf 1302673)) (node (lf 532521) (lf 1053967664244621364) (lf 532521) (lf 532521)) (node (lf 12765696389844702937114) (lf 1130534358689366042) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3252619) (lf 1044949472692011028) (lf 3252619) (lf 3252619))) (node (node (lf 14563844233) (lf 1008892084880998428) (lf 14563844233) (lf 14563844233)) (node (lf 175926223028256) (lf 1008918473160097850) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746396616225063072) (lf 134705745281094) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260721) (lf 1044953871141240858) (lf 3260721) (lf 3260721))) (node (node (lf 12819095707) (lf 1026926274868150312) (lf 12819095707) (lf 12819095707)) (node (lf 129206375243971) (lf 8412670172889455689804) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040943843) (lf 8781370829800298774536) (lf 16040943843) (lf 16040943843)) (node (lf 3318163) (lf 972881985465417790) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155205) (lf 94561490010123) (lf 1155205) (lf 1155205)) (node (lf 22542605918217) (lf 125355869110316) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 1130534357481406472) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 999900281742016524) (lf 2040055) (lf 2040055))) (node (node (lf 139273) (lf 1035913683047612444) (lf 139273) (lf 139273)) (node (lf 34638307680279) (lf 7822284278442500816950) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853149) (lf 1103490771363348516) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 972867685371379734) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 8486511165991677591580) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630403) (lf 15033172026) (lf 1630403) (lf 1630403)) (node (lf 1603345246266892386) (lf 1130534363252768862) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3522875) (lf 127555698163744) (lf 3522875) (lf 3522875))) (node (node (lf 10805829789) (lf 1053958868151468072) (lf 10805829789) (lf 10805829789)) (node (lf 1495254455284244492) (lf 8265123246295321624660) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 15906726093) (lf 891813890416492552) (lf 15906726093) (lf 15906726093)) (node (lf 3441003) (lf 127558248497246) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760605864921497911300) (lf 918834384642424839) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234829) (lf 475188) (lf 7315234829) (lf 7315234829)) (node (lf 16577667271) (lf 1130534357749841932) (lf 16577667271) (lf 16577667271)) (node (lf 9445854497302812360920) (lf 891794094777614356) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1812127763) (lf 85766739230748) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685277862) (lf 8265096208204882935862) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101321375) (lf 1130514568285077542) (lf 15101321375) (lf 15101321375)) (node (lf 3227927) (lf 936859778536783894) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305635348) (lf 11543085096) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125358554316994) (lf 8265096213702441074752) (lf 125358554316994) (lf 125358554316994)) (node (lf 128108608643271) (lf 7010429355525432049672) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342663) (lf 855785095276511268) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 918828887084269612) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 8634103167064992415834) (lf 7449747535) (lf 7449747535)) (node (lf 131407344877742) (lf 7674755336560062316552) (lf 131407344877742) (lf 131407344877742)) (node (lf 3187075) (lf 8191291226307494019142) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 85765799510023) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 11543199788) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465225) (lf 138003608412254) (lf 5436465225) (lf 5436465225)) (node (lf 2023669) (lf 1044916486805815308) (lf 2023669) (lf 2023669))) (node (node (lf 774704907479523460) (lf 981901276059746388) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819226791) (lf 1117004865827602484) (lf 12819226791) (lf 12819226791)) (node (lf 1843417) (lf 138004682096662) (lf 1843417) (lf 1843417)) (node (lf 1941725) (lf 936849887495585812) (lf 1941725) (lf 1941725))) (node (node (lf 14295474325) (lf 10469457948) (lf 14295474325) (lf 14295474325)) (node (lf 34638576148527) (lf 981890277923356730) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025113761) (lf 1130514569895690302) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 999900282681540634) (lf 3227941) (lf 3227941))) (node (node (lf 2214846487) (lf 112155286781992) (lf 2214846487) (lf 2214846487)) (node (lf 1477229061658452038) (lf 1117004865827602504) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 15638249700) (lf 7305604282303086018568) (lf 15638249700) (lf 15638249700)) (node (lf 3490133) (lf 1044939578295173158) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 9060171816) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 9150503889449974857772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 1103490769484300296) (lf 1728595) (lf 1728595)) (node (lf 991349) (lf 7674566187574735667212) (lf 991349) (lf 991349))) (node (node (lf 1433735) (lf 16643981323) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 15704342580) (lf 3691421747) (lf 3691421747)) (node (lf 121510733373595) (lf 1130507970812559392) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326211) (lf 1044957169273520148) (lf 3326211) (lf 3326211))) (node (node (lf 14564139169) (lf 8043699236229295472668) (lf 14564139169) (lf 14564139169)) (node (lf 141300197744825) (lf 1117004865827602490) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778806339) (lf 1130517869235929162) (lf 6778806339) (lf 6778806339)) (node (lf 3424565) (lf 7674584212968361459744) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 112155286896680) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 8634058123372137234508) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941613) (lf 7305649318299359805448) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 999907981276201030) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 1053936877918584843) (lf 1105927) (lf 1105927)) (node (lf 11745468579) (lf 864791188308672564) (lf 11745468579) (lf 11745468579)) (node (lf 1531287650685304852) (lf 1130484879725854732) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2023607) (lf 7453376395475658784780) (lf 2023607) (lf 2023607))) (node (node (lf 663569) (lf 774704901304713244) (lf 663569) (lf 663569)) (node (lf 11437512784544503578662) (lf 918834384642572342) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804045) (lf 936838890701586468) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 972868784883023894) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 8634103132980131954716) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 15704342586) (lf 13624729795) (lf 13624729795)) (node (lf 15369789605) (lf 6051162634893771505672) (lf 15369789605) (lf 15369789605)) (node (lf 3350935) (lf 8191210140623480274976) (lf 3350935) (lf 3350935))) (node (node (lf 15100813471) (lf 1117012562409111592) (lf 15100813471) (lf 15100813471)) (node (lf 13758980237) (lf 8486511196778003169364) (lf 13758980237) (lf 13758980237)) (node (lf 15906480301) (lf 999900281473581064) (lf 15906480301) (lf 15906480301)) (node (lf 3457393) (lf 1044943977952362558) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 105557411708939) (lf 106507) (lf 106507)) (node (lf 11611185293) (lf 981890277923356724) (lf 11611185293) (lf 11611185293)) (node (lf 122060287918278) (lf 1130494775867523092) (lf 122060287918278) (lf 122060287918278)) (node (lf 1007723) (lf 7010456383720266088468) (lf 1007723) (lf 1007723))) (node (node (lf 12013756563) (lf 1116978477548339228) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 9150539923744552026166) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 134705745018918) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 127557308121110) (lf 3162395) (lf 3162395))) (node (node (lf 88521223397525) (lf 4832264232) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026937276964814980) (lf 116561118134336) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 135805324288199) (lf 7969660047360073564168) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244363) (lf 127555698196516) (lf 3244363) (lf 3244363))) (node (node (lf 11208532131) (lf 1035922479140732972) (lf 11208532131) (lf 11208532131)) (node (lf 6375989319) (lf 136354072559706) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 1044949471886704648) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3416479) (lf 1044957172628963398) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 954848891969896476) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 8633941012189639344172) (lf 125905692565667) (lf 125905692565667)) (node (lf 6510223433) (lf 74775045259272) (lf 6510223433) (lf 6510223433)) (node (lf 2007219) (lf 972854491231731724) (lf 2007219) (lf 2007219))) (node (node (lf 253969) (lf 14227767307) (lf 253969) (lf 253969)) (node (lf 4362461229) (lf 1117009263874179124) (lf 4362461229) (lf 4362461229)) (node (lf 16711885013) (lf 138001058578458) (lf 16711885013) (lf 16711885013)) (node (lf 17249018081) (lf 7969849205141493235732) (lf 17249018081) (lf 17249018081))) (node (node (lf 1252017190627065862) (lf 8043645193033766928412) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 864796144030826654) (lf 1053947873035026490) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345441489) (lf 1130522266477199422) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227943) (lf 8191210137324945391642) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 125351036928040) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 14630469704) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925227) (lf 6125039683181291503624) (lf 1925227) (lf 1925227)) (node (lf 3277145) (lf 1044943976341749798) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483134469) (lf 112155286634507) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 8634031084182186917932) (lf 127005875298467) (lf 127005875298467)) (node (lf 1745107) (lf 936823497538797576) (lf 1745107) (lf 1745107)) (node (lf 2040053) (lf 828753600296828940) (lf 2040053) (lf 2040053))) (node (node (lf 1695919) (lf 85765799608348) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 954863182198292534) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675210) (lf 1130514567882424352) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 972862187813158934) (lf 3383707) (lf 3383707))) (node (node (lf 118759605141652) (lf 112160655638556) (lf 118759605141652) (lf 118759605141652)) (node (lf 869299194305118368) (lf 1053958868151468090) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789635) (lf 1130534361910591562) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 7969741125347505913888) (lf 3359031) (lf 3359031))) (node (node (lf 53328528777233) (lf 589864) (lf 53328528777233) (lf 53328528777233)) (node (lf 1053962173263995074) (lf 8634103159368411021388) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7315742765) (lf 828753600028393480) (lf 7315742765) (lf 7315742765)) (node (lf 3424613) (lf 999910180299456586) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 116553870114827) (lf 581639) (lf 581639)) (node (lf 11678351522) (lf 1008906378532012084) (lf 11678351522) (lf 11678351522)) (node (lf 14832836821) (lf 1130494775330652172) (lf 14832836821) (lf 14832836821)) (node (lf 1693419988264583256) (lf 1044943974596919308) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805715081) (lf 7822194192156302082076) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 1116992771199664182) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 1103512761596231716) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 122058139484182) (lf 3293455) (lf 3293455))) (node (node (lf 119857237680274) (lf 128653330300956) (lf 119857237680274) (lf 119857237680274)) (node (lf 15235375299) (lf 1008911876090298432) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229092) (lf 7453115184498247565320) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506497) (lf 1044949473497317408) (lf 3506497) (lf 3506497))) (node (node (lf 106113677893777) (lf 1117018059967332392) (lf 106113677893777) (lf 106113677893777)) (node (lf 130306155323533) (lf 8634103163766457532500) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960495) (lf 7969849198544423469064) (lf 7449960495) (lf 7449960495)) (node (lf 3252619) (lf 1044949475510583358) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42334217805837) (lf 125351036928011) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 1053947873035026484) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254830104774) (lf 137999044263958) (lf 135254830104774) (lf 135254830104774)) (node (lf 2056411) (lf 828750302298767380) (lf 2056411) (lf 2056411))) (node (node (lf 29139004465171) (lf 7527091322972686172188) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414197357364863026) (lf 119858981978166) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 53332287299617) (lf 138001998348358) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375389) (lf 7010483408616565243930) (lf 3375389) (lf 3375389))) (node (node (lf 103914386186389) (lf 136347495333928) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630151028807) (lf 119859653066816) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 720650709317632008) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457357) (lf 7969930278730879074340) (lf 3457357) (lf 3457357))) (node (node (lf 1368227) (lf 819749695013699628) (lf 1368227) (lf 1368227)) (node (lf 14027448519) (lf 128657893703776) (lf 14027448519) (lf 14027448519)) (node (lf 202317522370640) (lf 666609712141336588) (lf 202317522370640) (lf 202317522370640)) (node (lf 3539325) (lf 8781623070961850581072) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 94567060045864) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 954857684640268332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085573325) (lf 1130491476527284232) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 7305604284502109274124) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 15033171979) (lf 385055) (lf 385055)) (node (lf 4362444841) (lf 14630469684) (lf 4362444841) (lf 4362444841)) (node (lf 52232909840411) (lf 1130517866014703642) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162371) (lf 8191246162823429537812) (lf 3162371) (lf 3162371))) (node (node (lf 10805747849) (lf 9150449837458353291292) (lf 10805747849) (lf 10805747849)) (node (lf 864796144030826654) (lf 123151745351738) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8302034753247350751392) (lf 1130514570432561222) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440941) (lf 1044943975536443418) (lf 3440941) (lf 3440941))) (node (node (lf 6375858207) (lf 475176) (lf 6375858207) (lf 6375858207)) (node (lf 113813212455107) (lf 15301640264) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355992209000642732130) (lf 7674566185375712411656) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3473755) (lf 8191327237512327004198) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074084997) (lf 126450682626059) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 119858310889516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1794259) (lf 1130525561388253192) (lf 1794259) (lf 1794259)) (node (lf 8121147495) (lf 1044926382410612748) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 954848888546983964) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703188) (lf 1116992771199549494) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956382669815962) (lf 1103473179177041956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 936836688792256534) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 8634058096983858167836) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119008) (lf 1117012562409111610) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504007331) (lf 134705745363024) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 909828290536620064) (lf 3359035) (lf 3359035))) (node (node (lf 10625756950164884652048) (lf 13690830888) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 59928551710733) (lf 126457528238156) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 7674593206973476683784) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 127557308973136) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122313) (lf 136348502523956) (lf 1122313) (lf 1122313)) (node (lf 15704899746) (lf 4832313396) (lf 15704899746) (lf 15704899746)) (node (lf 14967054547) (lf 936825696159399948) (lf 14967054547) (lf 14967054547)) (node (lf 141303956299961) (lf 1044953870201716748) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1204243) (lf 9150359765465805717532) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 8265060179407863906358) (lf 135802505322663) (lf 135802505322663)) (node (lf 1576312102422429726) (lf 101166210834470) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227925) (lf 999903577189629974) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 954857684640038952) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369674957) (lf 7822338327135587500096) (lf 15369674957) (lf 15369674957)) (node (lf 65428391780391) (lf 666607513118081032) (lf 65428391780391) (lf 65428391780391)) (node (lf 3211591) (lf 7305658340891777351716) (lf 3211591) (lf 3211591))) (node (node (lf 15100813457) (lf 16643981352) (lf 15100813457) (lf 15100813457)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 7674737322161552801800) (lf 61030076833839) (lf 61030076833839)) (node (lf 3449251) (lf 8781623061066245931070) (lf 3449251) (lf 3449251)))) (node (node (node (lf 81000834017453136196747268) (lf 918839882200645643) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 516143) (lf 116553870278708) (lf 516143) (lf 516143)) (node (lf 66526426865737) (lf 16845832214) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056429) (lf 7969714097152671875092) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 100066027552796) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559197) (lf 9150593966940080570422) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401054597152) (lf 114361558327376) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522845) (lf 7969732114849716273178) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 918834384642424872) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 123158187999296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805189808295) (lf 936823494652641288) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 891813892429758502) (lf 3211601) (lf 3211601))) (node (node (lf 1859747) (lf 8633895976193365557292) (lf 1859747) (lf 1859747)) (node (lf 14966972619) (lf 136354743648356) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 6124985642184786214924) (lf 974899) (lf 974899)) (lf 105562176487435))))))
set_option maxRecDepth 524288 in
private def p34751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c38b515d818e0304608515b848a092461151598e0a44e63eb86bca24f015412491388d4f43c4893914721ee19dc63e86a7031e06746558ced203e453e2f98ce8a24f19d40388c95034e449a8a3c0cb229e32aa353d0f118fa014c87b91550502028c36986a70dce451c8abc053022d455633b867507da0fc48a9cce720d633928a8c0530239453e063812b184d451e06f80e7228d453606780a2a2970af40fd82f8a2931fe439f5147a18632528a2c0b50641316e33b867520d60ed462d83cb1a45450e06580c7183d450633a8b8aa27f18d415e913da122195289dc675160d44e60188062a197189430c81a321960b9c1904d1f99ce158468f50158fd21b1a3e9c60d0cf640543e9510fa21e1c5a89bc6cf0fce1b12883c03b011d1c4e3418681007600f40c346ad87da0fc468f46a18e261c6c35086ad0d721d9488351358da6028a899c0a30d9e1b4c35086a70d721d84883d10700cd44c63eb8760a25f015402b8ce4a25b079412f512b8d0619f4312861905ce0d0418c5129868a0dfa893d083224b0a2c891c02504bd4486145825ea23f41ac692511d993641ac64e511b80c6000c08a5119807e40d288bc5f31a0144561fa80b8a223444405151138fae1b9a888c6e7221f1f5c369411d81461b4c35386e7023944362f98c388e531ab4394510b8be6321a884c5f3193d441e003837aa20b033c0638c38a1e30a3c87851038fce1b8a880c20d13e5432602990c8a1ff014c01980c521fb018c855c0a321561ae287dc28f00b60b5c11d46f58f961bd287cc67513b943c633a90f0a1ef19d4857828f21e307dc12f50ed85ae0c62857d0ed19b243848578cf121e2091c62390f580b200ec03650f1a1da336467881e700aa42e413090f1012e027c0c5828b06420c74879c2c3064641a2355c7190d561ba408a50f1a1da336467881e72172098433a828b04be00948618ca700e243c487780cb197a432c68450f1851619d412f8021215e0f7c85280b90356351a877c27d00aa028c85686d306461a9c18c8717058608ba876d0e104de42e285dd0bb0e2543ae0ca8114a1d30a3c17350e782e2433a872c6a10dc6045a834c2ab20d208ba871c7e70e251bc63f486f0a1c342e486ec6830cfe19d413c828b21b942be85c86830cfe19d405490af21bf09e486ec1f104bd42be85c80a701520c7419190a101560984341867d0cee19d404280d501a603441da8d43197a0d046238d37215e0b5c028807319e209f412490a8a1b71f9c3ae50d981461b4c353876106f1435e3f486d0a1ab1c040df50d38196434a84ec6830cfa4272869c1bd014643468558700a19f19dc0aa50cd8d421ae403150cb83460cb418e50c981ce431e05186d3218b1a9c3738116a187069c84150c18dd21f2c38c50bf822a018c85ec6e321771f9c35c46dd8fd21b7285cc675044942de356871aa16b41ac23b50b38256311a3e2c7ef0f8942c638d80a30d5a1b5a112c28b04b5087610e801b044942be0c78c8ea15b0aac051872321571f9c36750a98cee19d406782ab0e461a8436780a307c20f8c85150a78086023a852c6770cea0fbc1f590a39a5641ac69b50a1814e427e05483208f9f016c14781ef04751ac635887cea13b02a41a0831ca1370074014821aa1330104810509781a201b23f5c7eb0cf5420e33b8158a0e7188c30c8385080611c218dc6230c3211ca18cc31b01660c6239ec481082e41ca35ac6b50e791ade17c873f0d6e1f6432a41fba1061cfa0fcc1f903f618b2359c6b30fc5425631f8652a12705140b350918fb61cb63f7872ca11319ec27e90890fd9423e0fa802a8ea31adc3a88326a11b1d4439bc7f90e6d422e3c490898fde1eaa843c1b9064d421631d843709161344087845ca1071fe4395504d857e1cbe33d904d0e5d1e2e3ef878a8f331e643fc86f6a1031fe43cc507f83b6149a83ec6fb20f71f7c397507985fe1a5283bc28b04ad41d61448258a0e7194c838c4f9085b1f743ef87ac8847108c055842ca0df00640138368a0db07c41368256a0630d3c818506b87fa0d3c1dc50698e261f9c3915067814e02ac27650658c8e19aa831c2fd0d2941861c38de4a0bf01743258384a0bb1d8c82dc7cb0dd1416602e83fd20af0e142b7c5670ade18b282ac1a509d9414e2dc90518c62152c827c67b0f6e41363ef87f083eb07cc0fa862c88df192c237805d07fa0e12825c675187e41261ff83b8a08f191c3335045880e02e2821c4cb07b9410630d862708e140fe322866aa07b029405681e2a077143c1fc842aa07302cc0f150378cea2d3a81ac05900d940ce20e875d0fce1df2818c3fd076111d623a861d08dd40be33e86810a4d145628d85150d2940b628685030d2940ae1fc842b014e13b2814cc33093e30fa813c47108de192c812501d86924072812c3f7204701741a38384a043016406c806ca03f069428783f909d940761e4901b87ea0ec280cc4d306021a5280bc671072e16d4251867b0f3240563fc87eaa02707dc12b50118c5e19542a4900f8fb61ed63f787b4a01b188c30a85cf09961a52805c671072e12a2804c0ed01e2060a803c0f102a5401631784810cb1195e31786410cad10ee21d843d0055175e31786570bfe0af22eac5d50bae028a801c673056a0c1c17b500183ee0a241214fff8b760f02329c62f0ca53ff620984171765) (ReplayFast.packedGroup 6 0x10928dbc0c500a2092403450c58646462c1618319044e062c0288c9519c601c4073830719c246dc0ad81498292431437951b7844e32540d780a70d0219f4487815d02be06e46378c57168e010c094809107aa149a8c5c0c5044e062c028918b23ae325403891b70dc61ba43f387cb0d721b548ec80a323ba477e66080330496018a8eec0c5014e014414c8063005a00bc62b91db84de023a8ecd15319da06ac1928ce2a39703148e5518ba316475e062818b2397092413e90bea3171a0c34081af044e06140ad80c5031602d402886770cea325403880e7236e1ba437387cb0fae1b5437981490296462c67383cf0769462e038818b0c4a186424f8ced03560bac671919506120e640514227844e06a48c5919719d9462e11381a1034e062c05a80b300a219dc33a91972316338c6559153231a097c130802903e20ee46608ce700e60c9413f9199849642b28c3c5eb19e1458e017803118ae461c63751538cee19d48a948ed8cee19d4432c3490771089e0d388ed19020a0c0d08c79018a458c3128619044e0bac02886830cfa0cf4124832510ca472a476c1a100be450c1249163031623b414190bea23702cc8cc50bf80a2446c3d3871b045e003c00290bea237014436086eb223542961f990a4a21f443c11948eda2c6069c0d0818b00a2462465780c511da018a8eac67715ed474e65b906b19694746028811aa39f1f2c3a551cd8bd632f28b1d1cd0492458a868c0a321a2070a8e6c1a1034e0144341867d18f232040628283067a092419288852397068463c81a719020c940d48c8b2392062c87c90aca39319dc33a83eb07de32148358c82a2c706840d380510592462465780c500c61ae435d87e70fd21b3c37186c704fa069c0c5805122c631c40708116a38f0fac0515163834e068465780c5035234640c580b500a219dc8c380e918b2055c037815b01460fac1f283ef22c6343a8e2d1130de5435e00a80a321ae1a8a3b3c74f0ecd44de89b80a2a387011413791c183e2086a8dfc6d10145462e06280bd1956462c62b51bd82b606f287dc1ef21f545ce0249172a377014405e807900ca46e689c86c8a36f039c08a46b78d6e1f8289ed13d01451cfe33a8aaf0cea2d3c39f833b0c4a1864336914b060a465c17550f984c2463239fc61121f219d4100873f0342439c8db8aaf0412292a8dbc6830cfe09e28cbc6752361103620684f88e7f19b419d861100be465c33a8b4f155e0bbc60182b1236e1fe439f82faa36f18d439587d9057e19648d2c0f508f204d28cbc6250c3204cc8ba82e48e831fbc3a0516780a203140c781bd022a29de88987048c2343e43088c6b14ee307412582491926329464a804903de2dae2a9822094ef049464b46cd8f0a1d3c36648ed8d721f9c371811a8c230cec16190f901ea325c1768611025604bc63b8c1d1942014c01888ed1932465c0cd91670dc61f9c35c80c7194a01941c6838b193e326c2b8902491db0b5c8d246118d061a0407a818319220cec64b82ed21f219b433a861111da247448583252296326412282d71929184634080f50676325c17690f90c2219d431191b708ba0a9c5b58a76a36f324419d8c9705da43e433a8131183a092464a82d719320c945c54b6b81fe2daa8dac1e10a4d46ce3ee8754a36307dc144825ea34b092464a513b8caa31a633d87db0fde1fb2454c1bd0e3b431438246b78fa21c7219dc6b7232a467418286830cfa44ec19e833b0d6e22a48d28c6b0342420c6348025059231bc144823aa34b1adc8ca919d0cee469435b833b232a467464b86810c2219d431181d312ae04bc557845d235f03fc5ee51ad8c32188c0978470a35718643118476980f006401d818902ad0cee35b8677180e03a40ab908302de06a419d513d8f961b5219dc683232a467433e830506761864311812908e1301e35b9195233a31dc07a8c9705e2301a454c6751151301e33a8b07180e40dc35b8675056a0b345578c03227a0afa8d4c5eb191d1ace359878ea34f10b427d46b7a06e19d435b8b068f371fbc3cd46b7856a19b433a91a7180618bc32086b6a34f0ad433a8aaf0c6a19d48d38b8b21f219b417c873f0ff21cac1788cf5192e069c190828f155e338412282bca34f0a9c87c47518ea21cfa8d2c1a12347074c0aa47dd8fbe1f728d0c6d701451e263f78788a33f18d415882bea32b0c8c8ca9036a33b19d48ca8b16a33701548ccc675225a08ba8cbcc951932189430c867518ee0bac1648abd232b19d489d83071715464e15882bca323343c1f68d1ca31b19d48c6518f834e0c828c6c25d04b600940599082a317068487351878cee461a8c4c677005e00c462c8c71230f03a40ba8156a30b19d414983fb0bd5460e31782b10d6d427605380d7213940a68148c1ca3030fec05c517f880e13b28bed16d0641454e1f783eb22a545ee1258cc0a20f03448835179852645de33a85eaa2eb03a4861517383de086a636c0a7214d314e6369173189e0574629517382c6057c6354c6d98da32440b08c54a29718d48a5517185e20bbc18c516f8cea179a8b6c0b50bd545ae19082ed063945a665b818f1909452e158914aa2cf045407380e118d5316e1f883ed07ce0f7c02c8c5b18ba00ec84b516598b600bc03150ef851619d412d825f04c2079487751638cee19d41da8c5b07764586017807aa2bf)) (q (ReplayFast.packedGroup 6 0x98414281e503e20b0c1918cd3048e41a2162d197093a33b48cd8d4707da01c40cb8051050e028c36a87cb0e961284607866d049217c417a8313206e0b2c162859b0fa50bd62f88071032e0a1c17a81ed0ab7157c2ad87d2a39b15841bf51ab879e0eda866c6a719c1127633a8677093a41ac8d54d1da1ee3472606c02f00f91276866827b2336127c852819900e2014414591971a1e339c06380a30daa1f2c3a5849d06260b24872449da33642940388199219a09ec028849f018e465c67382491a6e0a2c68791cd181a127433682f503da15648128d1e83db028c36987d70e2e177411981ed059617c43e950cd818e43328e6d19b093e34bc2f98d36a19b466c24f8d37214a066403880510cea465c12f8ce703e20a1466580a3048e00cc86686cea35b0f8402883452359472602891ad87120dea8d4c5590bcd446e88d80a2a3370a3433a85eb23331864311840508ed459633a825f00421a0c33f867504b6097c05c81f122c9462e028838906f9461e057825ea2ef0a4c2f5516581aa09e28b0c675051a097c014867708020ee288fc0510cea34bc8cb828d0192447a8a9c27b0bd545061fd91338cea44b614685eaa23f097c1c48ce703e20a0c665911d8146091c019911b8da644e403346d98db2028a872cc8b093e3212865cc8f07da3212851c6770cea428a26dc4f509b542d602881168293465c0a44d2b8cee127c4a14c6f858608ea636c05122650b1e16682c70fa531ae15088a9854626b2356c6ad1a560fa469b47d58d9e028a3a4c6770cea0fac1f7911c8daf19dc33a83eb07de343c8358d0c8d571aac142828719c51aae67882831a39175688f8d32844f0c945bb41498baa0524113818b0166014433a8c7718fa322c038912d2392097c01481f118f6091c8628c8f050a1aac06385dc8d5702d405685590ac20e1464145dda16208c22eac14918fa09240a48c7d035632040d28c790c4a186417580b5016619d42ea91950e3a46a4896822718ee01c414180c5031602d402885dd0e361e9c36b86c101460e641f383f122ca32122eec283045e0c1c4cf45d5829231f489681ab19020a0c0d286250c320bac02885d5046244b41138c7700e232040c586830cfa0cf48ce90c5191e177463745d580a205240d58c81044e31dc0d28c79018a01c4312861905d6062c05a80b30d0619f433a871b0f4e1b5c19e919d0baa46a22ecc6770cea0fb41f891d282931764355814905920924141818b0166466c38b87d70e920c420a4c5d9049222a40a485d901661f5463586ab18d9328605985ea98df0a1402880c701461b4c3eb87170462174c8a04c6d844e3264038818b0166014433a80c704fa431468e83f3215a098412d48a9816605243ea8c6b0bb2432c1248227192201c40c580b5016619d406391cd07e643ba355c149044e02cc45487d50d5632648658c908fab06940d58cae8d571764124814911520c8c3558caf235a33d2306c7ef0faa1832355c5d9029202d4059867521960c6416186ab050a4732355c05101ce062c355911a98d734648658cba915317643128619060a0b24175824913111af628c842a8bb3052411380b30cee189430c86750c46325465590cb034a0bac6718ced0bb21af438ec67723aa0c1c5a045d9816602d433a85d9230d1ba633b8b768d7b127c85a8ce68bb3052465581a519da02cc8658ce3050e454c1138c9500e2062c028867504be096c0f882611982031c8cc414982921c742ec81af016a02cc33a912b0bd61a9a2ecc0c500a2176438287d70d7a1b9c374824900c51ba60c580510006045a2ecc0c5031601440de815b11521b8c37487e70f961ae439186d50e320924031802d00020014017818b016a029c059867504fa0aac051823104c2176404785eb18cd22a60c580c5038619f48eb82c306321a0c0d783410356089c02888a9194613cc650811701c204a463548a983161c960738116835b0144123803300c505260c5814923960524113871d018a325467180e71152459c3928c568293089c38e80c5035a325467188a918ae0524392c15b02ba31bc3928c6ca18b02d405991768e4b0984028826f198209fc12580330556018c187d1390e4905261138c950e3a03140c580b300a219d40de81490e0e0c3c3e5872704be096c0f882611982092c15548a9844e3254038871d018a062c059867502be06f438387cb0d96096c130802f00f105260738071029106b611380c5031601441648c9901ce06b40ad88a8835b089c1648c9900e203140c580a700a206b48b08d1321ca00b40178c59011e024413083cf1a1e092413e83e121591c7606282270316029c028832323160b0c18c90c505923264038871d035a458468990e5005a00bc62c8091079e343c124827d07c246de8558068a1cb089c64c80e7018a062c028806521ca1ae2896c0b30cea44b20d6c1af044e06b48db91611a2546de1c4838d1a1a118c68b5161844e32640738071018a062c05a80a700a2045c37187e70d8a1c048db81bf09de10941dd83d522c231628dbc0a702ba057c6388c5900860f54048471d844e0b0c18c82c91932039c062818b00a2056c8db871d037d46de3418681035e089c0c282c306320b2464c80e7035a062c05a80a700a213bc08b86e30fce1ae48db91dd1a2e118c686838923b1477627780b5014e13dc8eccd1307aa) (ReplayFast.packedGroup 6 0x465c80f8cf1067a32f4124832513451c960f681eb0cee19d46a183f107da1ab48358d2e881307b417ac3df226507b60a381ed05ea43c4392867713a10bd60f581ed052646140a4832105860c7419180510cea465c85c825f19d209840f2824904fa41a20f6d19703d61024038805105ea1aac05186d30fae1b9c0f681470e4719dc12489d0893b028c36787e70e4619d468f85dd0586079438e825d04c20aaa204c197031a41cc69142f5a28207ac33a8ce91a260a0c146825f04b6065c0f2826105e907ae0f583e307ce0f844cc874b214507ae0f5840909391c9612490cc893b465c0f58cb50be607ac3558d4519e10bd6038805101461b4c3eb8717028e0924856822f05861c720f5c1eb02920bd41498321093a301416b8cf6893b45e40388407080a33946928249033243ba17ad19703d644cc03880510cea02dc20384051a463394686828301461b4c3eb8717235212720f5c2f503d6102687885f3215d07ae8cb82f503d601c402886ab0e4a102405147258da61f5c3b0872485eb44cc0f5d19703d60bd4204c19719690bd60f582f50d560a0485742f58cfe1a0c33a80b7081607ac12d825f03e209e4014837300e2014405186d30fae1d8417a84090be631b469b42f58cee19d48d541eb816e0524028840703d6027c0cc8d2319da0c74190824906460b0c05b867504be096c0f2826120d107ae05b81eb08020e2403880510cea097c0f8910f04fa339c66080330496019c35c87e70eba0bd2887c675016e052418e832304b60984200805101461b4c3eb876122de42b42ac8249235a339a0f5c401016e0e2403880510cea097c0f881eb19c6331413e911c83d70e24038805104fe07ac05150cb81461db43684cf7880a33da81bca770385348e0cb81991a31347e88780a28d5b19dc356901d1a45321e0af8d2a981f1d7c3b6c7e90ed91c9602883890e49266633b867507ca0f842ea472586e60de41be8343068a33ac68f8d3685eb46a48d642c580a21c920f5c0510da61f5c3b08379032e01c41a282f4828f031c8cb8999028e19dc162903703d6303c80f912b051605248b54c0f80e219dc33a8ce91a46321c124906b032a34bc1f690ee83d740dc2e8814703d619dc33a8d0d181e41ac8c8503783d6447c68e4d17a2f234724ccd19703d6266465a4c0f8d5607ac03880511902039c0ca90c69333303c33a915303d6303c0a386770cea45e4686899920d60f846874999828e0b140f5807100a2338c686824908c6320468b8195071a46da0a3c2c50cee052460784ed03d601c40289037028e301468e90f107e2432c83982810716063405186cf0da61f9c3eb86b90ec21c96032800706f1051e81b8373181e07ac162807100a219dc3108619223e34742c383f10e4a0a043b087d70da6028c0c6814722ca407c6558561049226628b2c61906e618842c38ce90ac22d32839c67720e5447e6079132a197344c2838d16a0e7344c80f8caea06f303c0f591331969332624383688e4b0fc41b98677029213b40288cc906860d146758d1f0e4a0df2675c6770cea0ee2664c3f10cee0524276805106f20dfc1c5856119d5303e0f582c5080e347466485f3181d33260f582c5080e347420183f90c4218646648d1321e233a42c385610492276a664c2c5080e07ac65ac5f31a3907ae06381ea981f0fe42018d22981701a48ac81c2980b19d460742cb832e01c4165472587160e2469885071a5d156e1fc84071a8507ae16286770cea156c0f5470b8cee19d42adc3ff10c907ae0cb82c50cee1d2c81b81eb07ce0fb469791972196407c8aa82c9239632da0f5d197206e0a1c038819700a2028c36987d70dce0b1488f81ed03d60b2c64241eb858a065c143807100a2028c36987d70dce07b425081ea83db01443928c7c83d70a1c02880a30da61f5c38b86cf0fce1c8c18286250c3219b433a855b015e1c2c23182eb0492302c12e8261055646542e985dd046607ac1648c0503d9302e36987d70e2e014401481e504621564839470b8d9e1f9c39186b90cea0924385826104ba07c40d68cc88e170a1c33b82ab064a17cc65a901f1a45156e0a486830d0219dc33e867f0cea096c12f8261004207940f882790ab6100c27680b922ca118c06985268ab71b4c3eb87170d9e1f9c385828700a219b46058cc9049200cc10a8213046208bc2dc82af0ab5447e1438071032e014405186d30fae1c5c3b08373223e339c68f82490462004c1bf511f80e2014405186d30fae1d840a48677068a447c8b380b709da0de41c5838919d733ac2838ce8a2cf1b3c3f386b900a219d412f81f123bd447e1a2805101461b4c3eb8761239940de162874b060a19dc31286190cea34dc8cb8cf1206e0f841cc8d4305d6323c80f919501ce0b2465e8abd028a459a81bd19719e20c143558d45832e01c41658c8e98db052433b834518da0e2c1c48d451a860fe428384ec98db01441bc4c0f852217aa3a5c407226517c6124855f859242fa24ec0510cea3394146825f0492079411842f5a282447a165c0e705924542162d19b093a351c33a8677058a41ac69283f100e2465c67682850ac2031c1658d19032e465c67682f50cea19dc8358d25049231b217ac6750cee41ac6928389203a34f2162c0c7233612746a38d33058a3464165c14900a219d48cb828b217233b412f8321063a))) (q (q (ReplayFast.packedGroup 6 0x4ac0a3910c858f07ac163814705e90b1e16381eb028e127463b8c3e858f19f4341833903d6189430c82eb02561c8a113c147216507ae34186250c3219f419e81eb19ce32dc19282eb190a0b2456641eb83d602cc33e8683067a052431286190cea0bac12d86ad04de089c6558c7919520b241228988844f0984312861905d61754250827f032e01c43368325019646741cc82270b3616641718c0918fa0b1c56642e380aa42b41228acd059231ea113ccf119b2015412290ac83d719f4341833d029209fc0cb8071028e19dc1138c3319ce34dc65b8055064a032c1718d3303d601d42ad84ed0bb21c1c3e586d518b6028a2adc3df0e9507ae65b86830d0231740c281ea85c732dc0cb80710cee42940518b7716361b3c0a287e70e0206f2113c67d0d060cf40a48147044e0b8c2ad8717183d156e13f819700e219dc19280cb0ab633c48aa881309da176438387cb0daa028c0298c7c902733c41fc914e8ab7032c192819700e219dc02a855b07da028c36787e70e021d2c2ec84ec8e97015433a80b707f2096c130826f0be642b41228cd08ab701540658325032e01c433b855b09da176438287d70dce323c38ec0e718d9176627781c28ab7015433a80b70ab6096c130826f2152091466c42e384fe1a0c3408677030a1ab405b84ed09de0b8c6558cbd0bb231540608c6e85c7065c038832501961c7462b815f10260b8a38ec19700e20154171815f18ce0fb460242e38cee19d462c42278cfa1a0c19e82e3044e1c5e06890f4844f051c33b8c1f2052089a171c67d0d060cf434081850e3a1a0c34081850e2e32ec24f8d2b05c60494629471d864a12740f58c628e2f051c60f871d187d1ab6341867f0cea437c12d449d8c4a186435641eb82be24820a4c14703d643140a482f5990e30ca0a4c67f0d0619d4146825b04be07c413c81eb01a6008413f819700e20bd405c83fb080e1014897849d02560524171449d851a19d412f81f1028e309c814910522b646a424e41eb851a19d412f81f104b6098413f819700e207ac6738ccb196e0154122832501960bd485641eb8cea0a348b6867f0d0619d4146825b04be07c413c81e50042098413f819700e20bd40f584070172034465a41eb8cfa1a0c19e827f032e01c43408677196a034405c83fb080a148c89781eb19d232ac3a58cec83d701c40cb827f11da1b4c3eb87170cfa1a0c19e86250c320bac2ea849f03d6334c122822e996b051c6138c1f2286456c02a83252159321e0958cf89907033c1f280a298ef04ac6824c6f859631e262cc1c1123a245c38383992279314636a80a28d5b127c3564c0585963142171c6830c4a186433e82e3067217524ccc4ed091e149a476c83f197234f406591c6907f0f848a6474b864a127c27a8b708e7f04b42384723828e19dc6138c1920520b2457b471d990e3042385c021003601b2355c3f7017110261fc80b883db44dc03e41eb893e43941648cec8293127c6824147a32e07ac0a486770cea051c8928158828f07b404b809f03d6051c0a480510cea325412490b90516097c130831d0642079487941ed818e465c0f681490cee19d42048159004e32d41dc440983da19d433b906b03d6051c3108619192a326c124916121ee161c1f88561107e43ba0f6d197018e07b40f5828b081107b60f58305028e327464a81ed07be0fb468b41ed8492051c64e807321de07ae0a381490cee19d40f58c9902b2009c0f68d0f077202dc39141ed83d607b48cb8ce28be3014405180510da61f5c3738c6f022907b6039814703d6320464c8677029205640748c71219e056c0639189224e1aec3f486c703da06740c78d19195e41cc8738c59077a01ea0f6c1eb028e320464c8677029205640748c71018e449c35c87e70dc6037c85a41eb83da07ac2f886750cee41ac0a486190c461aac4768147194e0fd488445f1880230120f5c1ed0be21c2c0f545f184fe19d433b81ed20d617c467280c70492320a2f8c1ed0cea19dc83581490c32188c2f886ab82b2009c1dc83ff08ed17c68b088ed028e0fd41ff8999193d07b68cb81ed0cee17c40cd819103d6323c63c901f221517c60f686ab018e17c40f686ab18ee189430c82eb028e1cfc38e83eb07da0e641f0874b1a851c768c6826100e619dc0a4815901be433c0ad80c700a2028c36786d30fce1f5c36286b90dce330438e916300f2315c031826f22f51c76039805101461b4c3eb87170d9e1f9c3628261028e1cfc12490ad0ba61c742ee8233072e00140f382c900fa31ec1378c5098ef051c6538c9d192a01cc1f68d1f033631da68fc249018e051c39f805118ee0b242e98d1e9a470c940de4d0d816e097a0f6c1ed2265320e2af8c828be3339c2f88c8499ef142c2394cc180a2323c6368cf0996b02dc204c6750cee05242044c6d859204524ccc147194e32542b083730c3218842c3828701920f7c02881eb114e028c36987d70ec2462a392d0db0d711c8e0a381490cee19d464c8409a24605620f5c19b033e322a0a3c1470cee27440f581470cee01845cb41ed880e46620f5c14703da07ac20490f721e21c8c8aa46e98ab24092356c2eb0bab1c7437441eb83da07ac0a386830cee19f433a8409214a1c943a583f107da175480f86ad067a17648358d0f0ebb0c9437445d58cee19d42ea474b8d0619dc33e8d1d1a8e) (ReplayFast.packedGroup 6 0x33c19f483f83324322336c0510cd907b603781ec8bbb01542ee48138c82460a3fcc05d20ad1a8602b86a08fef063c87f446f88de11c23fac34f20b10b2e14182ca8fe701bc8dd47ef8c6e411a3f6c63720c9156e0c7855a8fd3063c85a47e7831e472a3efc3e323911f5e0378c0c8fab19cc8a547d18092086a3e5c38d20c11f2633b904a80cf0144033406380a2018a032c05100c901a602880688b4319bc2d045a38cde168a2cfc66f0b3d1676337859c894f19c425344a38ce2128a117c055045d01f6037807c80ff01bc03f414b80e2052a1bdc05706f501e60378078873b01cc1ce437980ae0de21bfc05706fd0df602b837c846b015411a423180aa08c2119c0550465046602981188237014c08d411580a604521cdc073073501ee037807a8f8710547ff42bf8c6a0afa160c635058111463198450889f18cc227444d8c66113215ec63505791956317865485ef19cc17b44a98ce212a2252c67109490bee33982fa85f319cc17c46598c5e1962225c6330895152e318854a8a8f18c42a345498c62152239dc7df0e751ede3ef87b68f631fbc3f647758fde1dd237cc7ef0df11a963eb86a48f2b1f5c3ca470f8fae1c3a36fc7d70dbd1dae3f387d48d3f1f9c34f475b8fce1daa3acc75b0eb11d1e3ad87468e6b1d6c39a47218eb61c8237fc75b0dfd1ebe3d887ae8f431ec43d0478f8f621e3a3bcc7b10ef11bf63d886fc8f831f443e447bd8fa21f023bbc7d10eed1da63e887688f731f443dc47a98ff21f0a3d3c7f90f791d3e3a787a88f0b1d3c3c247118f4e1c423d2c7cb0f491e5e3e587968e0f1f2c38346a38fd21a8a386c7e90e1919ee3fb867a8fe31fd433d47ed8fda19ea3e9c7f30cf51abe3f8867a802b1abc00a46a98d520052352c6a500291a8e35180148d3f1a7c00a477181ce014c87547618c6a464a3aec637207d1d3606d903a8aaf18e42ab423b80b608ea121c05b048508fe02d823e847b016c11e424180b60902333c6370ccd117631d845c897319dc25c44bb8cee12ea25ec677097912de33b84b6870b01741c245ad8cea16b2335c6370cd519a631b8668897f19dc25f474b81b244623a4c05b20011cfe0a38c468e47051c61f471d828e30f238dc14718711bbe0a38c328dcf051c61846e3828e309a36bc14718451b560a38c1e8da7051c60c46d1828e304a367c14718391b1e0a38c428cdb13dc1c68c0a8c23150401545d9818e449a2eac3d70a2912860cb84a114ee06f22cdc0a90bd912860cb80550e3912761af8112867f320c27a86cf0fce1c0415181c286771e9c3a643378d0e1a4c19c42c7867e1a2419b4227833642fa08bc74f0ee1028e3f386ee80db089c67c806d044e33d2036d197022e04fc3128619044e0b9419d867d0d060ce403680a30cee068487386810cfe188c163849d07ba407c39f406d844e136c08b84a100b2166c053806c8b37045c25080590d061a0433b90cf02b203a42cd439980de0304131803700f1089e08b8147044e04ac6198c2d014701cc0d090cf02de056c87381470cee30648ae8c11182609fc029819b006a43e403c86c70fd21b4441f80a318720fac80f8c3e844f465c08b8147044e0e646408c2d1a1e338c657818f0942049403980cb04fa31c407085d5219e06a468c86d7218d17563408147185a0164341859ba12e06221ccc117044e051c1cc8c3319ce45a465b8c850942049416480cb064a31d42ad81310dc634c43f38701038613dc8108d2e8733045c312861905d619f4341833d0baa09fc09f833b044e01cc1cc859b026217640cd866d014e02ec30880a28cdb045c312861905d619f4341833d0b36128481a4611844e19dc867815902b6037c0cd86cf0da61f9c3eb87010dce04541648cab228e348a2eccc790322032c19280a30d9e1f9c38081c3037a3224279815b191606a4867459b8baa04fc19d839900e609fc11381470cee309c8a18c19183e0b240cd832501461b3c36987e70fae1c04373855b182603a48de81568ab7038408a449d893a1752163c2c718fd136e0a38c2a894300f434186810cee301a24ec39715c50b1e1648ce0844f014c02a8c7c822f465c08b41eb83de08820a4c0a30daa1f2c3d284d8822f052408b8c97028e04ac60e4149822e325402a8c9d00e6326413f86110d0619f433a833d1922064419280cb0292089c65383ed058e07ac85682610ba609740f285dc858f4424653422799323254308822707321d72113c0cb0322015403980a30da61f5c3b084070cea179465285590ad644a464d4149822e326464a827f1922032c64e807303220154651874901461b3c3f38701064a051c60e8227029107ae0a38c1d01b2091488c8c928293328c64880cb193e13d40e141178292045c67a8147025630b208bc1491a1e045c0a38c2d03d6089e06c80590d0619fc33a911900da006c01d827904b907ae68e85f31a25045e6578ce304fa051c61681eb044e03641639119198a079c08b42e3851a17ba08bc407031a015433a85e50ab208c4640871b01ce1e9c3758116858f051c6168059048a01b401f8cc4844f101c33a8ca10d0219dc33e899883d74504657818d00e2032c02a827d1a320fac05186d50f961e9424f84db1a2505260a4867703d60b1c80f8227222e05240f58677058e407c1714227844e3422171c2e3044d0bd625087d285c7)) (q (ReplayFast.packedGroup 6 0x17fc32a520b83464502873c5b908f6439a836c53520da16b287ac557009a43d2904c5c300ee481e3e98777078d4816327846ca1d741ec3db90eb057d480e343868507460f72602cc050f8516762e985310b39480602380948e5f18d439751ff882617da8fed14b09f547ee24691c6a3f307841a051f789a60f7273bc5bd0f6139b673b8e6d02be38028faca77038547ce15f91f18e6a1f9432951ef8f721cc28f6c2af057d47ae10491e9855e44fa872c4c921c90dc61b8867a8e5f1cbc3b051e78fb647963968760a3c7190489dc62f227547862438526a12f18bc23e87f10d5e1e3c84b4e6588621132731ce631bee057c73251df889a0afc8eec7350f21476626a84a48acb159431651d78fa61ac42fb51bb85e2471a8ccc7d30f72151a77bc5330c5939e633987b09c5319cc8cc4e1d9c52387235ac6410d6938a68dd8e7902c238a270ece1d1ded39be39a8e6ea3ab1f6c3c4844a8d6b0b4432986b50fc9474e158904ca39b10fc25e51cb805e01948dc87d6a3931ccc3c7844ea38f191c33450a5a14a1aba8e2d0f3089546f632384910d3219a2737c7e50ca9387673781631c3946ee0ae815f1c0546de0b08e30a3670a248d5c1f7047946a685e8114a33b011c049519b886e11c42398403204546662db87eb232b452417b519383fa07fc316519183de08f28c7d0ff060202428c5c34b086e0da234fc05503ce1a7a8c4c3ed068a15841bf518380e60fac3b5517b8182032c6a65179834e05428b7c1a5017145b61fb8426a2d707c412b51699c9200d474945d7864e1d4c3aa872d0fba175a88bc5b9222d459e21884a4a01f152c8078654a2cb14b42a451638d621f8267accf506f1457602e8474a2ab036c0698e089a330f8c1c48d1906f9454e01783bd00f5453e24f839aa29b10c480b514b8f5e1fc2654c0bd005e3294287842502b632a28a3c0c907c2431a8a1c01b00320aea8a0c28b017144f62778482a26f03840738df8a26703bc0ac512f8d461aea863c053218d44ae0268b6aa253013401551278a7a1934316470b816e02ac385823ca20b0ff48825111831e444408d5125834e0a2c18b511fa0f61d5288ec4d3011a062288bc52b0a91443e24c84cd0a4144360748150a21716fc1e2506d851a41b2884c6330fa5124e24990ee885303542145105869e0e121b8c6ff02d50d9e1b3801d06e143fe06a8092a1f3011c1e790f586920da2879c78f0fe143be261843908b943ae3048546a1cf1e243da85470c0e112a872c437090e117286fc5bb0d5d3b7e2dd8ede8b4316dc3f587a90b41435632784768f831f4c3e085a2a19f10dc22e50cd8752338a862c74320f6467a860c64f05c942ee29a85aca17313141d484b6a16b1bf43f850b38c9e122c23850af8a7200aa854c79d214b1e2c22650a385160c7284bc7dd089a17f43295073882a16ec1e150698a7214dc01550658bfe194a830c47d0895416621f84b8a0af46cc19341d9890e14820e5c1d9039602e2825c10f08b9411e07f816aa08b1f043e9503f8cf617e4329503b8fd640a6158914905f51e7e3bb879ea0030ac417d4fff83e2096276fc07300de3b7a6a2c0731a893c5e63486529dbf10541e14eb980e201bc6a3c1b902d1351629685a29a8710c42544d3d8516463a3b2c0550eca44c485b9135001608c269bc07307da1daa699c0d3017134c600c821a9a5f131425e4c93837a324c03c4d2b808e0242692c0490441348e69281951a4534966928eb3033a3c5a692c19b032e067c75c4ca581b63292691c199032e3b7a68fc37b1a331c940334409834a036c2044d17806a014c05f8d0f0ab6344e88186c49a1f058c03c4d098c720882682c53b0b5933e6266818899eb1c940324cf18982132c0a98019012133b601d80908a4b13a421f84b68a3f1494343851e99d301e464981be99cf010481a4ce583360b2408a4ce3887e130427084b699b303a40d0816f02a1334e0a8815501e212da668c0b7084d18462a18610999715cc2bc862c86a7134434a435186a60d443164cc58a32108a660cc1f06d132f61fb8384997710c42514cb983ce06b485d822e996f0f943b54cb58aa61652657d1b900f520fe1f7883e9957440c86a4ca9877601ea652c50f03c5328e2678694994306ac6474c9f89ee107264cc04d06d1325e0df807b192740543814c91983e0db262cc40718b1323e1499044991714ec2c24c8985620bda643c2c3062d3216267845c990700bc0314c818052088263fc4f7037d31f68ab90c104691aa682d86a898f70fdc21245d581a6175263cc5590b250cbe197869498ef01a4618cc310d7131d61a3836898e300a41b54c6f8ed61b6435c876700ce31b6003837894ef29dc8ab4c678ed64352631c5070855316e0ad811298b30a4c2f64c0ba2ae47140a546db98161b6a62bc261012531560fa822298a710148114c47832a039c8ab4c43a0b6455a61fc5c70d2930f62a9836c987301e4619c6c92272018a618d1030fd130b606a83d5012530ae1a3836c984f1b248899156984719ec3ac8326983f0d3460ec34b0c5930660cc876a9827018c85e877084ef011413b83db0125304633182f2981b0a4c18f4c0ba206455a604c7f10f5e13e2603c0db084930163bc87f0933310c422548ed8cca164a2eac42b0baa109a174c64f05d50b86170861f05d117c602d85f0867f) (q (ReplayFast.packedGroup 6 0x3aa436880591ada14042838c288a0335b436880590a0230a60948dce8a031b447548d6d1c8e016c02c850b0a0214247398129092a136c6db8d7b185236647a286951df2362c073827d00b2008c00b8369077620040668d7b031e0f8c8634e739ada016493686d09c8f35b47b986d09adb051c75486d1114a016c01180171c8e141c28585010a1239cc0628129092a0db47a286390d2a3be47db8ed31e163e0c0738fbf187a35b47b54fb7802e031402e805b003e0e247688fb11efe063c61e8f69035a1afc3838c5b037d3e4e8f8919e9e8b008c00b836d0b960da2739c05d02523d041c48f3c9c8f391c09481231e89391e02e8e4702523eba723c3891f26144c28b8487018a051c02d804f0046005c1b683690c72172c1dd83c907aa1a540948ef91e1e3e1c76b8fb71c8e039c0ca8e729f2704a47de4f75848e3daa73ece7d1eed3dce02e80590252371a757c5ff057d3aa6452889c9d3f1f6c39691ec9acf017402d8f9324ce3e42639cf75071a3dca456cfe9071a3fb2368c8a5115a017402c8d691ace3a6c1c686d120aa017402c8d691d42016c7438c3d1cfa3a02368c8ad00ba01646b48d671d363a841c68e9d019231cc74f8e6700b63a1c36888a50046005c28585010a1239ec0c78495187a49c41b68e810d2a151401981e7048e06b435d86bf0e1a1c1c10a81bf038609840ad8323060535c602e80591ad20e3474e8023002e33226b3c05d115a3a7c6b39248915b02c405288ad07120e2c6b88eab1d4e318c7574d71915a22946b892491d514a2e12488389d530e247548e2b1d053aa602d8e891cfb091c41c4d71915a0e2c1c48d709ce70fa4114c15f045135c66b8848f1d5135c6872805b09c2359c7348e891d4a30f42858e83250639f473980c501ce35b661881ac9acf01642838d638a1e04d2456c8a500b235c4456880300b6358c6af8d65015e02b402792ab249235b41f183871ade04bc6b080cd251644446b392af85860c82456c059115a4ab62478134a557016402d827d1ac522b6285850f1ade0e1c6b648a580b213bc20b88ad114a4aa69248d6ca54f1d8c898905b226a00248ab48a589de22b420b80b1014a017402c88a50856377a952c52d0b661522452c8ad0162029421588a4a54714cc2ab52a18c4e186c239529b848a370a452c41724ba02c4057805b00b236fc9508ded09024a6c45285610bda37c2950c059082e49b60948dca99fb12cc27648ad99fa49b409488aca52f0ddc11848ad882e22b41c59071252d4a7e2958546a53b0a0c2af5297915a0e2c94b926d082e497405880a500b600842158f9b1fca3ddc12388409fcb154c69248ada4ba3f9424088ac9fcb105c7f2529b890211ec44992998c96497a7f2c0b1014a01747f25297882e4a5c94c4fe588563f9294cc0b1014a01742158fe8a52f0e2c9368cfd082e02c4052812908563fd2936c41701620294936929588563a9a949c72d058149b620b80b1014a0174936842b1d354a4626790cea4db105c1c5924924da49742ca526d80b63a2492e85531d06091c4209071a0e21962925c023002e18ec31c836c99fb105c05880a519fa10ac7474cfd99fa048c20b80b1014a49b402e8417016202941c5924aa4fb3f141c58fb099fb016467e813aa4db10ac7dd4cfd882e49f402d8023003e005c010848b249233f47de8f831da63d047df846508be03140c7836d187a15347b5862d035a1ae4881811b05860aea61ec023002e30f2928c24924a1492e2158faa9df3007c00b8177022538ae2a9924a845301bc017807b0d921b1489c91130ed6018c11481149c3f387c77c81611c55387e0b1815d1c3d41560588059091649b409a90ef20a94a3e3fd876aa51b0ea42d6528b85920a0c8884c7998f20dfa944c35f0b294a1e1a2839aa50b06548645283815a007c0ac5281815e02b493fc329063d49f605880ad00b219dc2768722a4f71f6c93cc72d0579372610785c10a95354e2a8836a9003016403780731002354c1e78dc89a3f004c0028d1ea4ef01646c1527580b23692939c6b921b60de2938c023002e15441b6526f8b9a1a52936c05d00b237cc1c48feaa4d706b435c822d0ed549a602e805b00b236ec1258f5ea4cf017402d8059070e0e346dd526580b601646df824b1ec1445e88b9263a3de0af27fbc0ad00ba3bac7f282c90ac23f4c6068ff6a4c3191c92fc05d086e11ca41ec561048a20f292ec49124b7457405880ad00ba13b4323843f08e5496600b80210b96173c111511d8602447292bc0e1218d49562638694a4a747748cf525180b601646db824b1eb9493e009837ea49b14cc2c2524b802e008411052498162029421542c58d7e1d8c1c482c4a48f42f408d524584fa1772350c6a10461490e8468326a483079c91fc285046148f62028384a47715c48c84f3984923ce291cc0ab015217ba91bc3cf246b0d241d852338502030489a523181a605c4047435788820d5c316522f814a0d24025802aa45b066c08a43a1898a0e842924c0b832a039c0ae8c0aa457415c32c522982ee4432913d2210c594896180818519f2488e0748158a44310042d283570765487e0e59210a43b01640f08134a437016c05c47998f3205a290cc437242f193c31650638d36418a90ac52d0a8d484e327920ea3bf17f42ff91dea4231334291520f887e12dc8828476a41b) (ReplayFast.packedGroup 6 0xc6c11483ef00b6106c26e92491cd23a240ce83771c120f3c7518073009e22021bbd249077602f4017805b1d12013c00b8021049209f41bb81ed1d0609843fbc553043d137605880a52529106e02c92a8867f0c6c11483ef1aca38e402c8389067e13d40978d60867f016426e841b067d137603780731a960f3c6b5433f80b24aac6af819d009e137436c42299aca38e418d805d0452325c74d841700ba01646b48ea11d8e1994733819d07ca032402d8e87009e0cfc7549135227216542a98ece867f017402c8d691d423b1c1f28e6700b63a1c01180171ce239ec19f836b1ae2154c4018e81048e1fda19fc05d1cce01646b48ec7033a032402d8e8709aa013c1dd84c5067e38141e78e99096e460c21c86b9187a3b3e0d68e80867f017473380591ad23b1c0ce83e50192013c037802f067e07b2738c49b00ba01646b48ec71cce06741f280c9009e0524052805d002e01bc03980711c0a3a647388171079e0242763c05b00ba09f47434ea98162017403780731c0a48dc74c4c979aca04a471c46b38d661962114cd651c720c6c92481290a26017428c8023002e39ec664805900ba35a473380c5033a016c74384ef09aa02b402783bb07920f5474c8e0507d600bc1148e7119a6056c64b4229818a08a26b2cd651c723a3e24792489d1b14649244d659c72017402c8ea908b2359474683891d1d3aa602c8e390636016c0278ea907de3b1c7478dcb1da63e0c0ce8fbf187a048c7b58f410066091c06280630d72436c881811b0fd20024008926b06fd3b1e18d8ea900b238e41c48d650246366427a848f113913763a784dc9d5338e418d805d1d1a3eac0918f3d09ea016402e8dc71f6e3cf2723c62b0c3e11da114c0e7045138e618d8d3989aa4572452c65521220afa440c0c7049209f43b590c70d72000c031481f8d361a5419985208fff0174723851b8a360e2c368c3891f75146e7d6850d871a3eaa281c0590a02140c1c38dee8a030e2c280450380b237d2280c3891fe90c6e3688ea91fda0c6c281838b07121b4475485010a1a146c8648fba8a371b4475485010636140c1c5851b103e017402d87ff24fa3d6c7d08ef3018a063c3f3824904fa157c16192811fb91ffe3688ea90a020c6c281838b0a36207c02d80210ffe3b047678fe5049209f4763838b00b63b3c0f380c5015a013c9148eb700e206340d686b921c64a5c3b547ff8da23aa4280831b0a060e2c40f88a500b6008406387ff1e6e3f940c78f630066092c03186bf0e0e070c19183251f1a02bc056805b24520c5c78282c31825207e28781211f851ffe18d850307161404368880507760f243ff83d504c234e444080731cb11ffe18d88050ffe207a6f2c5c1041e35b61608831a3de152a3ffc31b04921404368805902761ffc418481f8492207a69cc27d04920e2c01083bb079222047188e591fca0fa43fb8e3491030924415c0c7005e20aa28dd24b0a1a146c0a38c290d29146e1c58389028e3fd469c86950aa23be47a245038da23aa4280831b0a1a0174281851b071a47c47d5451b80ba47c47d645039d521b44280831b0a36143c02c85030275201605880a5084d140e18d8ea90da2140428d850f0a0614340a3805d100a3d44693888118521a546b692811f9d35b602e8ee500b63e5c619c2c90fcd30a605880a51851220602e8ee500b63e5c16187e69087193c8cd4805814a02c42138ea90da2140418d851b0a0614340a3802124963f941e986950ffe20944028301103e20c6151883090770a8c44048058da21ffc00f801702260d7c402482f904a031c02e805b1ebe38e40198263105730cc3eb48058b2a0bbc4024825849249a2402c825106220ec41585b921d61d0c801882e8fff007c00b82ff05e24a24089451b8a1a01747f58faf071a3f9c6b681210a41143605880a500b6013c01080c70ffe0e241c58805049214347f98ef11ff63f9428d84271ef63d641dd83d50066063c1bb8e5c8a1b1a6c05780ad0a2214347aa8eeb0fce0b0c164831f1fa520167cf850d1f351ffe02e805b0ffe3e542868d668fff0924421431b8a023aa4368805d00b2008418d87ff1ace37947f292451b5d1ffe723805922ba00849308ded1bea0f8c7f68fe51b66432402d80591b82079c6c080af015a013c34d85111b42063c066827d048a1ffc6eb831f058608bc8af880522691ffe13e818f009e0b24192822f0ffe42c2930c05900b600841c38dbf1bde3f946d89245848a210a8f8cfed219304842934fed8046005c22d8e7389960da2723c05d00b2371c6e683871b950c6e05880a50636109a404c1511b1d1f46270901c86ef09f40f3826303da01f41bb86c922be08c224ec24524890c6e75486d10a02457418d83d3249640b4404801f002e00843e88d2506021272404ce470da23aa4280915d07920f541e9924b063640b428780ad245239cc02c917b021e3fb402e805b00b236ec6cd8d551b5e363c122815f10113fb602d80591b06370c6d28deb1b2609f40c7807307d2432218dc05d0635391e1e983d50da200847f28e471fda415617e82789fdb02bc01082569fd3063c0e14f739cde47b2723c6d124960f4c754850122ba0f24723902d1ce60d7c77cd29924c2162a739c0af003e005c01081130602095a723c0af015a0c740364d6d8046005c1e8845b06d130a61e984268a03))))) (q (q (q (ReplayFast.packedGroup 6 0x6748ab408f80ba023c7d8817d00ba023c0bf805b1efe039400b80211d1a3eac06483d70d7206b45b58f6887af023c0bf805d1da203940be8e8d1f5603241eb850b1f5e06741f2805d00b63dfc027824904fa4a3a1ebc17f00ba023c072817d1d1a3eac20b805b25163dfa0bec17f00ba023c0728d5f0a35023e6dd924b01ca08a40bf803100ba016437380a50046005c06387f701c220141eb85d51ace092413e85d90d721aec87186dd0e1a38ac63981e7197208c41618559104a0f641ed882f06da151410a8261011e05f434a8335182120be412835f0b1d20960528023002e02441b4815b1aa90f5e02e80590dce02c4052801707ae22b46148425231e1452402c7f701c2031c07a80b1015a029402e805b009e20944568e57105e3e5c7f1827d0bb21ae435d9103202a33947e7832d195220147f7482f8046005c1e4901d21de0da2412c7f7018e00c402e88251ace09242ec86b90d76440c80a870d1c5631cc4178e51071a394a417c1e70046005c6b88263077608542a2836a904b03d405880a50046005c412842521ca0da2412c82f1c562092417c3c90776031c01880630d721aec88190151c5620bc13e8d710e9a37526b8c02100fa137413090771ae1375602e804f1caa393c402c19d23051fde063803100ba0164373805b002e00847658ee304920e3477080631dca1aec80a85d51c2620141dd807d04c2098c3fb8ec28bab492c05880a5002e17541ea918e9b7704bc0724daf84c601e26cdc19d022935c602e8ec31ee203846724d699d1a357e9248cb38a1e4572658c249185d30a602e8c29115930be0cd929c87af0f5445640e5845201740728ebd01c2016c799817f003e176435c910319ca3d241eb815b185e45e470f4c2f845205fc072805d07ae056c75e80e100b63ccc2ec86b92206339436087290d761c3413e8249018e00c40528017011e098415583270eb2016c02e8f33196232cc617826f1e5930be13081e7042a1b7e2dc867a87af017475e80e100b63ccc2ec86bb0e1a1b7401881050892016c02e8f33049202bc011801700423d4461e836d1e5a15140f3821504c2095a072c22902fe00c402e805b018a0f5c61786df013e063c0c88ed11d963b841c684170bb209247718ee50d721aec35f866521c61b743868707038a357c2248105001e039411786b5092a226a6afc05d00b63b2c0118017187a0db4761854503ce0a8c10a46df82fe08a402e805b0dbe3e447708cf181c233c236fc17f04520314018805d00b6105c0df870522721b7c03188250bb23b2c7cb8c3d01c235562248104986303846184c2f87ae05fc11480c500ba056c0ae8c2f1dc23c740c7801f00ba3b8402d8f9104fa09242af91791f9530be00f815b015a08a40bf8151185d33c661885d8985f05740ad80c500ba029402d804f002e387c7818eb50122063c1e78f1b00e60f842ec827d215521ce11480f500b204ca1ebc0b1014a0f5c2154509a3721762207c05902690f5e11480f500b24ab2199cce302a505fe02e80590452371c6be80e102fe37841998d9b031e455c8898705081e14246ef80cb0a2613bc02c805d1afa063c61786e7037e357c0b183d71aa91426277805900ba35f40c780e122ae444c38286ed0e9e30bc37380ad014a007c00b80cd037e357c0ad816302ba35546c78091011e054c67885cf09361a542848de307ca1362207c05900ba08a46e383331b3649246ef80cd00b201746be818f01c2455c82d805b1b76013c20b840f100609f462846db82c61b6a426c0a5002e476a40bc0350db702fc03d433380ba01640bf812f1bc105fe05680a50046005c23c817f089211ec23f83690db6213419984cb03c60bc444d43339e8a016402e8c2f0dce0ccc34a8335207a2026288915c8667016402e80ad003e0ccc6b4880900b201746be80e122ae1b9480a8023002e0da41dd80a5102e3554139808e902f00d40b0807f04c20c0a36dc17f0892008c00b805d00b20da41dd8f4508fe11ec6be80e102b6134c36d8d55006a21cc40b8d8f032a455c3729015111f030403d487380b201746aa80f51b36062405f8d5e902f11e402c805d185e1b9c0b986951a72017402c8de30a22496c44d46db8046005c1b4805b00ba01646dd8d7d21f20f540468ddd1bbe01cc1f0827d019e431c0c781951b3648c46c7417f80b2017423c80f5015a007c6b886db1aaa05fc6c7815302e204d20bfc05900ba03d46b886db1aaa11e4052801702fe024440b9291111e05144394817a522205a426c059234905fe02c805d1afa03840ca91570dca1b7436d8d5508f203d40ad8105007236bc0bf813490771344867417f814a09dc02c805d185e1b9c011801702fe05f434a8335219e20ec1b4808d10991b6e02c805d1afa03849418d8f032a1b6c6b54d7188f20174877847509c24974448c8910902224a6b5c03502c204126b2c0ad003e35926b4c05900ba35f4056801f032a363c6b2c17302a135860118017099239ca6afc05900ba35f40c780e100b636ec05780ad009e357c0df87052226156c67282c324fe37526afc0ad00ba016400f815b02ba20221ebc5170d2a02c405283d7084d325e325847689bb098c03e441b89b21d3c376437799921092114ce390046005c114833f89160da2114cd651c7204a4114431b80b601646df80cd1b2d08a671c848f067e) (ReplayFast.packedGroup 6 0x28da370c6e1236e3bea3e5c4c908b91a7e32685330b0114062808def0f9637d2280c50111590e9e01783a68cc301640688c8e8bdf034467645e78aa6087e0f8821e8bcb10e425c451b83524432284c62d183e12d629f802a881f15ac91e43d183ee41d2138c553009a087c2ca826d04e21984289869507a2108a1d3c0bd187108a607884b502b106b61ff8cfc820b171c2a083a70b5902c60588105119e083446d41058412082c47540b19162231410788b2811f00c40638062809f179405b85e6802f158491f40158452023c00a8017009e0e2c1c48eeb2492005c00a808f0452013c1c5805907123bac07a8d391ac63bc2027c05901ea36041c3840f1afd005e02c8015020a023c2478017009e04bc6bb404f816202942158389025e3afa00bc48f002a023c114805b0a3600c41c480170776013c9248ecd1c2a142436d404f802e02c4052842b077603141c480b1015a016c0278ecd079e3b9c03983e9068a09f42ec86b90eb61dac1cd8193093613b47764017818a0e2401880b1014a016c0118017084a3b34777836b0a8a154c762824703ce06b435d90150e1a127410a8c571c29175626981888a37016400a8c15182e123c23c8105249235fc93b84170cca226c32c87db0bea1ec224ec1631b5d0dd635c8062867f1b243878214863705c4048411d885e112a08bc1e70939027e07a90e4802b023c1148105023a027c19f837507c6102c097805b00b2005418d8dbd082e01cc02c805b025e365c0c780e1003e455c863911304fe1c146dc81bf02b605748bc8d88802b0474247808f0452041408e809f067e0dd41f1812f01c2122c00a818f019a105c401827d218d0056011801706d20eec1f180e1016202bc02c804f1b3a49d40398345187a365401c81e7002a1d9c08b918906fe0e746d385590b2e17ba28bd14b09fd0dd6747812f00b2367c02c8de707d201cc02d85d51b7d0cfe08e8023002e0cfc1e7811d06ea027c02d80590a2e01bc6ac8d51082e35744018495187a353c12287fa8a2f0f3c1dd811d06ea027c082812f011e08a402c85171b3e35341f19275019e146c0ce81951b46361425992828a3700d402c805b1b2e09f402781ed04c638ac6ca4517879e0eec08e8375013e08a4070808f00b6016428b8d591aa20f8c28d45d78966054a28bc18f0452038428b437587920dd228bc163184e205a289c5130a2d1756070851b831e146a1ebc18f07ad145e28b86948a07063c8fa437782c602fc649437581620294011801706ed027e04f8e8f0239096603780731c75027e0478389045200c408e8105025e016c04f80c519e23e7461880631c56499204fc3890062038402d8f351eae09647178e2b013e3cba12cc2591c563cba12cc05b1e6a00c4027824703ce09641e78f5300e60d1489785d8813f079c123806f017a06b435c910321c61a7c8ab8375013e08c208ec229011e03d402d811d07160e242ea85d70a063e6c90e80c70bb2092413e86b921c638ac7bb8cb903ce0b0c7fb82308baf08a407a80590bae04d2370c16302ba38922ebccb30bab023c2ea811d07160e2492e924900b63e6c12488408bab02c4052842b045204740478389071603d402e850308ea13542eb90710ba9175e02e8475016202b437045d580b63e6c61e8e7c823b08a407a811d0bae02c4056805d0046005c23a85d506d21b8687784ec8baf023c08e83870bae140c11480f50dc21fdc02d80591b7e02c40578023002e439461e836d1b6216242f6883d1be11fde02c80f5026a0754872881b112603fc42f46e1823a08a407a847f21ca22522ebc229023a03d4207c40f196602c405284250bab4a4492e889108f611fc44d440f81ea103a08ec22901ea016408e81348a3709f41ebc0cb218d0476047822900b2357c6f683e30dc2146c06783d701c201640278115023a1b94037807300021b746ad8de9079e20921ebc0590baa358411480f5032a36446b283d68a3702b416181050452038402c8d5f1bda023c1f1851b015e016c6e082c9063e375a2eac105011e357c02c8ded045203841f1851b0baa06bc02d8dc1082e4974441889b10b220e412285d68dc3016c02c827d1b81175602c80ad014a146c0f185d500b6370402782830592066c067811c8bab01bc0388d5b02e2364228dc05b00b23704027832d1bae09f406782c90336047417687fc87b7187431582ea87af0f5c8678f4487af016461d871d10121a52082c08f045201640828d7b01c20f5c3ff8dcb07c60f6c0ce80591af6016c6db8023002e09f406790c70916200428cc3bb06d10f6e439810500b20f5c6e587ff1b9e142c20b889c820b031c0824259814a008c00b836b012620942a282610dc21c4410a4105845200c4082806304b238ac9284259820a08a402d85d91f1104160478389045200c405880af014a017401086b90d761d6c80a810524fa3efc4398519084a0eec1e483d51f7239241f48345073a01f42cb826104b1041635d83d707b608a404783891da6038436e9015006202b4011801f002e17541b488250892390c0828d6b02b6146a2eac0ad003e0eec1e78e4300f6056c0b0851b82a23c2a1edc229011e0e2476980e100b63e0c3ff86bb0dba1ae40188023002e3ecc03983450d3e3dac61e85530892115c1b5810502b6213492c83dc87af35a4439417f831e05f6070915681cb)) (q (ReplayFast.packedGroup 6 0x11cc20184eca09b104c1e0504585460a844d1503fa382155a81ec3ff10b140ee3428340a02711f48fe500f8cde300a805c3ff07653fee33787b08f1b112c3bb878c9fef1e244cc4ff3803600a41b44fef8bfa3a02741c6391d0535662408d5897db19bc5f64f959f2a1cd415e86050bfe3c5a7f6c60505793fae2de8ed2982f305c5ea848117291fde2d887f69fcf2bfc23d8ad6982f11f423f8b9c96ab475432c4aa3855e19041674a8396aa2d9a53fca7f15062a8c23d8a9694ff3f9c60b848114fd3f9e540847f15252d562408b549fcb2b9c23f8ad4850728ec15089c8844f0a0c16480c7044d3f8e320863f16093f7620a841714f9167e29885d30b3d3f5620a85f69f97323c3164c298c5e30a27a7cfcb1faa13dc7a74fcb89e613c47a54f4d9e9a3f4c27a8fda9f6f01cc8a34faf83a2062406881349f2f18d48264f958fca40fa7c6c7eb2102402a7bdc41518113d262d88f48987330e42524f778b1219aa516c5b114593af60878ebc9ee3013c7e04f6984120af27acc6410ca92fb63388bec9eab08247334de38c82378a751c6711d453d4e0dc8eed02d93d262de8a4a9e8b098c1604a2d8b7616f45164f378c822c1a799c28121590ede1a483b6995332a42fc860523e53cbe80887db0c1249e2796c20f0b7a403c6e48f1d8bfe498a78dcd0f0cb13be60dc84fa9def292c2e08bfc9ddb18d437d86ff20f619ec30282be9dcf193429f862c9dcb083c10689649dc719bc3574ca98c5e32a2770c41109f13b4e3178f169da343bc767c3491d9b012c1b54ca99bc61abc2ff8ca89d1303d474492a49d97192c28441178196045a763c5b70f613b162e087b09d87413c90a4ebd83a60622757c0ff212d3a7e39a8e9e9d5301341b64ea388623a02750d07b1d3f17fc15e43c582c20f1274dc07702d93a6623e8af8938b08244e24e8f841a259a52cc63f14b13a362ab8363215d3a268f782c08fdf12443f74e87887e4812741c64f1ded3a0631991c49cfb03841eb4ddd9bba195a73dc64f08e139ce31f86549ce311f46f14e69841e399e15782bc9caf394c5f94e55880202e2390c0770e41394e23e8e5181fe30ea71dc045012138e60dc8c229c5f11f461dd1df187538ae305844e9c3f03540484e1587ea0eca709c07504f137c639987350f1e19ec301844e9bcf30e42274de38c6a3c5a6f0d0f308a1377e1a783fd07653776157927a9bab14cc6e7c64b0c592aee8cf82bf055e2aea55ec2af157936f605a831e9b7743ac3574db98c5e18c45544db199b21482443c015110d36be0a290009b4f0094013825f016e0ee26b2c0b3016a35926d1c1a70639367607a919e9b1304fc8004d858b7230a26bfc02502b135ee31b86970d2935de220802a9ae3071c05c4d5f8fb61e24830446d8c9611b2306c66f0a6218fc3068d5e9ad719cc6b4c63523a5359e0ff81f10aad359612f802907712e6623e847f173130ee32987db0e5a1e2461d4d6381b610aa6b0d27b0cb1357e3ed86549ab31f6c32c4d558f621abc3ed907b1d5e195268fc5890a66347a6a8c1b902d914ae2958d4f8b7246626a6c0ff05813516879844e9a73105c28b47cd8f9a17da68fc6450b01346615388cc9a1f4a4c3ed4cfd888618b2678c44301e533b600e8220885b10b432c4ce9a00207ec3b04ce58ba62f6a65cce9f0cad32ce82b8656995341ec15f4ca78c5e18cc54b4ca5834202e264ec60905f5326e83d91ec992b014c8884c938c8e18b2647c64b0b2531ce83e82c0902b005440a4c6988a24774160452d8c6214b262bc1b902cd30f607481128a5b19bc2d9852c9877113461cc60b057d1f06339903a8a5b14b43e04c318b722fea614cc690cb1309e3208a5a982f11ec23e8a82982b19bc5574aa78b7216c45534c118372145a606c4cd24492ede05f8ce88cdb032433648138ce6204a24ec0cb09390b1606482c496d701bc91948eb818a06fa46dc0c91a31210e2458842907316e441c44dd806e1372467c69120d922c631d9218915b075488748a7806a343a3f9c02f0fe506b60d481ac913706a42eb46db806a1b6a2cec5b10b392256063917a912706ac60647d7834a32922adc0530ab51f2605e87d6828f051c3e4471f80e219d433b8073193a41ac64d9197192a458465386210c321c7a448c67702ae009c33a8155016a0ee40d3806c8043008433a91869117171485d48838d2e47ea439c2f12379217e144901290b30d241d9484f8ac21a82426c0712001212e203877b851a02e238fc5610b0e229a1e1c41509f109ae43185af0e3e0f0c2e485c500e601bc13583c487870f0c45547218fa61ddc1e2426b8ef61c84037885104d6228a420c48f107b0784290426b841e09aa3e3c0f5058116860ed9210878716bc38f83c30b4235143e3482183de08ea3e3c8510b9a228a2d0c5af0cde18d482243c38cde18d403985a100e601bc2f987d30eee0f0a38fc71f0b96223238fc8a30b5e1c7c41085c90b9e222c6a2852d0f8e1edc41c88368e3f16bc037820f04d61c7c83d87210c6a0af4302867a904316bc42585c7109e351429687c70f6e208441cc20d0a9120be813851c904b009400c8220903707bc11f4817801a0de2404c5b90a8d201629a85c50aad200e06386a0900318ac17345e988020a342d485e88d43347c35047ff835613b23fec5b10b7616e45db47f78b7a) (q (ReplayFast.packedGroup 6 0x6a419952ed831e057c05f92f125d93a463cb84829b171a6c26480bf25be057c0d790e508b214840ad863b0a361b3c34a832309de11246c592ef0d7e1c1c3cb81c30322063c979848302b63a42979c3291d65362e34d84c9017e4b7c0af81af21ca1164290815b0c76146c3678695064613bc2248d911b160644978c1c30e0a1e54241437b868a0fa41bd4d8b9b1a0ca46c552ef805e0192976c0bf1b223adc017818f22b345640e152eb814e02d4213485987ea2162974c1af25cf1a6c8f0c4c923c14b8600c92e0a5cb0ad417c52e383520542111c04d00560d7411152e1804e0daa8e2c029004e471281bc18f206e045296fc1af0d36132424a90990a4d3d3e18085c9236d31fe0668c7e9e9b3d3c7a652dd8a6616242ab52db83ee0a2411d52d9801a004c2ee4c9f870e327a96bc3f307ce13e2169c05300aa0b4a354c2d325ae014c3544f2f875234ba748c16302be3a4428d8f0c9e3b3cbc2fd8f1c9e5f3cbc32a4223809a088a956c69725594b5e16782d30336455a96ac3ff07610c56315861f08e107360e68315058d4b4e1d784b6a5a3110c23952cf85da074c16352cd809a2c7a214c3cb0851200e13e8802937b16c42dd89bca59706840a852c988d611a48c9511b80a2446a963c57120454b160ce817c91d70a2405c425b87d20d141bc40e381c606340a541ff84b6095c0ff85ac866313cc0c988ea86570cc41958694a58716a489652c181aa0fd41e58091003a0ec295cd2b90ea5179626185e48f9b105c2dc87cca57f031c0334c058b76301295ec307234d412e268904aa57716a41d952b98e82469a95bc0ff23d9469e15882f8a2b3456403250958902469c84a52b59b6e15846e352b3856a0c1c167449d806a1272162c3e305894ab632392ac8b431a6c2d046618356198226ec0c109b922b634b88ac914f02fc4535279898249e28c3c4c7230d49f62e6927c9b7318d46dc52b18c921a5c1778498a54f014c95347198e321afc0318005046133d6162838920b61fa4008800319e94a1603892849e8b099c357907b1e893b163188ec49bc318cc6f052ad891a199a955c0ff233d126624c8668a303012c1b4507d81b6460282bd07d233d1f2e24a87ca97a3415c32a483d892a20f25c9cb99172612045e84bc18b6216ec5e052a9810209e2952c85f0b0d4a666c88eff1e2a3c1475b824725394a5e239925b08e14a569029218a5270344049528f963e12f28c7c4c7231d4a2e3278472a513123c950457b8af618b2941c2ff03b633e2940c431089d49fe0d5831ca31f463c25e8525035202e2577c64d0b092b465688aee887b10e421e8158a4fb14e410b85569acf359c12f5259a4b22e3293dcf7d048e371260ec64f183905ce270927902e6148293cc4e120b149de4b7848112e949d62708520a4e319cc3378b4ea4db19c43398b4099fb192c67e4d7f9afe095a934c67724d149ae1838a5aa4d3481490b5187829e461a90bc43f242d40fe29a903ea4cf39041318f66a07f155c026903e9a63009469851759f3209246f44021804206140c490c301d245d4025806d163f0d240154b1d963a2c7c23f8b34963b11f458e50c38052009433b8159218602d4932cceb00d93f961aa83b095a33f942408ad0a4c737341248f84994f18d46534b5b96b64304930c28f047949761928efaa4b7100c1c2525996a20c1c5845251a01612f273ec14d09712b5e03983ed1cf92b465688ad508fa2b5a925c5c3137d492601988daa48b1934902862ca47f063c86352339312267c18389aca3eb08246744daba3ea36ac1248f5c963b120458e523184121d82914c1ab08e948964e4899913a1487605480a70639117e22f846503e948663278cfca07f14d481f4f178c5e3f8c78b5205856e4812056c05b015e02b2616c04718594856179813c8c1b18bc3065205857200aa212c3f908493e3e6ec82491f1d20d600a88349103015444051fb882213fa8fac24b048a36da8f8cdd123bf09247c451db8c9e110c15c862c8217134421d802b021611728eac189030e071c0ac4fe7982e47525adc64f05cd2d5e59d876115311f0631a87c095df3f9c5774a8395062d6c5b6847b16f92a0e541847f08fa2d5a8eacba517be11ec5fc51d383aa147a8e2c2bb183d46f65788b3b20062dba8dbc4cd1af52c962dd8b24a34b03ac076862c9ae307446b8519783460c728c7c4c7096d2ae615882af157146261538978815b02b418e82e0981b072c05c80811819461e22384b8a2f711fc54c516589ce11da8b0c5bb1521452e2dd913aa093100491a48658b9219d42669062873f410c432839f209120c641882bc874f098c1d351478152029c18f512f8cde2f72210c4cd0d2e12340ea8526883f108420f80b8a23f11f45ec5111855e378c23c90bb08b9443e23e8a989f1b19bc7c64f1d9e3a152225ac53d096943ce3c3844c9b0b18c46c250eba4c64a92304c6af0f6e41ec15e86090a9131560268c548d9b1b3420e50c9a102459a2eac0f5215d022604485d4a17703d47cb4e8f841e3a3a858c13f030520e68f78838a15f12248674e8f9d1e27ca744c4891d12433a77bc5b11ded425e1069096a1570bbc3344ec38cde3b0a84bce6723de4592848d091064d2f9e338866f17cd1f3687387cca123447c15f50758a62190c2e9822b0ac541c61cb83c0a0db13c41e0506188e2) (ReplayFast.packedGroup 6 0x160a987c077078d4c36364930ba262096a984c437090e11ca983c15f037d4c1622c836c9d1b172c7465303a20a32f41ee53018052009c15d52fb8cde16d43d850978b66425a697c027088a34bc97184b6a5db19bc2d88ed29a37310468d8d3ea5bf135485c4d1b8712349a646c32d1125152e9768f1d02564b7c620803125da18dc2a58f1d25f6323407093011a7e032403286b9220645cc08c8d1b05860cb417953018c1e11e430a847108e6100c6b152fb8a964bb423c860f0c2a11cc23884031e3a04ac96f8c41071a358c69f52f381c2046278ec6390c6e1654683454b8c7218ec2a58bd925f6152c9808f1d0a964bca980c6390c764c041068bd8a60318ec4e4454ba5f64bb40ea863901fe152c97fc951041a23322a5d2ed03aa4bec07f86390a9625428f4c64123d14bf66738138a5f718dc558863b25f32a6423f8a84a5db11e407a92ed02694bde23e8aa499030134640836ca5eb08343ea52f38c6e18ec5ef52f1818a0192976c47925d318e4307863b0c2a01046158472a5bf18e431b85949fdb08342a5c5b90a961eec39a8fed20a53c762dc8f1ca593076c290529b83ce4a5613e8230a06740cc12d5293879e0dba911c3d51a5545de80a807aa2e7066c0be50b3839e139c2904ec38b663b0a5e8c64117a141f631c863b18550cee2df920686230cec18847a78c9a0baa1dcc7a70e550d4e31d830106a50d561aa84b107713d966978f5f8a3612da638c01b18e13c9e02590ce9e3f083478e4f198b9a4152789c6710d5d3c1e2e685569e074a540154efd880e0ffc6824ef5887e3f926dacef5253636d277ac24904963d926bec05100a6015c6be430f8942092c1874ebb886e4a2a75ac63b0cee130c34a4eb382c600d405f80790b861b6a748c03b252538fe932834900d936b621b90b292ef012c872492b880e45da297cdad125625da009c2630026001c38a870d042a16e429791989c370a3483e4dad82c625da427c3f1109d36a605e80669b270a3412f4d8f8c8608ac9594d8d9ede09147c44d878a3a036c2904d798c661ec2645c5eb191617b2554ce0b1cea057c73f49779c4e057470d492b82c23bd2473c9d712ee083c4b247d18412082c554433f806e098c19f84dc8e4f092471f44a180663a42178c03300c90b663838726838b01d43e881c50483438403641ff84921c620ecc241047a0b6c0fc41c585b2132431d90630d361a540d780bf25be0764872832309de07143828703202a1f44473892b1aea1164293852107f244e428d915f009604ec194801502120bc48e08d870052079425085591af217b40ff4d798152156405f8d7906be109a6bcc36b0b220eec6bc807a9b0f00ac12b825d069a0a342d642d9925606bc87284c90d36116429086910a4e0cf41a0845507a60fe416c84269af300bc01b8db485b302a40d5832105b211ca6bad0e508b21154825492b89921a6c0d790e508b2148427084e7064613bc0ec80bf038a1c1488992df0c76488c08481af00ea354c1a3805d009600ac6ba818f125535d61a3805d009600ac36992c89257455c07386cf2591239e0ec81af21ca116496f88e70276043c178892a91cf116407a813b05da043c47a88e70c8219543ed872d233e240a3e8c4c90d3606bc87284590a421f442934d2583ea349242fc0e70295128605f885f23820e642508da91ec63d7c1c592ee894309f411882491b5a35e42508d869aa70bfc0c24503a326095a242c3ff096648d2199c3ff24690b361c58eaa844707dc2b6823c83b3439496f81d908b20b341948222861f0c3c15542cd89921a6c0d784590a42056c28d863b25d20ccc05f92df02be1b3c0ec804b064613bc34a83d3059a063c0e1870522260f4c0d583f902360b0c19080a9084d0b366ba83471aa63aea0ecd2df03b2439422c8223835e04ea0ecc1af0d3613240ec90e502b6146c0ad869b035e18ec974833325be057c1fc833d0096115417e86910a0e005419184ef0892364c111835d059a12142818d310aae3c1c60dc5332049140e17e86910d9e00ac29c855722e607d482f8d8f1d6a3c4c6198f02890b1124277832325be056c0af833325d2141c31d869b0d9e0fe40d7833d05fa364c11182cd06ba012c00a854d1836140c82f91a50909306e27792df02be4ba419985070d3606bc19e82fd1b26088c2248323059a0d74025801501be1216015815f017e4b7c19184ef090a1c140e18fe903223aca242c55302b61b3c31d913925923bf2166c0bf06e63c9c2a98d750a06063c00181c30e0a1c0c89c91130f2a405478c838b1836361c6c6811b090a1374166914a9e3336447488efe9e0f037c28142238096005405f832306d600a4013834704460bc46ba818f03861c1489c8efd0b2a3c9a6c9c45500961a6c0d7863b25d20ccc96f815b02be1b3c1fc833d05fa141c00a832306b20d7c97682f10b2a00ac7938d931e323aec78f8c3320be07e47834d938b2a364a793cf270716364a976c50709de009406f80eb0a060fe482f90250c5a14ec12e4503817e140c6ba4efd9b1e3bf40178e918496018a6bacd751d6e0e2c75a46cf91221b3a6c5c70703850cce872845902be02fc96f84ef08920ccc6c58d751d6e4bbc74886be9b1706bc34d8d8b0d22439419e815b01d245e2199c1af21ca11640ad92df064613bc22492ed01d2132434d85211136)))) (q (q (ReplayFast.packedGroup 6 0x407238cc01f00c202ec8d480b907f238222eec0051c0a037c6fb87191b361bb43b385dd1bfe0674143936526e6454238cc5dd1bfe0b0c00284d5002e37e40788025192e08fa142c02500e60a1470345dd9bee067414380df26ca1c6470890c7004a177238cd3651bee06740028e05050e1b662b09349023117760398e0705970a34142c5a904bd04663b292d906fd005e9b282cb002e38440028e0502320fa49618e0682330a1470185dd00c24abc0388df7032a4d9408c42cb802e38446fb819500e200147028053050e0f7c20083fb0db2381c7048767068a448c1bc42858bba4d941428dff1bee0b2c0028e051bee007c03083df07c602e470480d922aa352c6198dfa8bbb005c1468e108af70a2c7014017a6ca001470283f1050a37fc2b08df7032a01c4029828723421b6485b87672692005a142d365027e15ec2ee802519e20a122eec0051c0a00941f88e110522177412145f18646224a2bdd3651c1e15b42f880051c0a38441f882859bee01c40ca811981be0a1c8a84005800a0b0c6fb857b1bfe0b247018e010232063c0ca8dfb1bf20cb489241198af637fc6fb82851a9604642ac828701be4d941248c430e3115ee84f8118850b009c00c8285206a02ac82f8443268a11c208cc027070a37dc14380df07be100c1fe83f71c1a381c704819d00e646a486340059bee0a1c06f800507be100c1fe83f71c1a381c704819d00e646a48a840058032001470481192042352a08cd365004e0e142ac82870232416c0ff937e800b15ec70682851a9615ec70684631c160a1c08c86eb20b642dc1c686bf249e00146ff457ba352009c1c28559088637dc14380df189e312c0ce83e522a201c463e8df91bfe03bc2bd524fa58e383a002c249270e001411741199bee037c08c4cf1858608fa2eec2b919e1005e92780168af715dc2bf862c850f4e0c9ad85dd057215ec6278c4b050e38442d39218a6b74e0c13d80250475448e1c4935b1a9515ee13d91228aeb15d42bd538987ce0a1c89a534fa69e380a9c3c249257d4e16122874b1bf94e069538378850b0d1c92d828526ff37fc84fc5711c1d0a166fb846924b6156402c8061189e312c84c8e0926fe46a470785670ad6384414282351c06010481a9245213d4dfe84c8e0907ce38449bcc40f1c1d018603093791a954dee2b59022a353032406691a8a26f0fbc9bf8e0480c34dec70181a3034e37ec6fb913700c2062e82d87e880c3383c9bd8e03035638340d381a31bf603149c08e0526fe37e403880611bfe01540c5938518a14dfe1f983eb1c224dfc703538580c24e0e13e8dfea7034dec70181a71bf201c40d58e0d1bee01846ff818b07de22029bdd37b1bed4dfe1a7840ea6fb16f48eb537b80c237fc12480611bfe062c063929ca6eb464c12f53718792109a9b2c0cb018e46a66fd93531a95304e06384a080c34de42f880608bbb4d2c70140619bee01840c580b31a9617740628c131c16046c82d86bf00d2018c1c580331c1e381491d8dfc8bbb37ec0d18e03034a38340d08df903ee4d9470883f3050e031c2ee4c13982638440fb93649827352c9ba8c1300664dc46fe4c1380c217c4062818b1826018c00491a898270144030818b018a17c460990fd1bf20a1c0d38e0280c301849bcc0a719cd4d361f88e1080c346cc6fb8e0f0ada38442b88e0507e2352c0308d4b016608ec0f7934080c33814708855903160b0c08d86ed0ece0df41bf8061001a00448a8828726994d96059936504794dde376876706f94dd61f883f31c0a118c7065373801a0dfc2ac91b2a6e3383c9b7c1ef225517c616192da8bbb039c038818b016617c21bac5dd0ed600141ba534da69a380a11ac19b00a60b2463e913522a2457c007823498fb00240058c7ca6db06746fb536b851e313c625802501de4dac31692190c96090a9b5c025051e15d49a58242a6d34d2c9b3c74926cb15b4707536388c6382a9b0c00f04614d7e2b8870b07094d760ad8150a253064413f876a983f307c894422384f609f41408dff044638429adc387268d4d6606b91551a964d44125803300cd4d5e0559034a6ab17cc70440678192019a9a9c12b1c014d461c483871a9604b4705534f833637da1aac3ff06a94d3696d934b85ae38029a4c245049237f46a585f30e9638229a3ce0b268b04c4700484f819e0a141248389109d21661e48858a68712cc835455f8abe37da9a0c24b1bf94cfe2f98e10a67b0c0483b4cf799ee11da2b2c5690ac9412e1808081031139b622e904b221914be2978e6c969b08245554b0597122d341838b04a6772c0c5c2830716954ce650d8a01060e283a99bc65716054cd65269333948611f451d5331818a06f2997cb6d123e03fc53c50c1a40a430273ec4c71cf94cb6364911302fd4cae31c81eaa65300741c25327831e046a8e5c0bd23954c960218112a527011c31c863b25254c8e0258112a5270d249495321808e41f298fd0c7254e00441bc50a9839e147a79cc1cf0a411c9e3938d5c895b06a425681549d173ce46d244a3886242a42514d739ae60924745531d81de054298dcaf116760c1c5b753198c8e122433344ab8ce62c8a1e6c3cd09560cca98bc01b00520db2715c0ff1c563e5a7c6c5b51f194c560dc90929b9f10dc6e75313882a13fa554c0ff1f2d1b863708aa8a033173c80c53118476) (ReplayFast.packedGroup 6 0x2c08c8dff001237dc00a80bb0446352c02890fd000600cc8a88dfd0586166a004cdf7002a02ec05482231a9600140308c4f189601cc038809d000200247038df900c607dc8bc86b920ee46c40ac91030b9212bc08a904b0656321a08cc119001637dc00a80bb0446352c0288c49189a0f7c191822f0d721afc360857b0e0e1ca46fd82ab031e4cc42de876b00e20dc2117c119002a02ec1118d4b00c60b6c000822e8af70cb470043df80160054054806106390b6e00a8df7031e37ec8aa819d1c1a02ec1118d4b00d24d441c693631c0908be6fb82231102352a08cc2230af5002e08c82231a96002c125824907be37f40f78dfe8017005405d82231a9601446fb8e030336002c89a915f22260b6c6ff82c9045e003c91642db8232088c6a582db006637f42cdc1ef002a0dd6054823a85b737dc701819b0446352c0288015017643f4005c1191c0637dc00a80a90002002c16d8dfd03e20f7c1ba86b921c608bc4108dfe845f0b2411743df802a02a41118d4b049208ec6ff4375802a02ec11180631a950b6e08c8df71c06088c6a5824b05b637fc164882c85b74b6c08ccdf71c06066c00a80bb014a088c6a58005058604646ff82db00e6002470381f7259a37f408a90bd09410b6e1618df70336005405d82231a9601443b591350e02444c16d8df7033600541118d4b000a01848aa8dfb0ee20c946fc935d26610b6e6fb819b0446352c028801501761dac35c80ab014a00146278c4b0816037470082d505b608cc6fe9359249e3812119c1ef183d04666fb8e030336005405d82231a96092494e40158466382400a81191c090a260c78dfa8467005470283f700c201741199141269d08ce1ef8e0700e608cc00a86e91c0908ce11982891bfe09f41118d4b04924d94028837487bf005470283f726e108ce03080151c0a01741ef82891bfe09f49b282231a96092400f91411c05005600a80a10b3500566fb859b0446352c1448dff049209f41198e09002a4d94350838b1c16063c6fd812f1c01169e1fa9370802b158400a8e108b370a246ff827d26ca166c70883f10db1166e11980151c1108ce1b982891bfe09f41118d4b04924d94030884f04660e241f18e110d42156414680b91bee169c3fd859a8b4f066c701819d18b238322cdc05118dd0a26144805b00c2166c70491151c0e17742d38e048bbb166c704805b00c21aaa2d3c59b1c12016c03085a71c1a0fe447545a78b36382400a8e1126da0a041a283e900e64d941118d4b00a244d4898837f05024d941118d4b00a234dc35c8559232212846fe459b9c1e46ac2b6933e80cf0e240334575848e079c0198067042a1c44360455f83f208f2204d0350e164ca2111ce0f0812384411182851c09088e1118df7213238249a98dfb23524d1c143c3e3031e0e1c143800d263d102684c9354850f0e1c0c79380846738146ff827d00ae46a41ef85f31c2210042038e071c1a01cc1a2912321b2064c6fd93531a96096c3b386c300d108c6201924e82330d1c70785f3081e384200fcdf70336157a00ac01f01b2352c70783fb1c0204646ff824904fa4d942048559002a382c33285950aa637f40f3823121c61ae425040159c1e15ac7028559003e03646a583fb002a04646ff824904fa37ec9b285d108163124626828700d2200c35c86c1226e438c39485a71c1a08cc19183250586224c7014409803e0fec2cd4119815215b42f6401f87f601842ba827d1c1e102470080151bf64d941fd801f1c16199421585930a0e15642b58e0d1c0a44dc0c98118803f383c20490991a9600546fd936507f60a1c03486bf0e0e007a2d3d37d0555007e9b283fb00c210ac41a84ef01720a4c7018191003d10261fd8061081237fc12493851a9500561fd806126a6036c6a58015049215d66ff84098522486a00ad36500290b3606d83fb0d790a1e1c5937b1c0900569a98d4b00c2386c02e80151c0a01a4392825b1c0e16a442c4285868e103a121c427099610aa11ac5c904f1026e0c99182803f0c940e140179bf6352c00b809b01420f7c00f8dff046a380c19293670586090c2778507206e070c2f680030e0a15f42b691391c0a0b3497842439bf6352c00b83df00c2313c62584ed0c9e10fc0fc825f0b4e485c16a8e00846b37ec6a5801f1bfe018400b934b0641007e00b80610fce30cc16183211c05005e14882931bfe30cc701400580c2007c0138df7000a381400b8df9046a0f7c1f883ef07d20f8c7088e0d1c0e382425983b1203e06b46fd841f05220a4c6ff8e03213230cc6a542359bee0a1c06f801f00c2177470682350812384414284070172090c8aa83d71bf5090e12185751bf5090e0028e05048637fc9a884091c221774706876526a6352c40185591bee0a1c02982350e320a14637819b18b2380a3b2c2431bfe15d46fd93530af709246a54575846a102470882850bba383438c8df7050e037c91f4409800a38141218dff0ac2177470682350e3237dc143801f269204640c78dfb26a610246a5884f1c1108d61218dff000a38146fb828726ca0a347088561046a15ea121c2890bba383400b8df901e203bc6fb828701be00946278c4b0e321d947088575050a090c161915103364dac70147658be6177470687191bee007c70484091bf6063c2ee8e0d002e37e46fb828701be431c0398e070966)) (q (ReplayFast.packedGroup 6 0x3fc18390909b632eb449b8a9116622b8c07f82af060e0afc395872d22921d4c95e8327027e06e493c8bb4957716e42d88bbb170a10fc5ec895116962aac5818bfd01fe3cbc55d813f0e56452495e4abd887e1a4c180900b21be2af485786b7075216e42d88bfc957b1a0c34686930602437c1d28abd087e062c85b8ebb0d6e3b9c8824abd85fa0bcc86f869305fa0c042dd900b0d123d941d48319074a0984245818b1b6211bc1e480f5079e146c784933b0b662abc5d18bf718063cdc24091f31f262af2784cfa71f4a390478490e71e76047c6e2838d2395439e27b815f128a16cc4a44f65887e3d940c550dfa01643662dd85b91775435e3238472a01710fc349830106ba0d7c245818b216e1adc2378253201542de0c590b5910e4232237c43f08dd42ce21f8647215e4c64244835d0d6e1624237925b08e542c6770894ca157394448050a5a5d60542291d27909c24b2c2914e57a116366a5fdcbd91cae25425f8c94f155e2fc45fd8e5317ad427e3fc84729b6349e42708db08c2f187c30b86250c564dd238cc7190979423e0778156a11b0424088802a9cfb063473e4df9899237e2143c0cd050d373e0c791d09a5f18ec6e743a5874a34ba83fc2ff255105ce2668172a0a70fa4943483d8d3620f2700c69b1c013d3e33a8f4ea09702f49774da9805e36a275dc48b1d7510a61fa842881c7057407148eb80b623aa0e6c2ed0399166e0bd859a8b3f05bc2cf501f81aa488a138c1f104e1404621f918e9f2b18d47ca4df18c6637c2010c683004105ce34481729fab19dc90b4f5f8c9e4592773c2b71dcd106e20d817c8ef716b4202877a9e57034c695431b81a60c6a77ac049211d39f605f93069cab0f3c87c90850bdd387e0238349079e0daa70ac1a72281384614685a91ffd200630e88008f7318bc2a3c7d30f621ee43ed86550bf6151a707c4891895383624b90aa9c171f6c3a092e49c13191468f924d25460a444104e078b763f52702c4cd20fd380e07a90b09c0313349644df9892a37e26ffc47f133137f62de86ae9bf718e49374df9886e20ba6fbc48f08e920f6264883c9b3703fc2284d978c560adc0a8928e9b2b03fc0b34d778a4e426409a45d397de05144ac42b39802174c60140f781de4b2a009c24503ce0154131803700de1c5400990150e1a1a8c1cc84dd04260acc2dd80f71f2d352e32584729a6f2dbc07f892099eb16e448d4cf1a31e0eb405c84eb1cf932de31b86471dea18b264bc53b0a7e097a646c5ad051a17b2643c04b260931f621c848709c2338c637c34908dd313e98083508abf0b94173828f0abd313631990a4989710dc867804b06d60d1c239483990722892167d08d059d312634c91ba988708348294881841a182242cc2a712cd213e21f90b8907311ec51d46098c6a182241acb6d10630bbc3fdc491238d1f3e3f782f28f9b0f8c67a4771831e06fa3b2c2b110611c8631c836324d11c660a88157035212da388c02500523fcc746836c8e17011c64846e9860e2d72300c3eb229d010e0c28043030501160248045030d0c5e0d181e301520c5a108c6af0c02151a103c0ed1aed06ee272851f07ee11d20d9c47b0c6a105c2dc90e70f9a414474085170f564b5c1038211086610d40dd81b3053a435a36cc1f900551af62df85b517f91ade7af91cc8d5742d484946a181d2054a2eec0431c3d167e07481a102a5166e0698091808602422bdc4791851138e2718e7c895f171c94644a18942092c1228d96894336541248f2a87bf19cc769424d8caa1adc12643cb8c0240421d1c30103050b762ff85fb17ca0b745f48a9f13a2083441c82bc86e311041c0847285bf1a2434990b285bb17e43178b97153e0b7c23f8bcb05ba0d7c83d90df17610ce616a823721f638fc90c8c1e865716e478f42df8bfa19643ed872d0f120b742258bca85bb439407a919f16810b6e2648526851317e461442338ae24412118c05b05223952117c3ff22dd088e3428691067107fe2e7842683ef19d449590f68317122c867411981fe494c22841158b861c8206ec5b10b3d02962e985f68143041c88e409d84960e4a030c3e5033e1daa00fc3cf076d005e17f833c802b0f2c87f801d1c29002e0668cb680130e8c2e38d04800b001413f8e030502384413e93691bfd001600a80bb0446352c002809d0012002c8aa83e507ce01847068e111bfe007c7008c8d1c0500261118d4b049200246ff400b800a088c00a80dd0016381c6fd80171c0a37dc6a580a11bfe029435c910321c644142ac93610fd1002e6fb822307da0fac00540a59bf602846ff8df70446352c00a80dd000a005c70280bb00c6000c8128559031607fa050c09d000a005c702909f0e91002600282231a9600249a0409d800a005c70282c3013a37fc05083e707c23844703834f26f102866fb80150446352c8aa87e71bf5027616180a11bee005405d82231a9600246fe92470941018600b8e0507ca08c470640179bee005411183e307e20fbc70491550017384400b8e0c801307bc00a80a9047a383c91d856d269a3812002c00b023237fc002934b0446352c3e79340800b37dc0048289001237dc0ca8df9001604646ff800500c20b7416f809d03ee45e483b91b1267a08d204ec015014a00146278c4b0465018600a80091bee06546fc800b000a45e40eb91248013) (q (ReplayFast.packedGroup 6 0x13545d38aa511e23be423c847d21de2a625d3c023027e1f025afc30114da146c26a813f04660bf4011895917f22ac45c68b51037218d433991fd0fe211e437e90ef1b2a2f7a563c48b21dd2a9e4ac8ab116a22f7c0a8c67302a129b621f847108f2008c55386590fb62af423c8233060229b45a3848b157529b60118a6c957b18bc73c8a66954f0bf4180823300462ac423c863512b22fe45c68b51174a06e43398d3894db19cc6144a6b9e3e267a498c9df054e2e32467c0bf00f922568c982ba8f5b0c1c972444d860e23fa119c233074b191c21f84e1091a11c2119c3010466008c17e83a514ce0bf4180802304660e943448693089a2cec1d2890f0d6b1ad407f87218c0a37c415f46b58c6a1a963f8878f1c550e963448693089a0e944788673231229ac5388a6d14d235e43d58633082211ec6f084ff02c6481a1d2c44d07491836488847b1231113632384892166312a1d2c6350ce620c43f783a50e5e1fac39b892125fe233447f85891b1e254a1d2c2b10c6a19cc554867b1f2e1d6469b8c0b26360c9a119c6890fde0bf41808023092208ca1d0c6290abd08ce1d08693074a191c21f868d0d0611342c4846f09d6183479783a508de3cec26a8233231229ea306d31d213d08ce938860d04661a92237c43f08dd1a9615389d8846708cc4ab890f25fe0ac48754233a4e208cc3528bf713aa2f541068e888d4b18d40dc90891102105c4db460d935a22045c2444d8d260e841d28647087e0e1423942338c6a03fc3f88f970f1e182c158844d164611ec5a3415181fe35a207bc5b11751008e07b84e909c20c0435a864f157a10fc34986890046221c418847302a247341a782330c521a9435a864f087e008c23982fd06022af407b815109aa138434488310b763cbc7f38a91051e1832352c3b30e42233a119d1050d1220c421f868d0d063f54741853b119d0546275864f0d1a1a0c98e81511faa0d4400c925b0a663242011c233004603dc2708abd087e124418086a5119d08ce11980f7060211e427084d5157a16ec17e84910c1b2ecc49a8bab16c62a3c72b8ef884672af407b84e1004611e42dd843f0602183411986a586021a4c1d283a90e3200641b6460d851e2a42119c0e30b662abc55382b1169d038e5fd8aaa815b16cc5e1402381ee118c349830108f2138426a86b5157a16ec24d82fd0d1a1a0c24880ad026235f40118233112a18340718533110e1c82306c43f075214d48ed871881c71eb44ab890f119a24e4478894d125a254c40e82b11876401484a860d1ac200e407c87db0866080c3a086a50de6038c80047ad8f5a2dbc7288a7a8f5b244c77c87ad0fba194c31f90051741244e5528e5117a9225617e8301157a03dc27084d51562256444a8b51233e03fc5ef48958e661ebc5fc8ef9171908ce1198bc4804710fc18086930052008c013801d163e1c62119ca910cb21f6c3c489371b362eb2056cabd01ee13842488693060211e427586b50c9e16ec21f82fd0d1a1a0c05682330c524c748e683490e422a441478b2f126a04645d5428f976a24dc7298bac84673a0c2af40f78d6a193c21f86930d061a4425b90d500ba0d3c49880f7241e3a0c5d392dc81ef24c4147843f0d2612dc35a830120b243541a7805d1cf611e432782c3157a16ec17e8261158e08cc17082eb0c52481498e80f70e42086497581310252011c2fa889516c62d7c5358e511225225644a8c31064a2fc474a4c318942367c7a58ebf185e3cd25f8c3251c9a345c76d4ac7887e1a4c25b90d5069e01743418691158e3a0c9518ba784324812563c69324252a9e55786590fb61cb415e820d13b924c635a83010d262af42dd843f096e39ec2488479154e0ea42dc8bb912622e9c7288a8a954f123c467c5b90b622fc2147c6b5087e0c0434990591cf611e486a813f096e193c17e868d0d060c146d181a7051e4c740a882e71faa009400c88cf241e1fd429d8aa7092204c41108db5158e469c3a187dd0cb230c42d989d6958f265c2d9899a919f1a3434990590602069c98e8fd50a66484a35ac8cf08f22af418082fd18de2b1c78486b5060e23fc98d80ff1876124458446b5919e123c7b28ac706022af435a8c0b97aa06e449c46b59eca3c245638301157a233c63784790936124435a80ff037230ec5fc46b58562256447f8c3b0d6a195c6058e0a9ecb0c0455e88cf18de3c241588ac708f210fc34983270ea61d5c39687410f5e0afc8d3813f24f212e426a84fb17aa03fc4a64f0994b62b1c1808abd119e31bc23c83071e1232cc47881b9091e2a92784c8cf09222ac2563c2fd158e29ea6d8d0571b292b1e17e88cf09222e3417e88cf06022af463784791b6223cc7288ac69b63190469b8f9298df299c23c8491167631bc07f890e98df30ec5a84abb921e2cec7298b50921716c44858aae919f2aec17e83010b7631bc467446f88de12da467c43f0d1a1a0c3488b65074216c45c58535075242e479788cf1116323440284eb21bd31be18085bb157a1a4c3488abb18de36c427084eb09d210fc34686830b623d9478450dfa63a1592848c5b112ad31be21f8c6f096d402e2d88aae92f70a9c4bd4f658a6a0ea479785ad119e323498e856510093cee1d28ce309c211ba55dcabd0b760c0417e8aba9217242c07f8b369e132abc5fb8957169e2c1c5ee82af0372) (ReplayFast.packedGroup 6 0x1429382310a3a13940118301028620c4653926d0d2209cc128839f06220c3c32c8aa686231f6c3d882a70b7626fa187c6591781065e0ef80b88287193c0ef848f12ee439492f8ebb02420d1c05c811ba40a302a016c48f0d261a24002852703be147427284d500460c04118815505fa1a343418319005a4ab444181210256439408d814305b239d46b78e971cd63a94038819700a20324623911320b64e241628ead26f63a7216cca67121e03fc59d414382860b5c1838f151fa63b746eb8c4720b60b147e6846920460d1c2c487f922860db216bca5b052323fc07f8af0828739d474b844d060e051457b411b811e046a0a0c04d0aa630aa08dc155161a24044368a5d161e03fc05c8e751ade39ac75284a304f6050c0a08fb6805b1a241188319091e1a4c29381af0a3a13540aa802d16362b045338b51121e0abc659864123e603d408d402d835e123c0168291060e32cc2e98f14852306bc2478af714b623fc0a28f151e1a20bc090811b81fe439498d402d891e00b409090e5011f2ddc53d8b6f1a6e0542016cf0d1f4e11340a28b76800b008c180823102aa123c002802d1d6e0b0c27782fd04c23c34148808f05b23644063830f05ae066c08d83110dd50b5e7868f1505ae3c14124898b0faa25b216cc12b024a3bec73a80cb01c240da148c27f04fa3c5416b8f04811f008c180823102aa123c002802d1d6e0b0c349868904c2023c6c8812b024a148477d925d1cea345c78a8e252582198456b408f80460c041188155091e00140168eb705860bf4063808f1e2a0b5c78287e704923bec85f87d7033a3c92047c023060208c40aa848f000a00b432782fd060a49740ef87d708ea0c541fb88eb05d500b62478023060208c40aa800509de0bf418c8f1504fe3c34016925d03be1f5c090812b22ba3c9423a8d231cea3adc6c88bf102fa014c0638f21222601cc1f59134805b09fc17e868904c2023c3e782911b2204ac81081251d6e3bec016803b033638943708bb685230bf41798261018e0c3c1248eff1e0a2084148881b03de15c468f826d809a0882047c27f04da3bec090812b1cea3adc6c8808f217a45ca136c19105b108c624782de800b1a24247869304da14846c3800522ba11d41fb920a800b09cc344848f0d2609b479c915d1b0e13bc01180051fb6066476e8475188e2fc43768fd10e9e127c1f584d8800b1a24247869304da3ce42908d87000a030411885d91daa09fc94283eb1f8517662478231004640747da4231818209fc0cb8689091e1a4c1368f3922ba14846c384ef004604ac23a83f711d617641188bab17e34454128906a975745d47748de9185e3e622eccef11be632c47cf423180e2127c1f58149250a01446c0400584fe397472281210256001470b8d5b188e031c82d92850d7e0fac1f985d91cb239841188e3c84db123c5d5826d1c8a123c287826d0e2e04ea16cc0cb05560b640e1426d891e2eac5f88c311c2e311c82d86bf182609b471a4c318602407a5f8cbf1091e2eac3829113188e360438b8e1697e313bc247850f17562fc46188ec1031a05746254c3181ea2eac287848f09de065409a8717027e38c43708c4a97e330e462391130e0a30e40ca8c31024a39fc5f88c4b819606fa618c301203e356a5f8c13f0602407c3704bab8a1e2eac24784ef06021a4c344826117e230c40af818d1cfa2edc3828035005e444c6238c399cd604946c04c318a1e30c2226c44d124130c62478ec1188e1b9480a8d77024a36843e483bb184741bc9914c0b8c9e43a48604bab86020bf424786891bf2143c872851b17560494786848f21ca1a246fc850f1756049480f8e450d124394092848f1bf2143c2778bf19daa311c88987051cfa3d0a5d5c4370d1a1a0c09d8bf117552fde05e8c8297e310dc02e846b068e464c8464baba1ae3aec1794ba7886e34bc2b38d4a94db0ef45364ad79df63adc7908ad71e5129b61f081ec905f059c37d86f720f6420461c43df886e409a119ce65028a1e1c3c791490fc6419417c4151a4a63992011c023091e1a24349802309c210fc417402385fa0c04011823302a2193c5368bab0c7a2e9c55283df168d2e9e17e8bf1174e29ea5f8c69305fa0c0421f8023046605443278a6d17562fc45fb8ba782a2193c17e83010d26008c119863d14da2eac1ef8ac1055e062c07a88a487bf19cc1588ba707bd2fde9358a6697e318bc18c8bf711e22fc453d4bf798162c6c5fb8acc981718bc18c8bf1121e23fc5fbc67322212fc60dc8e3919e632b4090818a975725645fc8ab1171a2d4458481b90c6a2eaa55dc0f5031529b617e8301004608cc0a8863d0c96193c5368aa5129a2d1c5ea8ab90ce62aa2536caa7194e29b43398abb14cd29b6536892114f63abc5b74a6d94da23c4738893894db06e478b8c2308fa4c6a0a8c23305fa0c04011843f0d2629b425c84d517e22a9c6538151154a23c453d8a67153206e4339901282a32fdc4a68b4702a22f525fbcabb0ce62fdc3d887ab1d5e2dbc7f38ef897ef243c49c867308fa3fbc7384bf18d2629b48e6843f0d1a1a0c0c581090222221c8c98b1e975719cc1838c22974f11e485d90ee96bf03cc25a41f983f20ba2536c30114da146c1198b5f14ce2d1c5638aba96bf04fc17e802316be1f0453d4b5f80462d7c31783010ce61ec43d58a6d0a36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c341869305fa059c0fc8ca910da0be458a863f23e61f3c0c58109022208cc8348543162616cc58b42f98d061a3434982fd02ce21b421b8ee70467062c75d8347211907e62408b0a82cf0c04487815701fa059c0dac1b9195219643f187af0be9059e2408b2282af299c185800500460c0417e80fd0d261a4427e8a7103f22a6c5498431028a216c33986510c5e113c3c387910f1e420437f87e30fe2350c252816702d60e541df84d507d601d454483dd061217640ab81b514fe39d20dac1b5035e11e432b823305f2398a2ecc443204e11e432c4309836a0514991844301d2409c23c81290cae08cc75882f9861232520fcc30b000a008c27e8a9b028a0bf4538889d0d261a34341843703160424245811103f20be43ed85d90f3a3d6452b45d9913a12d47398aa085f31d043cd92e505f2295c30591d91cf507e644e8305060e07e452b44fd80462a7c17e80fd061613f40dc85d883f3044421b864f1d761e741a3862903f2423227ec6730c5e424c35586fb0dfe1bf43c587b30eae1bac53d8327060e13f454c8dad14b51bae23e8e6486170c04478416981ae446207ec9a1000a208407e910f154903f64d0800510420c0407e891311d103f64108023153e0bf44108a7b0dd620844d08a9906020984478886101fa05140dc865924561f6c3f1830906161be43cd87af02d2350c27f80c114d9297e902802b0a8622c24d0c693157523ae2dc8ae891973db41228f849043008c18088cb11d603fc41089429307164c40248eb8d2603d40c583011272008c34980f503162f2c46586eb028a0ac432c87db0e820bea465c651000a1a4c07a818b1fcd20d695c83268beb17d427f482f882e304240dc5b118511bae07a86930316299c18086eb0046206c07f8909104310c45aa481b86021a4c17e8567054e2642375c0f50d2611e48678005163913f626a85f509f9159e07a890114ba03fc0c58b0c85af1d0480142b5860e0ad415f91950e55050e21891c8800b0014011830102862b042b380f521ca0b5a2b3ca5b11fe2bdc0a2919f20521caa0a1c14300460c042b39189056a0a9c46689d1028a4af43a1907b057e4aac07a90e51391159e0a18231854e267a0cbc5b11af100b61538982800b193c00284790d261a24118802d24be37e475d84e50ace4094293811b032d159e0168ebb000a11e41a390e50212193c92f8977086e1a343418ee70055147684c813a85bf0a9c465402d8d1220c4002830105be1a2441880050ace00b40a180ff00b70a9c4e4402d80460c043448831005a0014277805b09aa0b7c28e8bcb17de0b7454f8e6f255514760a2851d233e159e97c8ab08a3b1cac39a90810fca12942fe84310caa2f7a16fc95904e724e423f892c80b7008c18082310d1220c40168143000a11e434986910a3a361c290915d08ea41040d78bf1194e13bc68c805b0ce62a7c3bd900b0d55016e15882bf0e661bf484986eb17dd00b63448831000a11e4011830105fa1a4c34686830d120b7c936802d0a4e016c139899d14ca18d440d80f50ace2d2410682c10e6a1b7a40dc00508f21a4c344802d1aed09ce00284790d261a240168d770d26001401686830d1a0c0423c86890a4e0bf416f805b0ace267c5338b4b04e63c7a3eaca6108fe297a2b3c5670fa91f9e013801d02251f5632793230886476c60d84728acf25dc08490690f39016e23c805a805b0b7c002847905fa016c0ef802c8a5316e42dd8b2884e716e45a5402d85be14a427280b904a2008c294864f05be0c0417e802d09ca02e408d87d709aa329c2b386930d2209cc1ee456796822cec5a7914d166114a616f864f000a11e417e86930d1a1a0c344851d1b0e457418a904108ea0fdc05c8c1d0a52428c1754529847232f216fc00508f20b7a0a1c68305fa050c2ec85290f9e1a2434686930602008c00284790ace439407a8b1b171a0afc39986fd0e5642044908b77212605140d7852109aa12942fe88a48f9f0ab415782b111622aca3cec8b10ba64812375c2dd114914a629481430c361a249848df9069a496a330d25b254114a60a185290bb20bf401190e50a7614cc93680f50cc22c4c5c082b10b623e5a330c6351a9d176617e8a7a8ba70d1c75d4567a1ca10dc32392ad21ae0d1c238925b0ace2e9c8d288311129128e2c4830f96d2310c4d0414385fa2dbc17e8301004600140a18b7708f21a4c3448521035e14748ae8d870d1a1a0c3488231061e191c956883108ea0c54820835117e232f420785890b5a128c49083db16262c5c55990971315128e3198aaf1d8629ca187c2fd0602008c002814316ee11e434986890a4206bc18784a3163229e499790930df641ec95544a388fe2c2c53483db828a03fc6d843118bc634120a1c00505fa1a240a1883116de2e3423f8b5c861f247c23f89108287008c26a830105fa2b344908b1b14f62ddc5b78d37086205142528c9b0f3902be55992b714b900b61aa906b19ed001618082fd0d261a242478231000a147429384e503be00b4418805b061e02e40578b1914ba046c8558b0c823725dc8728ebb02420d1c08d40af85fa0c04011848f0462001434486930a3a149c272802d00b60c3c0a1808e80bb20d453c8b75265e054202dc64f00b601740578473063a0f6a187c2310d121a4c24780050a3a149c27281df017200b424786930d12) (ReplayFast.packedGroup 6 0x6e407e802d02ae0ad44218b08815f03f45ef802d80ba059c0ab868d0d061a241df80af005a03e40a18151167506ce167832682a31a2417e815702ce0174341868d077e02bc01680f9028620c40dc8145263620d20a1c1b907b603fc21891c901fe47b4418897a81f30174180868902ae20c407c88f5117624a40a1890281f31a24418802d00ba02bc18086830d1a055c1df816705ae22dc40588bf118e22d4158830708f606cc32181510e721d4c3d592b305a203e4193822d07ae135c20642d7854e01720d9c0af08f63fdc016c05d00460c043448157005a242449e88c11062050c47c402d815e1a24341868d02ae0efc02e8023005a2ccc5e489c103721a2441884a315c900b6057805d0372008c344816710620b74955872d0ea600b419340af8046001418086890d061a340ab83bf00ba059c0578be1167a272c49d8bc725561cac39b8d8f10622bca057c6890d061a341df8b470d1202bc4a3883111f6230c0a1cd8f05ae1ce2057c689028a023c5e7883115ce4af43a189c30e76363a02ec16702ae03f4002802306020bf434686830d1201745888b7112322df41df8b67011f4aac07f814280bb017401182fd16ed017617e80fd015e055c5c3867102ce18d402e852b1705017634486830d1a0bf418080fd02ae017404780af163205145b681670f8216ec1af8b62815f055c02e82fd0d121a0c34683bf16dd023e48f83bf1229017600282fd0602059c02e847b161618340a283db255613cc864872a80bb0bf4180802301fa11243498689011e20c402e8b18811f02bc224808e815f24042b380af23ba39920b3c2fd14f6059c002802303661a24153883112d225d44b9896b0372051415a44a58ce219cc53143bf892220c4323843721ae0efc8e2925a83670c040d944a3860e490c6c743bf8c8e10dc184c48908e108c63188ec282cf03f4558415781fa059c55882fd01fa059c0ab8b8c83f747b40fd87ac82af08c400280fd0046059c0ab8309054e2672184d19f0e661bf417c814517dd0be662b8bf8846303f40b3815701fe26845ef416b83162f4a0b3c69305fa00140ab816705f208c434483bf08f21a44011816b061203d485780ff0c96199c2c481450f820c3e2dc8bd886130514184416b8c9611e43338589028a0ac4338830f233e1cac39990810dfa424c0b58075094626946218b78894711e433884f31f2e459c25284a7085e0e542d98e0f08e240ac1ee430f81ea03fc857830e877f08c417c815702ce19c4002802306020bf4349868d0d061a241df84fd01ea03fc85784a30fdd13f627e85d9263205445b345d98b1226945bc820d0b721d9227ec14502a2467c395873322921bf48d39093060a06c40db8b6f0922471c3f785890c9610dc85790d7174e04946928571211e4a621dfc16702ae08c40a282f9000a0efc184c30920ae315a184c6890fde051433885890c6a1a24418919f0e5641ec8a487ad06122be21dfc16702ae08c40a282f9000a1a4c34480f501fe42bc1df88310fde2b9c2c489c3060e4bd45e643bf8d2603d485782f902ae03fc0b38231028a1a240dc83bf0b1220c43e082b511d50efe34487ee84630be40ab8167000a0c0417e86930d121a44130823109fa176433887ef0b120efa2ecc6710fde162431a85d9105e0a9c2dc89968bb326346218b2089fb159c58886711616105c435886f0c6a13f458985b918861fc428b91d70f5e06c40db85d585024b5c85644fd8b124b7498c820118d22c32118c2f902ce19c432582fd0d1211e4333858904622c4c621898a877f26546218b4285f30bf417c8a5d054e25aa17cc16702ae001417e82f914f50c262dc86ae85f30a9c0a2868912ea06e415a883112d10ad618387510f59059e01182fd0d12059c5878a6f134619cc3f7858918862dca0b3c68902ae0014011816710621fbc2c482b5054e272a15ac2b5054e273215ac6350b720ad416ec2a713250ad63398e39005b0c1c01641678d12298c54d867310621fbc52a8589060e2a742dc86311c71055e17e80230602055c48b82a71181055e34482fd0602001407e815702ce0a9c46141678d120bf418080fd02ae059c0d9c2a71165059e0b3830101fa1a2417e82df02ad059e344869305fa0c0407e81570ce21fbc2c482a7116e0ac445d880b100e23142dc81b31f2e175445f41578ce2239448f87ef0b1222e467a8881123503f615a815702ce0ac407e8023233e1cac8a482f9061222946d782dc8613467c39a87e520090be60028301129a055c07e8167233e1cd43f29005056b055c0b380fd00460c04349868d0d060be418482b509fa176421b8815077e23d22ecd19f0e661bf498a8b9689fb055c07e81670612467c39986fd05f2008c2ec931509f9176607e815705f20c04717892489fb38bc5e5430982ae059c158867301fa0bf418484fd1f2d16ce2dc8b6889fb16e45ac43bf9d7636b411983471dce496a184c2fd05f2055c0b382b10ce603f47cb830906be16ec5a943099c5e2dba17cc0051739059e17c8157000a059c0118b3d0ce203f41848b43061616ec1af8b26861718bc6aa43098b721ee217cc157000a059c07e8b35163a30ea0fcc62f0d4906d63208f7282cf059c07e8157000a07e458e8301187606d448341f982ce055c07e82fd1c5e2c320b3c15701fa0bf40b381f905f232e455942f981fa)) (q (ReplayFast.packedGroup 6 0x282e1838a0a9627072c0c14b11a4e230a2587c1db099a4a0c0748d528087029c0214b0d80ea0f1a585c69b23692c263378ab3225e305495b895694b3190452c4afb8cde2e648974af597b611f45fa4aeb95f611f45754ae791ee16d447e4ad7960211f45784ab38cde2c1a553c4e11bf11ade35b90ee83d7173c0f54aa18642005a54ec48b0a7d1ece3d98a9b8c06112a08ac397022929e68708e3e82170d740854a738ce619bc5054a71860237ea537c08507b903de2dd80f690b7216c0c449c38886270a4cbc35d132d29b6266869b20f129962e6906292d7338c6ef896a94c716c42dd8bbc94bb10ec52e44d78a9e135a530c66f13b9297e0548d2a865f492c4b3432986520cba4cbc53306ca265a11cc2390bd5297685a87ca94ab18e433a853523b5273e3398b3a939b469409c49c38c9e4a5a4d2c83511610b963278437134907be314861b05ce07bc17245378a6e06ca079c8350056135c221889101e507be0f79260938302ac05a81e2935736745a541c989821a52049c2ff1d79010e0e482ff098e053402180931aa50b6e24a81e105b51ade21c84c30d6d269631d862d0d0211724d1c63b0cee10e431649a19e4e00aa4cbc63b0876227229fc4cf0a7e11741ac90b48a7f0d8421d453d8a7e14f24c5cce7026914f6313853d216a1172385c70b07b925ee4bb836a91d319d4474496b89c23a1a4b2c2b905cd25362dd8f12928f19bc5fe48b9888222e249ec4cf031524ee27081429253132c2934925875e16b248fc30112370234269818492332e7c54285b91e3e26da00bc69b03b6005a48ac9151749245e34d91f8922b12ac5cf8ad90b72478a489c5e10bc602e2374c9131586244c3748b0a92272c8c1838ad8921f18c48cc479986a21fe2254c7990951242607983610055241e0548cd0920702a481c490182b2354a443ce6704021aaa2bfc8870afd212e443884a91d7221c65244fd910e13f2226c88708991036443840c8813221c20444d7910e135a105c887041508ce443823291d3221c52f411b910e046a472c8871de91dee443877a918f221c6cb48c5910e33c245dc8871c2908be443822e8e23221c3884207910e081a25ac887096922e64438eca916f221c60f489d910e4912436c88720d121ae4438e1a90b7221c6b8483f910e404241cc887163d042e443810a883f221c20f4835910e4812417c887181920864438e8c8a13221c2844815910e482a405c8872281201e4438d328397221c0e54803910e328205cc887017100ae443802a8877221c21d47bf8f8a1efa25dccd309751fbe44380b525d6487a3e7c4ab23c51ee62558c288f673a042fe8ed28f5714ec952479d88fa30a23c5ca251ed22a123c3c5930aad1d96443840d25a600aa308c8870c211d5e2628c3e8ea7172434a47518ca6458c2d94743848a309239dce8b02c61c9a39cc49b07610d4e2e683528db3138490746ab86020234352c5cf04f11a7e18085cd236d025e04b80648d230c1c1934661832606fa052c5b10149195e1258dc08c2f0acc7f0460d8b5a0a3428145f58516185a2eccdf1057e18143058d448b83192470645b38b7647fa2bfc63b234a115477a41ef8a7207bc2ab4577877a1f222b3c03d206908f624790a8843743c40364059847a05ac020834700b240d405581250262159c1c2405984361d24020823d02d601649ab8347067215fc83e84370916159c08486d921e238fa2b3c339219e4a4434792a306d50ce61b683690b964a8a10dc041206a0d1c327804120fa01640559205070a0b9411b85770acd05ae02c803f03de4cac81a816b015202ac8c8864d043615dc1a392050672135c84e90c0880319cc2dd872e8437170401f81ef02d640d40549191080215b410d82610b660b0c0b48717024a04c47798f5b1cbe345c75545c183de00fc81a80a9232210042b6816b0b8205a47a3803f0436098416187171db2345c72445c1807e40d40549191080215b42e081271d25170601f903501524644200856d1f8a16ce01f81ef02d64cac02c847909f9159e84e84d6880300fc81a80a9232207bc0b5936f0801003698f800d2701150e03780731c4112c625883ff1fc914ae9bb915689fb193c23992a10c4618ac26bcc1d1e05128e038883e889b19dc316840d888e111401544098c4e2d7a200c1ef0d3e08821ecc965054626aa1dfc03f04410dd629a8311862232320fbc1f700d90be61ec8d2a85bf19cc5a842dd88024aea11ed35f0ae200a420480a904790b5e0388c18859f069c98e42b58712200a116c44d121d082e2a08543211907ee8f3865283d718ec65141b38cc241020b5c3752069059e4ea815117e5055e747897902a3082c8804143887e11c2031c031018a018a07ec04d03d503e641c8a32815f414c607825a80bb01745dc85c3148901762e085bf145d00b615c80f2800b00b418080fd000a0b7c02e4023a02e0e5c8364005800a03f4011802d00ba059c0ab80af168a1a4c07c8bd3028603d40b5414397c605140fd884315fd03e65f1814501fe4aac39986fd05f102be07e8023005a017405782a7139d02be0578145028502be0b380af01fe01740dc80fd004600b46ca86fb20f61e2c94092ab167d02be05780f9028700b407e8b5081f3055c016805d037203f40118167056203e45f589cf10862bd4321822b060e06ca07cc05d028a) (ReplayFast.packedGroup 6 0x27ec3488a1291b3266450388d9023227a2608d13b0c2f185c607c47f0955234e46989f7256e27924b0c671208a2582606ca270b7a16ec23f8a1c9817112c5eb4a9b95361ec25fac02316bf2d7c40247c38f86381c5f8c39516e116ce2dd85b30f7109a618c92011a063db47228fa7267209a46144beb8ad640c44454be78102021c489892496e317444454a5fa0aa297c12f46e996e21ba25f1c7db0e8226244cf900313591cf639e83c30b662e7239ecb910e7a2ed257bc7db0e822bdc5a0900316ed2f8634a818903aa1a725ebcb6f054628ea4c9c69b039126364c8898d1bfe264a5e7d27b1ecd106e0ce841a9407222c12b80b724691efe2de85bb14050f663df83d8883f107c5e7880712512bae803847085930b246ec47bf854e1efa513c5bd0b76289a50ccc2915d644ea2cec3970b391efe1508a18881318a4204459d8b3a1efc83a4bd38ca63b4c3ed86730c061e242258990945f16f42dd8a2e979f107c8214bcd8b3617742934bc9840e11c2033c03300cd2db602585351fe641bc1038b6c924b1844492802a978f101c6464a098b7216f45044aeb8c7e19045754bbd9da21ada5dcc43f25bd2eae35787b30c2d2ea62408a28974f441462985ac973730b428a8cf8973316f42dc8a448a432bcc2904b878046013c92c858a970702dc6de4b818cee49525bed1e3129d0c1e5a38b7f060e2c024cdc0a9015617b20b5c16b13352de600e802906ae113433a83b496eb33945ee4b738b7a28ea30bc67117950e266ec8fd707123f3a2c5c58b0c2d11be270846e96e3496423f931a851b171c14685ac8da33ff43684b6d8b8a20e43064b698b7616e45dc4b678cea30fa0e4c67703912d4e0ce8f0e8a4b0eb42924b4f8ce62d2a515c5bd0b7616e45154b499fc61952584c2790b924dd21a8c35108e52c1e629850095eb0d1c4bd44b58c9612d42c346d3831e1b4a579c3f9084d2ba61a3905e95cf3d5c1c48f5095c319d429d88b88e771cec6b948b999fa22e40154adda20a48f44454ad3804e0db2561c417082626ea368cb8f082a2e6a164cd830592370a286c50d0da1285e50b8db6949301341b54a338992418a368cfad0da2373250bcf7f07123e0a1d5c3ab0b590a3614682568caf195c12282491b65195e32b8f62938f012c1b649a9817e4342149c29322f91c9e74581c50e4d14362868dcb070e371a286c38b0a19266e6e88fbf07123ec2443c0b7228921b63278869891e24ea433c677098e37ea40dc86d1349181e1518a488b6f10e45a9834909790c4e89384b511390a9631f8af482db16ec57040238c0e2c1c303866f0b62008c614811595e211fc56c409f89c2338c21f8b668047181c011866f21ca03d42d8830b14b5018604f830a80470184011835f110d008e01180619036181c56b40238c0e421433780610b6e44ec61485fd08f205b415280f521de0f14337862f004623ec4fe811515e50a9631787f10dfa0c2c52b8a5311c6266c4f040618c0e42140308313054a0f1656f8481159d0a9623c90ef0cde18bc2da87f122760a943bc85fd004623ec5798397078a3e32011c66f0c5e16d43f887790902008c56943138cde03d42d882a58616295c2408a5082db2b242408ac280c3098430390850cde30a432c85b515ce1f6c3f187e5158a2b7c434886714a61be43d7875903723be484384ff09aa0f944bf819f04fe0a946288061239e1b140b680fb03da351c09f85e515ba0514189416d8cb21f6c37c8f1b09ba05b24cdc1b91d35253e74c8ae8910f181c5a747b595ae30a2303cb3d0c0e2abc32086550fb61cb43ec87370e82266c50b8f551351084632a87db0fba1ed410846078c0e221c59e8641155e0abc4a7835f114a46bc4ab494f967a2abc15788870c0e190432a88a50fb61cb4584894f01fe271a4a7c94f0c8219543ed872d14662aba584c641155e0abc45280f5127928ce5a488c88c0f2cf444386070c8219543ed872d155e2c242dd86410caa1f6c3968a328c0f181c002848b0c8219543ed85cd167a2abc8f482010e5a47b407a88870ca209e42f78f2b24292c2649992b71751181e4438b3d0ffa190432a87db0e5a2abc8f680f50c0e28ce58491e28c0f190432a87db0f6a1f7456391e304222f9a227c607089d221e59e86410caa1f6c3968a33110e2aba519cb3d178616ec93891e2940b44bc89d48d79c0e4c4c1e192d70502064c869469191ae28cc50281b90d2100562478ce309c200548e94b679bbe11b25b1ca2d23c52d7e328859296b31c5c13c4b558cde3b1a5a9c43924a217925a7c23116052cf63378a0b8b62478a4cdc99b167a3d54505499ba006266a4e3cbd7138e2d261068e66968b18bc5a1c5b11ff52cfe2998d2e967b399c1228aa2903719bc40d4b358cde478a53ac22b14e91fbe03b8413078d16de2db85b513f102ce05987ee8a6f14cc29b4b178c6a4bea3abc6770ead0f7e24383de879717e41e54821819a2c5a3e6c0c50f991c4e1ad88208a871a6c70242db8d360b6a11ec4e7047900863408020807b01c42a1403b8e26006444886830d0219dc01d803d23a92cce31a8e78965318d47a242118c620842593c05121f92c863238e0e918f0ae446348c58b123822388c43f11890f2e33c83ca8037006c3884b1f819644a2005c193001510f621e8e6c962f0f8c64f472f8ce61cba58ac5c5207d))) (q (q (ReplayFast.packedGroup 6 0x44ec8bd84aa836324942ba40cb945a18bc32c87db019606c44b089ff162e27e20d8c9e116aa2aba065c95d16aa261a04ec22d0b9a115410a809d01960f1417e862f0b762c04240841509561f4c3bb80fa8197027422a80cb176a12045c840cb845a16ec32086550fb61dd42e6821505fa03ec20984ab2275027622a81b1019619643ed87e10e5a1da40db82f715be2b3c20b8ab5013a1d8217bc1b70362032c1e382f68b67105c1c9824b04923d821e3cb910cb21f6c3968e670fc21da420b809c85ef06dc22a8bb4836f19643ed8775045a173410a82fd08aa0bdc1e385bb0f7219643ed8775036d0f1e56a8413078d0bde2dd81b105ee12ac6f142f7836219643ed87e10ed21cb40658e67082602720d8c215045a0bf422a81b114a6295c528900508221f6c3ba85cd078d06c622a8215045a0bf432086550fb61dd40d885b30b9a0bdc1e3c5bb01f506c6548822d0362190410a85bb0f72173432a87db0eea0bf40dbc41101f506c6320865508aa08b410a82fd15121f6c3ba85cd11fe0bdc07dcb0d04f1032e116865704c2115410a832301f6120432c80cb0fc21f8c4bf882d116a20a435887af23f63b8470381b1036e0fcc79940fb895626bc2dd883c8197190432a87e30f5e1f8435887db0e5a175422a8423045a195c2e6821505fa09e403a87170dc20f1c4d788bd106e105c2fb91ed01f6378c27f80cb25ae0a0461b81b1164d0f1e32086550fb61dd43dc8ac3078d1b863f187af0fb61d0439682af23da16ec4d788bd082e13fc4c7815d05f5195e22a862f130a26ec32086550fb626542dd8e788bab11541168261042a0c8c93b89751046209c4b788b312d225c432c86410fc61ebc8fd81b1036e19643f187af0baa1d42116c7ef08aa122c11686570dc20a844af84810956478c4fb495f93fa19047b991e301ea19c48778a3c8dc3108c4b086e10f72105c69d8c288dc327f45118a291bc6104c69d465792be0a844f2848113d50bde2098fdd150108b622a82f70fde24941b2920125b6122c32b8659119640d409581250fb602a405390ef0e5a35fc3df86e1246208b24b0c2091f29257e32c89250fc21da421187b91852256c7ee809d199d256e15089ea924b16ec2de89e691ff16ec54447ef8916115419784230fde20f433885f90c0a12ac4528ac301ea34ec8778481139520f661491e3130a12044be47ef865e25d44b78d590e1f1dd43f746e99eda092c6e64455842a20f416d83f9084e035478c84548b6f173413c4455842a125416d92eb08aa132421e85b70dd1115610a90e5092a1a6c328880508aa164c5538beb1a951ba65168bed0dd21c3a46acc29118319cc4cf47ef92e2256c4b787ef11650a46148830a917f11fc8978757a3c62bc2387d1e315c51ba65f691e315b2104c31791e30fa61ddc47f930f140116ce544848114f915d63c487750c5e1ec430184ab089628ec49c87ef175914be51385bb0b7a23546cd89e685ef16ec2de8ba9143908b62dd88d4842b151432880230b8a08b4130852f07760d7c17992db000a2d642d982f706321ba47b38f7d1b8a2f3c0f38033042a1c3c36487c91c82407c7d2838d0ae916ce0028639219a1a743ab42f78ca2008c116852f05e617140028b5925b60d8c1af863904a60c645fa8ae1055a19643ed85b30e821e245e782f7131916ce3ed87890a5e0d7c98d899915ed12ee1d484af098a323420380b5097514be01188050a6a19d431c86510b6610fc2978ff320de0aec7e5452f845a00142d986510046171440285350cea18e41b2835d1d6a094c015852f0d3916ce3288023045a16cc83785350b8a001412982bb100a19d431c85931172185e02382788b67008c116800504a61944402836506ba00ac31c86750a6a171429784370b261a745f5869508ae352a297d0e5191e4692134c69304f108b601185c5100a14d433a863917ea08b413483a9095e15a421f860c84d34b6c116865105e609a47f9906f0a5e30646d580411072338c7f3452f804620145fa826920de3fcc96d822d0ca20bcc2e286750c7214bc6d58ce7008202a420689250ad2140a297c6590fb61e2419789e884d3008c11686510b8a0d74261826908f20c0c75a846f0d3909a696d865105e609a424588ca84d308b4261835d04d2281c23c846e84d3194419789b705e609a42118ac319fe30a2134c26906ca0d7466442698ca20bcc134422da5b61944179852f06be16cc6d58ce7228e08b43748f67048a3df2116d2db0ca20bcc297835f0b6636ac67380d7228e029c883865911961f6c3f281270f121d64247822c8b6722fc30b89b708fe257c2d98980917f18bc32c87db0fba1e245d588bf118216f44af45b38b7a478a297cbf50046201496d865105e62fac2d98dab19ce029c0559235111614bc27685690082462c23b452f804620145fa92db0ca20bcc5f585b31b56339c0559235111615a4020852f08f2462c23945b38c5e26dc4df8967119a258420992088a5f194401192db24020bcc32c87e10fba1ac43488dab19ce029c05581df12e648d4611906f1116054c2e8852f0b6624da4b9c65105e6125413446918c5e0cbc78989d0845b1a440aa822c918326646cd8972917f23044cc88be983708248f44c19936e284e23f89c8940f26dc24089d4845b14bc116926693d31ecc4e448d999ce035c09b469191b2) (ReplayFast.packedGroup 6 0x2fac8378ff30b8a04cc0258207107243544458efd0ffe0a420b6c015100a194402185930c9a045404e801505fa171433a863904f205b4695804721f21a1c05383691982222c1a58347118e45fc86a41c98ada222a021c01500863fcc83b92ce808704547f98805002a19446118b5f0392085402142918ada0b8210ac64d0a6a18e41488fd5087e073498e84b908c608543d581dd12250a4610a81dd25f9085683b82c6839304547f99077066d027604e81b1802a19d429a817386ca0d744d2409d813a04542e2869b0cea18e4536816d85fa09e47958340822b0bb400a409d8b8a19d431c8a6d0d362014328809d0d26010c8379279214a148a04ec5c50c72264c32888050087164c7f98a030bc6095a00ac09d210a005408a80fb00862acc3da4043813a04540118639099a076c021816d0b9a418c83f83b70c4201b478383050526347467385d509b61bbc36b86d511da01cc1f686d30aea1a9a0b6c115145a005408a8ab3185222fc56c4043813a045401182ff0d36219c0218639132616bc33b8015156615440e49283009644ec31e8fe3238a0ce208ac01502da2b5c5808ae3022a19620b6c015013a19440b681b1131105b604e80150ca205b44c441198b620f1a00ac11924e2005432089bd2275046632081190caa00544ea8115137d046604e811908f205cc2e68215004641fc2ea410b86ca042a10ac173013a133433a85cd0c72418c00a864117c619520b9c173002a190432a87dd0d2105ce0b9927116c505ce04e811908f205cc00a86410cee027431c85c50caa1f6c396897923da03d408c8b9b03aa11e4270851e8233027426686410c72194c3ec873702321734148852f00460edc0ed906320fe18840368f07060a0a4c68e821519ce17541578aa309b61bbc36b86d505a223b403983ed031e15d62ac81168a5f04642e68639013a190432980150cea29b45f142918232173431c809d06021904329801513262f8a0e4d19d01522a8208cc6410ca61f6c396811923da03d48728641002a0cbc5e9411992f200560e4852f052202742ba8023002a173431c8119076e41fc32086550fb21cdc2d98a6d182d17567008af30a8516ce036830519ce456c55145758522005404e8651036214bc320926d227616ec5d6847d176914be32086530fb61e24148864124da44ec2dd8bb113322eb20d8c5cd0cea18e4266906303610a46320862f0caa1f7414892710d5e11562d885bb17850f1e2dd8b2c8523027400a830110ce0a442e686510d3a0f1683f82f784a21c42148c09d098e19dc2e686390ca2418c0d88022802b00541488bed16c5005608c864123d60054148865102324cd45168a731bc5005604e82910232190432a87db0e5a008c8f680f5002a4a0a148c651013a05b408c86410caa1f6c3968f551462190432a87db0e5a3d5408a8a4282db171433a863914da05b210ac5cd20fe2abc17f863914da264c1db8a9f19ce1bbc1cb8a9082330a4408c81c9a10a027208cc1190ca202740d8c2f325b617140b6830116b236aa0b6c2f325b63fcc6d58ce70152095a08cc5c50cea190404e863914da04648428a871526045432a41198cea171404e863914da19048b086550fb61e2408c41158fc21ac43ed87750f85032e3018c28813b045404e81b101962bc455980fb02da07e452d416d956603ec31788fd11c623dc45a816d11a21abc89d82091d4105b610a863905fa17344c988f908620e5c47a847f0f1a4132065c115036203ec04e865101962bb43378ad1185103ee2d8816c8197032c0d8811501f6295c60a879c81f703fc729830b0cde2bf2065c1b1022a085447e88f711f616c423e84150cb2032c3ed82fd0b9a1dd407d41b1822a027431786410caa1f740d880f7225e1aba0d8c6410caa1f6c39682f7022a4adc16982f70c8219543ed872d256e1f7408a862f03623b8c46441b185ee190432a87db0e5a4adc10a81b10d361f7415781150c7218bc7b48b3511ba0bf42e681c91e2624fa0d8c641022a02740d880f7140906c632086550fb61cb417b8115256e06c4169c5b10b7624ca0d8c2f70c8219543ed872d256e24dc17b86410caa1f6c39692b7055e1f6439b82d30fc61ebc3f086b10fba045410a83230c5e3b8c4a4881903610bde08a8291955e16c43208c15227508b6390830a836f03fc8e492b6836311f446b4119a5ee1eca08ac1b1022a02743288ad10cb21f843b481b70fb61e2408c85bb18521ecc3398ab6836f108c96d896914ae16cc5284115836e171404e81b1042a18e408a82fd132649b414885bb15b62b3c23f811995b623dc08c8ab4822b045432c82f70fb506de52d81b18ca220142c9809d20de3fcc2e282150c7206c415d82fd1fe6185c57041b1813a4b6c32086550fb61f843b481b1036e1cb41e29333181a3d5411643c5813a0bde3c4852f0ae906de3288a7f124a1ee4211870f0b66256a0d8c09d0b8a085431c81b1036e0bf44c9926d0c8219543ed82f722761cb42dd8bad256e11fc49142f7a4da190432a87db22761e2439685bb175a4adc4cc892e836f085434d8641013a06dc23c8c0d03c230442609274845b44ec50984aa836f190432a87db0f12027429786410caa15d43ed41b18c8219543ed85c5013a085431c862f03620bf44c981b70faa458473c41b7894a458461441b1813a19543ed81b1181a)) (q (ReplayFast.packedGroup 6 0xd4e87280f505d10cee00a87fc85d716ec00a820712a22f641758aaa866b0054030820717090c0e0028302840f0cd42dc820715210cde29d889c866b16fc108c62f042217ec2fc919885b316e416c430b83c2123c28e8b0b0d26245a175c0ff05d30c2c2fc860511490b662dd8a8a85a3036421342b5804e270a0e4c249039105462e28150852316ec7bd428f86b22422144c6750c1909762668b12845b18cc19d4223a31a140a0fcc4c10a4507261f182b482a302dc1ba40cb96fa30a2056c47f1ca1018603080cb0362005405681c913b102b600a81331e3e1af405641339776251c5f986bd0265018603080cb02a2072611889dc82a306c41958061819606c400a8bbb128e1af403080cb002a2eec35e8bd904462e7a065c0cb039206c42dc8f1f13aa235424089b6819707240d880cb02a207e443285b914d619cc78f89c91b0a152c11641f9819605440e481b10b7207e2103cf1f137d07e60fc867305623c7c4668aa9139107e64cf82d9041a35b20e4c01503922fcc86c8b4b0ce604ce0998c28839300540d880cb21b22d2c33982b102a22f645548c291f2e25442a5886482a318ec0a841b19522005455585bf0c5e299c339854682a319d42e48a3281970054065815114563cb478f896682db0f2c0b64151802a032c4bc8151079628ac0b6c62f209e0f2c2a485fb2275032e06580151556276452382090ca20bb42ca8f6e826712045cf40cb82660054065413da3de3722099c13d02a200540b683cb1d8a1f6c099416d82a20f2c51591e3140104f600a8aab1606306c52341338caa3cb461340cb92ce2764796897880871a6c4204015802a010c09e80cb026618e4299836506ba06c40b683b7106a2cfc036921d210a34ac86e416d8cea094c4cb4133827a14cc06585cd002a04cc0028279008e1252099c13d019614cc0218f07002a04cc23c81f917d6094494584750c5612c40e4816c83f3193432888691fcd04ce00a813d019604cc0fc862b0a663c1c5f585cd040e0c0413c90f90102222c2e889130cb21f8c3d787e10d621f6c3c490d51ebe1354148873d0bfa16ec2258bac840f005409e80cb026607e43158ff320de4c8c2998f0717d6173400290d5051209e48338d2a83f319d42e6864d0c723304023800504f107761808866826719d412e8207055a010c328813d0d3a19643f187af0fb61e243a080cb0b9a14cc7f9906f002a193431c800516b209e44338f2b264a011c099834b05aa13540ee81f884bb04f400a864d10d1081e09e8533040e0052065c0cb027a097400a41b18cee10e444e40cb8362032a111c47f051d032e11180cb145a010c938862f0d5e44ec83d85ff17ae11fc3c589b68447088c065c13d1fe6201400a864d0086194417482891fce0b4406542e98cea18e45b640cb8cb21f6c3c480cb18150b465138925065e19643ed872d0f12112c3058f69054b16ec51842898b8a193431c848f12762fac6fb84fd1dfa139c199804106ea02e40ef813482db11d493f82e8827b04f4842865102da010c09e8b5f0d3a0a241808867182e19643ed878917da30a4531863f01ee266497685bb175d0a2651692711852194499a82a3150505b6021865116be0a249388a2d02da44ea148c62f051e273c3d8413d827a210c00a428f8c5e05cc3ed86530bf23fba0b9c789153504f609e81730ca2260c57d82a508aa44ea0b9c651002a04f423c898312d611540b942898b9a0b443c3422581fe244210ac64f052104f65af813d01ee402c5318e510c7e16ec976893283f327245b78bd5127206e425041dd88a20b6417d81dd1ca20a3c858892c83bb25e4478815d0941073669b8a7a82e72fb489d863f12a62ab40fc8bda82db18fc3038b88827b0a24769866f182a44bc7288956822b08dc175409d8c4e18841d0409386ca0d7440d4043822a11e400a809d0086024c26881cd021e074c21e83a28127045423c801505da043c0e980931d2204f2021c0150086045423c809d039a05b475d83371bbe1ada0b6c2ed078d027608a801502e6173417e827902da41fc0439035013905b60b98115002a173417e82790bde05b20b9c043002a05cc11292ce82e7194400a8043022a18bc0b98b9314fe4cd458e82ed056238a418282c703ba339c0b64173802a045423c869b05da05cc0f086930a3a149a049c4d10125045e8d29322822b010c00a81150a6619341e882ff078a173413c80870e2e12541ae91b1106a268c1db82150846045c19a84db11610cd619a832d00da0d4a08bc55911621b5c37786d50dc61c6c03986d307c2045a24ac64d1fe60da41a391b11b26161a1e8c015022a14cc02183c50b9a0bf413c8d2b008e3cac80f83d106ba20d432689a325ce419c6d643d19fe6297a1e3c1e1092a147416d43c58086088a1a5c8b9005618ac1c0847684bb08941e8825d03fa1e9a1a0c5931e0d0cde21b848b0c9e4182111ca2d162107be1db806c822b194400a8223022a164c17f81d3207607ba111c0430ca2088c2e6859324fa297a111c651002a04542c981ef0086089411141ef83de155a170c1db099a2c3c48042d1891e14da148c4c10db1085617f817385da245a021c0150cea14d40b98042813b11e40e9809c840f18e47ea416d88f2308c1768138813b0bb409d4043813a20142e280150ca2045402182fd16b2164c0b683c503a6) (q (ReplayFast.packedGroup 6 0x24ac7c384f5053a070a06ac5530b2a125c640400f8176337467080d501b238dc6db802f02923e2c0078c1300ca2fdc7ae84b523be09c4931400f82923e2c06c8db701b63cc406a8e37081602ec66e8ce10d721aec80a800f09e612d47c282971d0a15041cc8459204a0d1c142804b0af215cc19c846107e10e666db8051005e01bc1f7845900962c7c7c48f7d0bae3d7426e83990776056c0af906f0bcf45e478045d78f3a154c1dd821f04c201f22a0cdb7096a3e14017850700963e2421183bb09ba01f47ae82610bcd12d61c5840f9f120a147bf421382b6057c78080e90bad026e8e584dd04c238447ae400f801e036406d813a801f15040078f81013612d2007c0bb0816035471b80db1e6203646db81491f1611e427982971d0a150476486bb0e1a405435c9103005e02ac66e8ce1069e4414207905f08c2332c8f8915701d6003c472848b091e195c7ae89b1136626d41cc82631ca6084a04dc0db1e6205247c584f30176102c06a8e3701b236dc23c82971d0a1afc38386b900a2029c04d829d037a056c0af910d1e010a5e35f87070d76405435c805119b6337c0b1849d114e3acc0df81bd1eba098414b8e111812026c7c045419efe1ae488181491f1615041f483ef1f02141c7648c47035a3c022a0c6b921b60de412d83431f020f2416e44b588c63e1a1f8d1a511c9052614080d91b6e014406a8e37005e01bc06d8f31017605247bf83f1096a3e141c592f10d7213cc3b544b581b63cc425a84f3831e3b2225ac1491efe0fc414085d101b236dc02880d51c6e00bc03780bb237e405459380d91b6e035471b80db1e62477c6d58553009a0fcc01384b50b1d0fce1b58c8707761b6c7424149850203646db80d51c6e00bc03780db1e6202ec0558cdd19c20d1c82f814908c611847c38ec907e6064c59383d71b56037c0fa8540829302ac1a3905f050203646db80d51c6e00bc03780db1e62337467081491d9213cc1f68f8107924074270842289e7063c1a380bb164e0f5c6d580df0d2215020a4c0d91b6e036c7988f850502014406a8e3700de02ec0538f8709e60fcc0c98c670292056c0af849b15d63c02341c701018e13dc15381c28c530ea435b4601811a180433b84af04a6189c31486130c36094445b8b08830f36240c34601829e111c79745838b061614202912c83971914333419986c606640e587170d8d072e363903501521ab20ccc5530142224438f86830b9a0d6c5ac86cf04f219d48d886e300aa19dc1dd801f010a0f5403686ef0e360f84067827d0be61cfc20788030dce1c8c1a286010332432a050c0a1223a0c0448d80e90d560d6c38840a18c721ed43dc86750a6a1f448d280a10396134c1808b670c8e1a723e8c35b06c61f0e129802a8f6b0d6c18084d30f72072c31c8b6701421ed434e41cb8f72134c31c830116ce19d404685cd0a2a480c12881ca8f6b0c04269808d030e1ee433a86390a6a1ed407880ef19251ee604684d3060217343dc91f706b61f0c0c386ab0e22053c6d347c386b6041c3da47b983aa173435585531ac602dc6b347b58e221aaa3d9cd652105028605085530d5502860e980a08f571bfc7098d508bb318cc2ec45758c7215d23d3c3c9203a169c2118c7106ce4b8491784928f3b154c1b3478b88ea1e2c956478d9f3609246f6478b881e191c22084708f0f12cc96a445388a60db23b2c15f1c911d4e47387530fa23b944f8475393ae1f445224751a06a02ac8508e3e8e7b0d6c00a47198c5e1c6224cc69709311c863228f768e3319ec74f913a8c3b124409b460d8c1a1c6208ac62b0c3a045238cc9a705422852389ca850ec22c8a388c219042e00aa387cae71b4901a60628068848b034c71d41e780ae01cc1f491348027079c009824525291b862398475087e419a36cc5891e0d1b5e51a89c515291b5602686168da711a43fc46bd8b8e12ea35bc15122d51a9e18c806c877341d41dc91ec8d2311ac23481f48caf12443f64653a10a4a4469543b180322b4a1abc35707610fee1fd85ec87df3dfc1f78f868c1b0a9c15189628c0f06e427f40a186b602842fe460386ba42d2079c63906b60d8c2a680f28bfb49f401582190e25157e32788350abd178e1b2843a8bab193c4b245b386ba29722bac6750b8a29b2250c43f0941152e26283a90e31128631c8535094115261af80148a8f140c4214541809a00aa291c9510a462aaa297c35b06c620d2291c0ff17b114763398a0e8a0710dc7738232897332141b5435385fe074c1a941b38a8206ca250c3a9051112562e390b907520f1a22ac9130b050cde33a8336887b236409c4439834a41821e8c6750ea50416082802a87970c7493f8f3881130db44e3808886771cb43a0833a878f2f1c2d643c5898e461c3b243a387a60f540108a6c87430e845a98eb0874306540cc8ed686eb11f44e44353821a0222014c02919d90cee8cf8e03234d06a63f187af0fc21ac43ed87751dbe235a059c1a901650cd610e806085d70514409421181160db2103cabb036906c62dc8210826723747288a36805b00b400a8207177500b6103801505d600b40d8833506a604ca19ac33b005b0bac1ba81b10b760cd417480f50c9e10dc2458ebb1b5a2b1c8308347034a06a409a802d008223a219ac335040e0054030862f12a24cec5a78e3917e50dd617585bb0362) (ReplayFast.packedGroup 6 0x3e0c0008f8707ca035405d80a31c6e019c79880d71b6e0744764807910be00dc7804079805e014403786f30dea44e43658c511b520a5403c403781ae36dc06a80370fe5074600082cb1f0d019e0078f8300023e1c1f280bb00cd028e0078f8300023e1c1f280bb01a63cc4033c4f5032613643a78709037d00de005861f0c5602a466e8261044500060078f8300020f9c1f1840f1f150006005800f1f0600040338f8508c63dfc76480371b6e028c1628f3120b6311c78081d1059d00de7bf800b0c3e035405d80ab0152035c798818f001a0a047c580371915019e000806708f2002c30f862b008211cc1a3832080cf00046db8ec9001e3e0c0eb8f3109ee035405d818f00ce444c82d87050d7e070c153806880cf075c798818f01aa003c7c180bb1b9e1fa4161800306320c8c03341d78016035405580a70152201c71b904b0d72440c7648c471e020b3c0eb8da280033df40008e3703da3cc406b827f0426066c76442139b6e00bc037800b01aa02ec88d91df1b5607cc89541ed9efa035405d81af03220b1c13f81ed1f0a118c7bf800d1d9107b6192827f0322000471b80d5001e3e0c27b806f10fa26a2000c0d5001e3e0c05d80d101a636dc79883250322028c7c2866d00ce000410940a388c60a3a033c4f722b1002e06a800f1f0602ec00580671f0a028c6db81ed1c6e034c79884f705ba087c14b92f11efa1afc19281911b150b7666e8ce107ce0f8c1f08f8b1efe3e04234846b079e489a14bc1ed1c6e011c0338f85014636dc0698f31001e3e0c27b800b01aa02ec66e8ce1043e4bc436185f30f0a3e2c7c4841d18b20eec8c58564843f07b471b80d31e62028c6db800f1f06000c14b8f8b043e0a3e1aa8f7e843f07b471b80d31e62028c6db80d501760a1476491f118ed084e0288191163e1a0a0f6c149014636dc06a91cb04c2098c7ae804d043e154c7c441c187c23e020a4c00f1f0607b41f840a381463dfc00580ab19ba33841a386d31f11028e0688e3700de035c79880671f0a002c0078f83017605241dd83bd1f020d24199878709363c040af818d0146052c0738ec881470f8c02b84f70dea028c6288701053a07020a4c00f1f060f8c06b8f3100ce3e1400580d510421e043bf91310eda405463680d11c6e035c79886db1d0a02ec053807b0426056c0af849b015f1a84780406780ce003c7c181491efe17cc7c580371f11019e1d98e37001e3e0c0a48f7f0016035405580a719ba33842308f310a160b747c48067051e3e04276849b015d019e7ae806723721372147c3490a1601342a98ea9190e114c1b581ad08be0a3a16ec1491efe0ecc6db8e3701aa003c7c183bb077a3e041a484652272125c16e806688cb0eec00583b31c6e003c7c183bd1f020d243c38f01207a12c40a48f7f07c6015c66e8ce108ca18b476485a5032a2dac7c544619b6e003c1aa8f8287e73c042428f80842702ec05386db00f6414c10943b3801e3e0c0a48f7f01a236dc069837d9e620d563e68ec88293118c005c00f1f0602ac66e8ce11f0e002c2788f8502923dfc7c4846708c21e620a4c00f1f063e1c20a814885bb154c524414982923e0405380a90156003c7c184f51e62201c71b82dd04c2098c7ae8e1107e10b7605380a90156003c7c184f51e62201c71b80d71b6e0f9406a87c90d9244c489c849700ce0df42ac85530b1d05260078f8309ea3cc405380a90156201c71b80d71b6e0f9406a834502924c342bb4149801e3e0c1de80d5015209841318f5d1ffe165c1ce876f22720a846d4400b9f0e0fcc7bf800b029238da165c19d1d9105261aa800f1f060f9406a82dd0f021dfc89890150292096c7c04149829213747ae81f1059505261dd814885bb03540078f83017602ac66e841d07760ef47c482dd1f010d0e06a91392095002e1f98f7f1f0e002c7c380471f0203440078f8301520d0c033826f1ffe087c2a98b1480cf36dc6d580671eb90d0e1a2800f1f060f9406a92728017003c7c183e501aa02ec0558cdd001610742f983bb1f123e2c16ed22105ba17a42b48b7885c7001c978400b81a63cc402b800f1f060f9406a87810efa44c4171881700150b8e0688db7001e3e0c05582811f1616a41e783b306861f7c2ac82e2892f477c6d443f3801e3e0c2f98f8b1f1215ac4cd40d5801e3e0c06a8f85070e3dfc7c4828507e317cc7c542139d0a084c7c040d59f12035414283548733058c655817e8643029c054883506410d567c58297801e09c62f98f8281ab003c7c180bb142e3dfc06880d700ae0f8c71b8f311f1201bc06a9015006e3e2c1408296806f015c0078f8307c6035c79880d11c6e01bc06a86c5163e3df43ad81ed006e3e1c1388f81068a0e742cb892a84e3035c79880d11c6e01bc58f8f7d19ba3384138429789e646fa01bc0d71e62064c01b42718b5217d41aa8565247107b60078f8307760ef47c0814986920b7206ac04102920eec1de8f81069203541b484591d09052636d81271d0900de02080d11c6e01bc06b8f31001e3e0c1f18057017600dc7c08349024e3a14764816301c2035436486c50d96444c58f87070ab603947be81bd058617c47c340d587e612742a98f5c806f003c7c183e300ae0d140688e37001e3e0c1de806f01ae3cc405d80d51eba00dc26e82630d8a1b2c0f6875b163e1c1c1ce8f7d0b2e))))) (q (q (q (ReplayFast.packedGroup 6 0xa747f4409b80d23e141c383e300020d247c080670f0205dc00d84ef01920354091841c80cf01a47c283872615002e7bf80691f0a0e1c1f1802f003613bc000806706920d647c08d2b1c6e030c005406788923dfc0348f85070e0f8c00d84ef09061e4c3ca90db0f02096c7c0847509c20ffc96a9237077638dc061841c806f01a47c2802f003613bc05780371b6e047c99184491d92026c7c1851f01a2120c3c9823d09c2440c3508066813700dc6db80af005e4c8c00d80d31c6e047c79881c519ba338407583df07a60c0c8164037815e00bc00d809b1f06220c99180eb06be00da075c3f701bf0004213409b81a638dc1a380690036026c1dd83bd1f0211bc818409b80d23e141c6904b0d861e1435d9015017a006c277841d07ce0f847c5809b1f01034e0348f85005e0004853901f1f06034c6db80c9071a03543c0913905e209bc7ae40af8002037c0748ec91e0206540578e3722ae1bb43c2817701ab00bc80f8f83000202440348f85003613bc064838d020d02be1a38ec901d23c040ca80ed01d6037c0348f85003613bc66e8ce122ae444c82d87050d7e39f4798811f1b6e412c1c68f831f120fdc3fc4069891e006a017c02f1c6e05ec79881751e0206340ad801b00d202bc062d0991b6d02be27780c5037e1c1489c80af04de30b2034c02f1c6e05ec79881751e020634038815b003613bc7c180cd037e1c1489c80d51efe015c1f18c6702de36dc50b829b00d105be7c180d51efe0f8c0178e3702f63cc400d84ef02b603340938f85070e05ba06ac00101aa05de6738db681ab00bc71b817b1e6205d4780818d003613bc0ad8f83019a06fc3829139030213340008ce100be035403482f11eba09dc6bd8cb523e1041e1dd83cf0382107206ac02f1c6e05ec79881751e02063400d84ef02b63e0c06681bf0e0e0e347c48f8508b2050406a402f8036056c27780d31b6e0744798802f1f06041c1c6848f1f09041e05e904b020e1afc7c387070cc100be0eb8f0102ee074479880d31b6e006c66e8ce1005e3e1422c851307a60d9c2a88f88805f02f40ad84ef000200bc8b68f7f0716412c35f8707037e0cc40c88f871efa0fe445d402f805e02f466e8ce107760f4c03d902d0d963e1c383833083af074479880d31b6e00bc05e8075003613340ad84ef000204fc73e81850e0a1c0c344913922264054825807b0776075c290801b0a0e3e1c76480e701c9075e26685272422118c50b41d183aa006a0b7cec902cb063c3b8810f0e01057682580bd195d052638082990385048e1de8e36821f436c88183790022455a083c0cd005e412c35d86bf202a1c1c03d91531cfa0eec1f940a39a26311a01bc5951f11006e00d8f7f0146049c6db803702463cc476487cd08463e0a01bc0a300363dfc01b8db7020e3e0c248810f02463cc2087c3d51c6e0f247c08f8907d20d1463c8db7017a00bc1dd804b0ebe405403d815b02be30f4780410780363dfc1be81230147006c7bf8f8501a636dc08783bb020e416c0a48f8302ba3cc401b80a300f905761f1838b10421e04898913905c60de20a4c3d5079238dc0078f80821f006c7bf838b006e00048c083491f02003c12d8e370ec6166c69581750e0e3cc40ad8f01066206347c38c7f084a3e0a083c6bf07160b148258f8307aa38da00dc04b006e33746708c2b00364c8c01280eb020e14cc67e4107868e0e1456e8d0c8037041c01b804b18560d1c1b48001005640d4087801b050a3e2c0f285451eba0eec6d5833f1c6e0f54138410f82823e2206ac6bf015f304c7ae40a381d205bc991403781ea112401b8f8309163e1476480d101a636dc06480a3021e04ec5408927035e120c3c9879722061afc623904b05e231cc0b240a3815e3dfc1a3845b006e3e0c0698db70192122c7c28ec901a2337467084f709e23cc47c380a31e02311c82d86bf05e23d7434890b681a700042b340d180020e342b38db6815f02bc2458f85006e3e0c1c38ec901a236dc08f8f3109ee2e72068c2c50f9a416c7988c470b3e3c02057c48b1f0a00dc7c183e306e60004764847509d613a405c827b050e3cc408f8db701924a1478080a382de146a03ecf01188e3b2201bc423000200dc7bf83f7085501e6131882a806f0f247c083e907aa096471b803700ae122c1dd8f311d920004084810f027644647ae84dd0d921b148898b1f188e179c7be4067988e3c0201bc48b1f0a0f541e48e371f02047c6db800f87160d141f492732095002e1de9032800301f471b80d11b6e01440008f8700ce3cc40c9800f1f0613d401b83e50016035405d80a700f209bc6d580690d721afc383913303863c0414e82d680f3002c054807880fb00047c380671e62064c0078f8309ea0f9406a80bb029210743c18707037e01f474280671e6200dc053815b02be02ba03ec00f1f0600047c380671e6213d41f280d5017600d40b181490d9a01ea033c00b0152019c130807983fa095a033c0670d92029c05480ab100e38dc06b8db7005e00dc0078f83017615dc03e8f81077648d2033c0a7015202ac4038e3701ae0d0c6db4037893600dc0338f0100f238dc0b08e850096002c24d803700ce3c0403c8e3702c23a1407580010bca316a03cc0010016126c03385e51e0200dc0ad80d31e62057474280eb2649019e01b815b0016029c98e4037801e) (ReplayFast.packedGroup 6 0x8344408605222d00c6018860d07b216e40b6403182ae1832017c0471855004626584cd0059003600285b68017094405c400180163a1403d8db7002200347c08f89050a3e2c0008f8300ce118c7c38ec901c206741408fb68003004400083f7084e0eec7648001002200bc71b83f7001a3e047c482851f160fb401880371f0d00c603d8db7017a002c7428031033a028c0be8f010dca05848bb402f87aa45b200dc9191749004600d800b1d0a00347c08f7f00223cc403186e50eda4054829849b005e3e1c24f8f010072056c0b88e37006a223a01cc0111e6206840aa402f9efe00347c0834507d23b2400d806506fe018c372876d073a165c0178559009d00be7bf800d1f020d141f48ec9003601941bf80630dca1db41ce853120a6096c017800b1d0a038402b80730002336c66f8f8b0aba166488c8f5d00721a8c0f4806905ea3c02034c057001a3e04039800b1d0a03841a280390d46004479881a50eda414c24d8001234601a40f187d70a163e0c1c38f8480d3002c74280390dba40540088f3102b605c40818e37040a01fa031cec90016018c742406580163a143b1905b00c74bcc623917305863c0469e8f7c805f3b247bf800d1f02002c7428db70062018c017825a80c7002c7428db700363b24070800d1f023dfc1a283e900223cc40398a1707163e141668f8b006e3e1c0ce80e50dca1bb43b68767073a0dfc2ef80c7218d00de008874d1e6100be3b1876720b61b0c04b817c80373b2400d8f8307763dfc0088f31000200bc71b80371b6e04b423a850f084900de0068f81006e00446628f30805f3b2400d8f83077600347c08f7f07d20044798800b1d0a407c0b88f01032a42646db8031018e00bc6628f84805f0e2c032810f0d71006e1dd800d1f02004479883bd1c6e011c795831b02b63c04067819500163a140708f7f00223cc40068f8100361b9488986f103ce052c13d849f1f0e0694403840705023e2a00dc195001605f474240118022006c7c180cd001a3e041f5819300e6002c742802f24ae3b22017cec900163a14070801100363e0c27a80cd03260a740e187052226039200dc0110326002c742801b1d9205fc889905b0e0a1afc0178099037a42646db829900c500be0088ec900163a14070800d1f020fac03983d68037002c0348e84802300bc7c384630022026c00d807d142d026e7c3800107f2318a03ec7171c6d00460088f868037002c7428163003500462318f7f001a3e040058e8504b63b2482e817e801b019c008800d1c6d019e03d800b027101061a783fd20be010444d814302a501061a783fd20be4414012801901e203bc2388ae12685006e7c1801b1f0a019c03e807b1b6e1fcc1308041009a470203ec38700fa3dfa033c01b00163a1401a8f831f0a3e041de80671b6e01ee0008ce680cf0e340ae401b9f06030c0058e85006a019c6db800d1f020ef48a9815d0d92285c889846300363e1a033cf8300163a140968f311d92019c0618035077a05fc689807a80cf00347c0401b8016006c74240419b6e3d746d583a680230044000800b015d004624590f8801b0d240058e85001a01f42318f871d9206740be86e520b6405435f904b1b6e01040968f310916146436d400d801a3e0c1e48066801b00446db848b00190046061809b1efe0f8c0058e85006a019435c90db06f2004476482c520b6002c742800122e603947be8f8710060fc2057c3cf1a5620ec87c400da1f238dc061809b06923dfc1f1804106d20eec0578f7f001600047648475026e0ffc117827b001a066c40a8f7c815f002c742812d1e623b2436d818f021e1b1204dc34908163dfc0058e85070e285c7c280411caa04b424583691c6e3cc41dd86db265a3b2203ec001013601f40bb409b80023e1c0578ce7013502be1fe8001015e40c424d80bf0b4e3e0a05fc00b1d0a00041f28ec90836106427a841101463cc471b81711a5502be1fe83bb07920f3c7c18e3701860f9476480a380de002c742800101c20674863817d04f61b9447590150db63cc204dcdb700fa002c74280311e02026c1dd83c9079e3e0c71b80c31d920584051807a813744141a48001206249e42f2905918f60da41b3868f1f06013496e80150da101f600084631f0a0e347c1901d079212cc93c842480d3056c0b1901f1c6d019e1fa80de805f3e140d7800b08f204da00dd2c51d91002e034802f0036000400582f90996130471b807d1efe026c0338f81203a0f348248f831f0e147c1f78f8b0186167c78083a11d92128c07385db0a55026e03e8f7f00d23e141c3838b018a3e0a03ec00b08b600bc057932280cf00bc000800b05f238dc00d84c109de0fa41a280671b6e3b2408f8f3106f2063c05f81650ec64a9c0af905b0e0e3c049938fe90d420c340d38f7c80cf00bc000800b05f238dc0348037801e3e12005c00b1f0600dc7bf80691f0a42646db838b00163e0c84c8db7005e407c71b804b20961ae435f91030f2e019c224811301d201f2033c0691f0a44f400d400b806e3dfc0348f85005e00041f1838700161e043be913900ce3e0404d8e37209636dc08f8ec91e62063c087409b879e0242005c0371efe002c04d80691f0a0e1c1f1801b09de034c6db80c9083a0eec8c040d3806e3dfc0348f85070e0f8c00d84ef023e3b247988287031e0334087870101a3)) (q (ReplayFast.packedGroup 6 0x16ec3e08852825b04b434281770322227c0a6814f033a02340ae419d8102021c30885ad04a6212c1e24191913e0234038807302f301bc44690851132225c839879f1a8505de046817702f204b40d6867d010e02340c89187078a0eb430881f3196d0646096808d0cfa06b481886370c8e391c23b8357016a08a20bcc89f025a06440d68429069219f40b88179010e0c0431b825304a216ac0158da3201203bc316865b0c92191432f865d0e9236349198f4c832302340bbc89f02bb22340a9c8ab00e601bc83987730f5245242dd80710b46327443d412d82f20c0431b8173025a09ac34a411f82a60c047a7811f025b01cc03786770e3e05740968c5c82bb1c7c8618677011a448412f806d016e0ed20a9c0a310c62144038887b19d208241518832825b369c0ae411f84d646da081c8910e3d028e43988ae8133431442640918ca200c2009c561002502162de89ec80f73ae4406401ba1ca25dc00d835d00f604243e1407b890e439400c8437004601ec042851f08ea047c23881750c962e0c20282b324b22e946ed8fd9071a3f7a042c3df00f7006c0028019090e0d7c63e83b70d4e0d742e6897721ca10dc31d902d00f6496c235853323264694015407b8046403c5e0815324b22e9403d87d30eee2f145f78c03072e040a03dcd151a220e1c685401b801e31f42e784870036387c1e4807b073e41ac23a407b801e094c54e401b801e173c872801b010a01ec27284e70172024410583108123006424383190d4e13240119259025a14f432590e50c7646940ce407b801e121c2e78019086e11d423881752082192c5c18ba7170d006e00c86a7001e173c00284c90c760f7481683de801f02640078459034e421423a87d7023e0484286801a801f006417980990032003c22c81a700f6028c048891482a72e0c8a392291015024618c92590121028e0d88b9f06324cec048cfa301463e9c1c381771f4901ee04c845b210a0064002863b00f60644011400f81323b3c0488e2701323cfc0078f41077a054c0d38f3d070e122c7a141a7868e3b32007c00f1e7a2bd4211400f9e7e108c0488e27090e3d0c0bb800f1b3105de06c81bb084d054e5cf81b1171d026624590e50122421400c843721de4b8404c817702a611d40ba8b8313820d1c1fb836b009a00b492c8e1d1e9a252a0bbc0b502eb11d45748470813343bc8729067013206944c54099a1ca43bc833843708ba0f3434792e10122421400c800502a6078c276917f1706100c9508d4b0b5a008c48a827924b2164488c8098812305d400c90850916024405585dd0b3610dc7668e1f069a0d1c6a58475034e47842708685191a008c0bb41a788ea42145de906682eb42142f78019086e43942458ac70ca605d4638901f008e419c015834708da24542c88500833b006421b863b0c9622546974147800a07ac6fd8b20823707c413c40598362276200cc0190216067475d848b1b5a100c421838100b219fc33e867724ca1ffc67590dd035625ec20f83d5023624a202cc64f086e18ec0fa8825116d006600c8ebb0216001463892e1068e08cc015868f0c2d00662458ebb033a193c21b85cf190a0d8400c812500b20b9a00cc10b033a193c21b845908e639ec1a384d50806496c1b580190cfa19dc932814705161ffc0d5841e803310dc31d80190625042e0ce810b1162122c29b410b89161a0431081990cee19f40ce8155086e0b941db806d10864a2c1c18e7b0ffe06ac86e8bcd105e093c08541a189b6427481a404f809e3fe20cec19d09160014793868f0da905560aa85c9000a1b520aac155033b0ae415b85d30055066e15e8aa483231a741e841558cea22c4245815482531a740f54019804e0064012864f216a064483783b1033604a422182b9004a330c0d3419b803200940cd81991a6106460128027216a0064327819d025304a45e4864f25a2100c22182b9004e00941d882b514aa0644741419d840206740d041a7812e2d6a0d0c2b90baa009c00c8025216a193c9688bc908064b1c19c8b5a833b0ae401384430032321c093863909b6025c2af419b8c7214bc26b413d827a39a20cac04d097106468909264831b0d9c1b680470d4900ee371803b0ea105d60ba92e0830f343c32a41819eea372a0bec761168d05ee62189b682ef1ff46dc8c0117fe4a7c3db8f1317dd05d6012853f076105ce18083d082df41ec3ee920d057905b6104872e82cb1a1c8674163899a29c20b0c2010a91057e3428278818b1a5c062415d8cee1eca0abc2ef0c39055629d81b2813b186c04e414b8a661b62004c5e10011050e1a783fd19d61fd209cc64b069504de2e48be6825b013c2c541238b9212ea089c63302e5041e2208350813b184c04e41038b764132078c5b520e103b613182651ea503ae2de8c2881d319d433b81ee81cf1a1c33e854681cb42bc343931881c316ec38c40df858208043d540d5974a2e744968e531729034e3388dfc819b0d6c2fe40c98b760ba2062c699060d030e17e83d0817f16240e540bd809a155a04cce1d013225544a08935072e3f42057cf110eca3d1a051cfa71f460e2c6e2409b8b861aba04ccdd907163f3a04bc6391ba901fe0ab89d9169a291a03ec359134101ee5c68bf903722562034c63914c9019e176830a80cb134c180808d030d018e1248dd280734ad46e940378b72) (q (ReplayFast.packedGroup 6 0x6460bb8112831f08043d88119a0161d8408c418d8c5e1ff43d8418796de47a44798acb01fe18fc0c340d395ca034c4fd418581fe43ca01ac035031e0dda0bfc651068105f62c980cc816731d4059417b885a13ea0bccea9031905de49287610f7d05be2dd811282db019c5a4414f82fa2a9209cc13912d905262de816c828f3e5c3058c4c827329d45274007800e37d2093c35d216a14e42bf8556810b16e4042411f8996066403440bb8b7a0a9204dc0670fb618bc93687b080cf019c04d90e501ea006432a85ff0bf602ec08f8a4710121eec39a8019057e27ca08fc0bb00ce026c87280f50caa17fc2fc85fb023e2aac2de890e823f16f47cb40bb80ce00641af85490402047c51280bb1509047e0338019023e27cc1528112823f019c32a85f90c5e02ec54890850826482447840bb8caa17e4317816f1bf9026e03380190136047c52185490b7a08040898aa481371964240891900ce006432a85f90c5e0d7c2a48b910402289404d8a8480d712045ea40678caa18fc32c8149028e019c32c84790caa18f4093837100d60e0c05d81390c7214cc0ae889d0cfa1a04932828b079504e62e680050c2a188c313844308d2057409c8711022a00545ac824f232e028499181348177196497c86550bf202ec0a6c30f029902ee23f817680d7195431e865908f2019c09392f9028e00142fc86511bee4a2c94484e509ce1854311814f02ba165405d85810b92244c816806b0a0205de0bd8b9e82bb08640a9c3630029053e30a84fd214604520a6cbd913923c7c54c414997b611fc5d0414780ce0322096c1b1223e047a033c067024f305c32c409b82de026a08fc1b117e5045e026881a82271c642fc8605227d043e31c8116807b00f4354410d807a325206cc03d18a1035e01e876a81a3154c7b540c998d6216450d40bb8c9a2bbc11c8580815f45246d740998bc6180c22e40438982138402140578cea06640f74053815202ac4174041972e01045f7805303622fa2029c9d100822fbc02986590fb61cb404c8a9f002a15245e58e511286028402b8a3e813308040208bef00a619643ed872d153e1d845a04057a4622d02020c9d110e60102029c05317de11fc2408bcb17ca439454f80f503622fa41af80c91761014e4e88479189201061538b76800f09247d040038e2e392467380a70176036406b8fbf00ae01ac04c8127022600f47a38ed9031e014c7e284f71c92341c001815b015e1a84020849b1f720f841de80070e0603448df40078eda40541cd8007119d000e0c78bb70ee2000c53b409999ce01ac06b8f470e2e3924749811f114e1b24889817f1db1015e7d88ce701b23efc1f180d71e8e02ec02b8fc509ee0e1c4db8ed9050e063c087814880af00f4673806b01b23efc1f1805701ae3d1c05d87171c92049c76c8e93031e04347e3811f0132345c4538323064a0b0c3628fa90ed6224c1408fc8823f3924089c26104c647047b7410d831e13d41cc40b38c964932051c11b077d026638b81271c9245a41bb8e9281132a9455c819a80f7076c266869b1aa602cc1704073811a4a0a038c4150b7630145f891d680cb03d4032406f951e23bc03b89f0807b01bc01e88a3108a0cac431406f807a01bc3ed865900e2218c04c80150402053a037c10d011201bc37c807301462a94842807a814701cc191803d0ca2006a037c741014601bc0898741007a06c40a64113821a1d0408980a1028e218a089c855109a21c2086c741025a044a037c06f07761d0408f82010219047e01e801502990436431803d0e5a0af430280e08147215c426887480df1dd40374099807a0d7c444847f112d01ce01e80a30caa218c43d8071109a1d143a387a119d208042fc8073023e228a039c03d013201c403985491132350c44b409990c6054c4518639007a028c442865110f6196404c810d08f203d417e85cd21de264c7f34153836200f20a7cce910f501be039806f2215051e3a086f900e201bc4268146829b21744268876828f411c4084113908e213442441038c5e1ec460781128147218c3ed80898e82213443d403d814622141518851011200f4038807300de226440e8103112e350c3d186ff029d040e457814d113e1a5c01e81030992051a0a6c03d103a028c04488af00e201cc0378899110a3ae40dc86f7095242042178431094e225c26a86470611022643d803d103a22bc0a68153113e124c07a808882a701c4037889702ee1d1437e814fa08e218a0a6c14d1d721bdc8a48176829b028c442411f8c621b7a01ec8af0146047c01e410d80e20434428403d807a2144096c87b00e2043643191f5108900f601e807100e642140bc403da10a00f2044c09910c500f608680a1025a00f40a6814f0b9e028418083a90c0247dc43582790052022201ec03d0752053e03988a30a5a22aa086c4c7025a0c0444f810d030a223401e807100de054c20a83ad180e388a086c89f02ba01cc44f810d025a01bc0a690a31c96053c7168cd90321053e192814e821b06b4086815c832304b412884c70a4a0c0442d410d85ee131c292812d0152131c180885b021a094c1e2417990f6226444b8d430f461d1c0bbc84d10c504b6046812d00e201cc0bc889e825b04b4263889f02ee02340c8841511190646180863700e209d45c08f0b0cc63c8a0bbc4292399053e038887f10de) (ReplayFast.packedGroup 6 0x4d4122832d1aba0b241de8ade8397154c3638def1fe23e742a985550396130c020824913760e5c4e941cb8066433c19481211fae3bbc6198f5681ab00cc0a981c9003e154c01e810103861b1c2118555010619643f0876901aa0e3c7fa837308ae04bc194870f1dde0e2496d8def18663e7206ac01f0402035432c87db0e5a37740e58ab301f644ea0a9c1c9003e154c01e842302a5070e0e4801f007a108c2a9854f0aaa020c0e18ba7091614020e1c0330106072400f803d0846040433a855306ba155410092db02a6070c31e80d30caa14043ed8457025e1cb4194870f01120e2420b8def1f3a30cc77741c386ba153c2bf8437158e122c09a843908e1054e0418dd11f7e0e342458fc48203122c0e480230cea00f4211801f0aa60d742a785550ca2020c2808ba701a610dc17981c281a7417c2bc83fd111500f60e4801f007a07c42d9403d86ca072200fc1c90a92034c0e48015007a0284041801f00d649c47a48c2880431fdc3d8401f8066008c17f80150b9629b40ed89930c32188402080210746040c00f85a10a8601b40fb846305262dd410d858681a707242a48083020201040818015007a028406981e2820711fc3598dfe8203072429a8015100a0ea401e80a1051a07f421f8033095e19d42b2849481a719e42fc86550fb6040c4e7403d8392005401e8535100a15240a9835b01a619c433c85f90082195408087db02060a0a069c1c9007a152431781d703ce19643ed87dd0f1207a4020899901a619047f58a3a83d314d440280150b961af425785690941079e0e4854903ae0796041847f03c72dcc3ab41d78106072401e85350a9200541ad8153100a040402081d708fe01ac08f931b25f209cc57882eb1675075e0e48083007a14d42a48015100a054c1ad81010cb21f6c3c4804113321d0400a819717aa047c8de41978cb21f6c3c4804113321f843b4872d082e48941c9824b16ad040601986bd095e094c2b4802b081a11340778f2e807b072400a835f0392020c01e81010cde11fc32c81970fb50406578808303922cf401ecaaf17ba3cdc32a87d90e6e1f843b487db0f121cb4011801508fe394447e88c91eaa0abc099811f1292112c228841723d210d421981010726080c123803c83a3131402041cb8bfe190415e8a5a839306c400bc01700f301e45814017a10a005c0418aab2676072499b87db0e8232245a541b396662d2a00bc017036501ce581807f23d1005e02681b10106005c03981cb005a08040e8848123d22be20e8c02d040206c46ee8b02839701cc0d88017009a02342678207160502360d88bfa80e7005c02681b101062c0c5f990050fb61cb403981d313564472039c08317e612043208061040207ec5a5404b8066076c34d82fd0b9e01cc80c808d123e012c861822104f1005e060804d03622c0c32086550fb613340ed82fd002e0c1419d8b4a81831a6c17e804d03622c0c157864123d2229410080f50a46030401641c988fe2f620e2c2f30005070e019862d03ea273415d416b810602cc2118c7502d507061ae8365106906fe2098082828f16c40a341bd8b7a026a0dcc2d30f6106d652a836511d1069e1af802c818340343e54079809a47a4100802d036a03d40d8893d0a4501360d88aaa806700cc78e813125d200ce01981f1009a3422019c6370c7206f431b80c10c7200cc2ca8cee8067069c31b80c1038201e401985590c724a6c38a90e3202a1ae49c381bf0b2a4c840dc40798ab2030403c8c21197e33340e485f3198e33542b58cd6838307046108249197d07061258742834f01e431c86370b1a34fc2f981a71a9103068d98079038607140df81c100f203020dfc0790c7218dc2ca8d1a818318e410e8559018215b469f8d2719aa092c92440c18c6e18e40188323043a156406085f319ae092c01988db1a5103066a08d21199a0a041258033037e1ae436090db0e520dec0608d2d252631820e2c0790ae215f469f85f31a91070603c81c1038731042b68c450be630d20e0c07903823484693856d0be634a20e0c55900f21a3434581c50ada34fc68d81c104f233549498033037e070c69a41c58c72184c30786370b2a16020e1c72523590706026932a837f092c95f41b999aa18e434686370d1609e463280310ea60cd41dd84dc80f306e431c8637037e165466a824b0c7218ec1b383d5077601e463241bf8c7218dc0dec595188106e602686390d1a18ec345821d005234241b783d5023506ce0d88b0300fe06b68f48aaa834f020c6298d1a831302d412e4083810621cc4db82a716b903567ee8aa481072e940418ba30c5e12ac2d88b4322761f6c320806715b1020e5d28919174a020c06a80670fb618bc2558e7681ab28945428ba50106019c3ed872d0e26080400a854901422e5459192ab1259020e04182a7136d020e5d28ad91eb2069c0418a69142247a40da8201002a1524355822516dd020e3ed87890e5a2e9454291e9036a080407a80610a92035450f88d305fe15d426981d3266606244cc8083079e28840a8883e81ab2e942a4811f014203520d3c5bd0f9d058e31a807080af1a6c0ee805702c5030606082630555061e03387db0e5a02143b08a08827319441798001030e04e20cec62f0f6219e43378113155d032e0d880ca80d711fc035419180ce1f6c3968015040206420cdc4a50f61)))) (q (q (ReplayFast.packedGroup 6 0x104041809b02062dca00fc3590369000e01e802125b6171429d8023017a02cc0108003010600f403586590fc61ebc3ed872d003e0804044841709f22ee40cb40038042007c96d853b0006154c01fc0210b8a02f48e08021007a15d40f0869b00b2020c08f80c305fa308c260833d008242848e1810319ce1cec49c400380b24b6c32882f30046000c8f840238aa6007a010c021210a008c01080650216008401f8065034e008433b802300ca34c484d8116807f010c01f80228087008c010810b00c9008e01e802180ca010c0108073004619bc034900b154a443c614406980ca00840398023003e08042d881128047007c1008f37155e19543ed872d022647a41608aed01f603fc05088fc8043010c0108c1700f50086032802300ce1f6c040806924e21cb431780210f62173407b8b43166e1d848cf820101ea0bb404e864d254614bc079823705cd0276011809d00c901ee02c80650046019c3ed808100d23944938872d0c5e027c61d87b112161d84918820100f60d8c056809d82fe0bb404e40ad8332019c3ed87890a6619340f1852f023a054a04fc62f03710206032927100ce1f6c31780811e921ec2040d27100ce1f6c396862f0142063c00a4069a0162af2011c02300d2019c3ed862f24e21ec2034c06900860194805809f004616c4040891d16f6394c0858b6e813f0a9c02c40818b7616c40508bc280f718bc5a1813280d3008c03387db0e5a01643178f4900f5010e021806506be01a4039cf4900b218bc03987db0e5a01ee3d886050cde292c7b48c1480e7019c32a86590bf20792034c04300ca047c01180810086019408f802300ce1f6c03980a10c5e4244805807b16862f72021c065002a0804056804300ce1f6c3968069013e49c408c857a80d3019405684c10cee0364034804300ce1f8435880590182020c1538413171602945c440d9945a010c03387db00ca0054100819c808702b40218022815b019400a820117da02b406c85bb01c2478c52d40d995c6282c5e140c180ce1f6c3e28bc301ba2efa056c0670fb618bc0568b43178502b62dd809a80f702b40414073821600f2032c1b100e601944a3807f0e322aaa039cef700cb019403387db03622d145fe406580ca01cc060802280e7036400c81c880cb06c45fe85b11556019403381b30fb501960d88aab160601cc7ac87db0e5a1d0403281b101d60184100807a81d7194401880eb004604b603387db0e821cb40d88aab00cb01945a540eb8046019c3ed81b1128e063202cc1b113b225e402c803d00ce1f6c3968161133d01664bc80eb00b2233472989c881d70164096837502de230405080eb12cd05be00a820100b204b44bc816f08fa264420089b882df005410089790cb21f6c3968761133d04b61af8015040225e401e80670fb61cb43b0816f131d029e427804080b3016405380670fb61cb4096817b154a2d1c0b0c1610ec105ee053812d003201641af886d065e026a096c12d12f2029c03387db0e5a1e248cf8de7132104b609688cd12f203fc4e4412d8362276409680a1014e019c3ee862f02f601044a689be82f7275443680a6808b01148e0412d918218bc05380670fba1abc2de8966814f25e400f820123d22622029c0a700a5040659587611519033e2e7821107b9024625b8040811b2f6c11589c881171944045802d006200a40078ea8811742141b3408190da026a005c6510392193c046886d03c2002c28885050062001400d8203019e144428280050406143c80685cf19ee0e7c0458c2a8017023424781cf03be07244368df7208202440058081019f1ff404d4081839202344368df7091e073c0ef90411cf6188c0f0808106060244005906b062a36b432784cb0b9e04040fb400b8b921dec1fe800a812302340f08090811b033c04640d98362038a067c1c90c9e122c6d68437034a41841038842811b06c4555808d0103074c04081d5210a06bc0d8933b170a06c419387550fba4cdc5e8894e81030754842812d036207545f981af210a074c0a680670fca1d643f187af0fb61e2427f817b07ca06c44508b85064e033c13f819f01b21e944cc84de80f706b45814057967235ac54b404b80ae35d4025836680af1a6c0ed84cd00d202840ee807b00ae020404381a1110e109c247902e83430bb40d042078cee130c10340ed81da2ca47a940ed84ce354437d907b01da0b0210dc00501a906de46681b708620e9402042138d1e09a2032c065233d051e3378146806700cc62a420b8066313a073c03301cd030e01980c2828700cc0a14173806605ca104c0330da5081e0198502840b00cc19b420380660f420fdc03317c107de019870a820f00cc08341f5806615ba0f9c033117107be019832883db00cc53641eb80660a220ecc03303b107a601991c483cf00cc80c41e38066476a0ebc0331839072e0198cc0838700cc7ea4175806646920a9c0330a1104c6019881e821b00cc8c941018066145206ac0330d2902ae019862c807f3d2404d403d820200f400f80d5007e072408690350156419c21d8153026205d20a9c5530005043608081c90986122c04c410183e2007a06ac1c906be421400f81c9010615542a9803d084604040e1815301aa11e424085011bbe4b6c0e5838d1bd600cc1f08dc30d8e033c13e81d7219e0ca409082c91b0604346d241d788b6) (ReplayFast.packedGroup 6 0xc5ff406f800601ba04fc0030ea5027600186d08137000c517408b80062da2044c0031731021600182de8103000c498405d8006017203ec003056501ee001900e80f3000c58c407380062a3a035c003176501a6001894a80cf000c46f40658006277a030c003147101660018a4080ab000c57f405380062f12028c00316a101360018bf8808b000c5ef404380062cba01fc003141900f60018abe8063000c486402d80062672011c00312b1008600189f0802f000c477401580062f02008c0031805002e0018a4c80132ac4001c0170022002400580a1002a0804001816d0fb61cb48428b56802f0044005800901420054100815b00b2005c03387db0e5a008c0a7847d00421d84598887900c100860048011002e019c3ed872d0016028400a82010046053c23e87e30f5e1f8435887890eea085c010815d04c201644308a911c0e0f0c98985d125ae0a0415484d50326222c1e280d7072a01043629073114e1baa011c01700ce1f6c0088009001602840118a910b762af2011c01700ce1f6c396800b002200240508015040200842ba826f099a0c042e486750ca21f1c0fd40178012004400b800b004215d419180031fc6028400a820102b6016432a8023049a01440168aa508fa06a4548402d802e000c7f180590caa00440058009014200541008023049a014401087db0e5a15d4191815b0ec22d1c23e81a91661008e0018fe300b219543ed872d0012004400b800b004215d419180a1002a08040ad8055004604042dd802d1666010c5a3402d80062ab2011c22b15821d8452d401780b20a9c00191b30ca20bcc0008059002e08ac566401d854e2b3200bc0090022000c00580a1002a19441798319160a154c7d4401183622d3c00580090042000c317816d0fb6004486c87b080231aac129826c8013002c0108675036219440088017169e00742de80310012171c01e81ed0195007600b81b1148d005e0058021002e000c00e816d0fb61e6c5af86290082134c35b839505fe008c6a1813f0089008e010800302da1f6c3968b5f002200f41008b56803b004401e800b0042005c2ba800300220164150851d0176286200bc6510022000c0b687db0e5a00845af820125b6016417980010542005c4f7822b13c100460d88011169e019c3ed862f0f6201fc0c3401180460d8c001802123822d7a005c00b007a00840aa80108017014c04180210022172400585350006013401691b30ca2164c00e90f5007e123c4458151038a0fec58340538106000c00e82150082040c029401d809a00b4100801d00060164029816d0fb61cb43b08b471ca611f4407890500c30a9c0d44053800601340168201003a05b408987db23ca2c92026c0030ca2164c0418021001614d4001880506be080435e816d00821f6c081872d16ad002e0d88079004200440aa800b0fce271a005c02100220554005801d03622fec00285c9091e04d438b8235003f1c5c051401d83622aac01080110006194400e80670fb6295455e85bb02fa2a4200ec003003a2964533867322962a4200ec1b1003a2aac0108011000614d4091401d807a0044001802100b2013496d801d023e2d7c10082a7027100765528003008200f45568a991ce610c46af40179cce1d844fa401180b2000c0b687db0e5a005c008802d01760804150811313e5005e02c800302da1f6c3968021002e2d7c10082a111c227cc6a68a3a802f06c4555852300fe0b02008c05903620d7c0308aab05622d2a001c0030362005c00180650012000c00e801f0042019415c82ad00ce1f6c3a0872d0fba01a4020806b01360b6415e82bf040203d4016801106024754128808705f620d409f818900a501ae31785291e25014e02985c90a7620bc48983aa80d3000c00e801f0042019415c82b7055a18ac03387db0e5a130402682bd040200b40b984e3026e0c0415e820102bd019600f82b90c56000c010806900ca04b42a540658106000c0338065029a01043ed87891bfd01a600181b10042007c15b801d00ca171c15680670fb61cb429d86750ca20a3401883a903da026c0428187057e1b5c07f80b080cb0074265801f05720adc243807c803b007c15680670fb61cb4001805900c2007400f8003003206c40718651056e008433a81e70d3a0d4c11086aa80c306c45238f691555007600f82b7000600741368060808711f40d4401f8042007c002853b0cea34bc0eb800302f1007e010853b0386000c0d881bd148d0076001808a8013194419a80308007008429d86750006002400a801d1a5e075c64c401d8012000c010801f0c9a14ec315801d106a0e04247928a803b0ab431580150402019c3ed872d004229542e2862f003a05740bb81eb008601942ba869b03f20af40cd4065802a080402c82bd05420a9c4f1404390da406a004c3630042000c00f80650012132c2e2867514aa010c034873d0a5e08140158255091e01ac14282091116200408a83c90262465c28f406b84aa132c2e286751002045423a81ab03de0c72034c55300cb2954034401f8042171433a800314aa14ec00f8805017a024c0328069819a2c52032c64d02d6072c16a80b28047019c3ed872d002a08040bb81911579007e00f85530029007e010800314aa007c01180a12646094c07940438ada08dc0824023800614bc0108003003e000c010853b0386)) (q (ReplayFast.packedGroup 6 0xc00a92b10d2e26b400780b108420f2435381e7006b0a8c4b34033919a00ac2df86b480630054064402b801e2722014c01516fe0a9c4ea4025802a016c5b740219106000a00ac873000500464e080428017041c0fa929680132a944618c431289000e007800900160054001400b80a201940058081009618d4008872f022a0284022804d0042014a001c0110bb2000a005c00b00ca0524028402381c2029c53780b88023009400884ef1fcd00462dd8053025a16e405185b1002214d433a85af06c6094c01181d101c2222c014835b0056032c07780910156101c06e402380a201142dc80a3025a00240508431004602bc0c24025804a04b42dc80a30b76028402940258b6200442dc80a30b7a00c404d80610012019c29a803f011e02f40124031801216c400885b9014600cc022803100d22d1c016c02d011e0742019c5bb00a500c602284cb004616e405185b100220144016c3632556023c39580e12292094c800813f0053033402080cb0055008633987eb2292035c07b8291180a3a0426a8395085e3624071401b8cca1c7431085890c8a1b9c082871b0f4e01b487691850b0d006664c92dd06cd005e1cb80f0802b048c022400f8916003c00a8437005206540078015005207c485a400f801e005c20582db005a005c04e8019002a00cc0514019805a005c00c80150816003c16d80210145003e0168015014608c4008867500620054016800f000a006c094402182020082019c0331539005e00b802d002a028c54e80310067094c0564031805a00540448032802f00c42118017005a005400790e501ea04c40514017805a002434d8df901a619c400a90e501ea005c01680a30c6236ea019c0a3010a00ca018c02d002a00c408a806480630054016813c80432a9402a8058802f0054016808a802b005400b848b03161a3c0108031002a122c8428017005a43941af809d0846006401e8261087a3bbc17992db1f3a00d42f78245026900d61918e5b009200d47ab404982d20cb46f78fd7018e32c201ec365238100c600a802d002e43941af809d08463a9a010c5370aad005e00a818b0aa6005c1af802d00a5005e01e8017006200b400a80c10ce243941af809d00422a9431a821300d50086016801501821344872835f013a108c1098671016601c4010403d805a134401140318d261344343835f00323cac69590a1067900860998c04802f0054245843d005a00641794015802a04241ae8711002a01248e0401586be024c016804f210a03d400a848700360d7403b9201013600c41ef890707f20fec65e80d305a21ce44458011007a01cc010805d002d00c6016804f002a421407a806f023e00b400d809b090e00f428f81af006100f60168019007901be0168015009e121c03b843706ba4a5c842801b0136480429b80b3001201ec03785c5017611d403c80d30e720f1a03dc02d090e03d400c81210a3e00f6069867100790056016804f00324214245845b06ba03d434e807d002a01ec01e800880fb10dc03b92970c32171418180d480ef006421b8d4b022e2cfa027c02d086e01dc0928093012a108c04e871b012e260c2c9807d009d0256016848b012601dc092812108b6421421b869b161606ec5e6890714f2019404b81d90b261c9a03bc07701270424088835d03fa00aa03bc45b00ed01e6016840701b20ffc338888b0fe200443bc813680ef122c0168077013a108c01684371a02025c4c1806e80ef078458581bb05a204ea037c07d1ee101761cb80771cb2355c0818e4e8067027c828402d805a0394019858f086e12246a5802d09124a4401992e118e203948578681086e006415d81f480870694079402d886e12240168d4b086e191c2448c49005a0e0485a838300320c64932810c8067191c244802d017e1624342867d024e0392016c6470912466a00cc02d06ca00cc08480188067122c016853703820b9200cc02d1d7636b42018019210a0d7c04a8a79012600b607386871062039c00c86810c9e10dc01980e7005a13442568dac805b039c267801909a2480407384cf0032017426880a3005a005c0218066805b006404f802c8087083c09c80c0805b039c267801900ba134405180c10ce200b43048020805b01bc0218e3305da00b414f807880df01740a28e190e5e01ba073c11301ce170209ec5951ef1044e0c581091d760d1c08888e9002208c4051406b822601aa09cc6710c1103763258c8c819b033406e804081af03dc75140b981ae036405c40f199761e7c078411982323eca09bc0f100a504ce1cb8010826300246f2800a825b16f40054043825a00fa018ceed1ad600fc0218e9b006100f601e8f96825b01dc0214123801203fc011411f837e01ca08ece4304c63daa08ccfbd093e3c2a08bc6751bbe1a9a08ac0a3041a0022089d20900b1009607081d1051a0104048802525c5042e05e809081070e440414105870e020a081c38b0105040620b808281f70e3404140f788f6020a079c49b09d903ae24d8158808312f402040e3897e0102070c3a9008103761d7804081b313a402040d789d60102069c4e10081033622280408197111c02040c3898e0102060c4c3008102f621f80408177034c56e40b38c6a01bc62f40b1939226240db897880ab04f402a40ad8462004201ec2b1055e00f202bc4110105000e00180568147) (q (ReplayFast.packedGroup 6 0x40744009801e00140038031002a0284004805500a616ec26680c301ae00fa004c00b001e000c00480a10b9a0c040298559058608ac96d803b00fa29c400b842301863e6c07b80510aa615345ac859d1b7e01240818ba71f210056007801b000a00c400a822b0c86001c029801100ae021495b83b90e621ccc01a87770f7a1e3c00c80590ba200b4445805b072a16ec0df83c08037001c009803c8033113c2b1400b8016000a009c011006e0012001c00300230014153804a8007000c003c2a70009000e001867300b1000e0028c43000a000c153803c8007004c018927d001a000c11f8015006600440cc806100620054019800324fa003411f8011014214dc0034011801e00a400e84231fea3e7407b808c800f003c0188f070b9a00cc035868724fa0034001823f000a043c00f8019003601fc0088006803f3c1c00681e90e21006e09a8019801e41bc013871722324c0c37040038b9a0054019800d00ba000c2998095012201ec33e820106e60d1c38881751cce1cc43b48029026a017c04180f7003100560068015000900660078024802f04040df8050800301bc000400b80d20002004c0450001000e00780090006011c1b340098002000c0958047001e00243118625002e050c01782408013007c00484cb0062173c04480728013000400f800f0036000c09581af00fe01b403c8031004a0004023804500ba002407b931704760062004caa5168e19cc00483db03a2002c070931704bd007e000800300d2079c018401b8002036c001806900360fdc121803103fe01b40278e3f0435006e00080030e9a011423a401780360002001c001025e000a008c1a30099000e02e806b00ce005c03f8081001a00c400185eb0022325c010401180ba007a001c00d00ba01ac033801700621a14343867d0a76008403d927d00ea086410580990a7601fc04080031ac6008c0f9801106290086006805d00d600c4344867d25b6161410581790002048402e816500d5007e93e85332621005e00692db00020484018805d00d61a2400f8171010e071c3438faf002e01742048582803f00040e3805d00d61a1c09086891f5e003496d80170b0614cc02e806b0d1200c43428279023609b200bc05d0a761152006c06d000300cc000400b83d2033a000c00500020174045804100ce00a400782a70202014c00580f72132025a000c00500020a9c0154001811e46cc00080b701520014006809300ee002c038842a800346cc00280010456005c02180650029005e00b800d8b1e1c5c00f800d0061007e3a5800b0042007200bc00524c600e41fd8017003e002a01cc0050002018c01c85f3204a002a01cc001049200e204bd26301fa1ba2049d2632232232a03bc0fb020a408c6e3407180ce01c200fc0fb020a371a003cf8f000e024c07b8076803b040401440198202007a00ac0150039004600a801080070064001401b802a006c0014095817e000a049c0c5000502460a58002811f1fb4001408b8e42000a044c0150605021600a81cc810300544e0407f802a240a03ec69f000501ee462800280f3005418b4077802a4c6a03ad2dd000501ce6bd800280e3471c001406fa2e2000a036c2ef000501ae333800280d3198c00140678d2e000a032c64900050186323800280bb1914001405b802a2d9202cc0151635015e00a892080ab00545624053802a2dba028c01516c1013e00a8318809b005418f404b802a29ea024c01516f5011e2c48002808b199400140438cd6000a020c669000500fe00a8ac8807b00545c24035802a2e2a015c0151711007e7e98f9b1bda3bac3c6822680274ab4001400b80061244001800b0c8a1c8433486850d12004c38b801f04f2000c00587210026191433486850d12007c7b5871709323eec0b3811d01ee003c07c401f803e0872009c00f0006002c3ae8fbb1b96040c7d5857100020a147e087210ab205046158f6b0302011c9208e4321c61ae45fb400b8006340400991051f7e408c05a84030c8e1fec343810b023203ac22180ef0015005e20285ec80273eec7d581031b961c5c7dd81031b96390c6738fbf19f633fc4cd858f1f82034400991b3000100160158979000a005c4ec85b90d69005e00a803112f2001407f801713aa26b407b803f028e26fc4ee802d133d001600a89ad007a001401a403d800600544d6801713aa00f446688c112f218d402089dd0b6219ec3a380f70202051c28b80f5035e060c0ab813f13121eb44cf4041919a230400b89d512f2010402180a102c626fa021c97913b216e402182010c11010e01e8203002e275435589bf082a08b403a815e8083259c00a88a8807b010401e88cc808300544bc80ff0d261a3c00b89d5135a03dc01f89bf03a219c473280ed0f22259c39a80de807f03dc02b8d9b2116181a01ec01713aa134c06189bf0b76035a019c4910005005e4608003002e00f44df803f13b216fc34b8979006613340b9807f0c11005e01f89d9007a26fc4bc8033002e42144e44017800600fc4ec803d137e25e401989dd084222b420584d5002e034a01fc02b00061a5c01f80bf13b600f44df85bb0082010c5309108808700f44df8633007e06fc2dd8043072a0f043bc88c10fe1010e00185350b8a1a5c05f888b078e1e2a020c1bf0b761ddc35883c1014a17dc1ca8b7113b900fe2468002807b) (ReplayFast.packedGroup 1 0x1400180470002001c0154005800a0a9c01e80111fda0012000c007002600f4006800b00620054050800914e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34751 : (runProg 6 (evenMask 217) (s34751,get4 s34751 0) p34751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h46 h52 h56 h63 h64 h75 h76 h84 h85 h90 h93 h98 h100 h107 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u88 := (R u24 Z1182 24)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s34751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3931,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5221 u63 63) u127 127),Z864,Z864⟩,⟨(R u71 Z2019 71),(R (R Z5868 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2942 57),(R Z6891 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z287,Z4430,Z287,Z287⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R Z5356 u90 90) u100 100),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2259,(R Z6200 u75 75),Z2259,Z2259⟩,⟨(R u126 Z3198 126),Z7088,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z460,(R Z4966 u93 93),Z460,Z460⟩,⟨(R u126 Z1546 126),(R (R Z5493 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2481,(R Z6552 u28 28),Z2481,Z2481⟩,⟨Z3469,(R Z7322 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z695,(R Z5092 u84 84),Z695,Z695⟩,⟨(R u107 Z1805 107),Z5639,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2660,(R Z6760 u75 75),Z2660,Z2660⟩,⟨Z3691,(R Z7591 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4123 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5250 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2071,Z5974,Z2071,Z2071⟩,⟨(R u121 Z2958 121),Z6926,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4689 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 (R u24 Z1195 24) 56),(R Z5398 u90 90),(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨Z2313,Z6280,Z2313,Z2313⟩,⟨Z3318,(R Z7156 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4990 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5526 u93 93) u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2503,Z6634,Z2503,Z2503⟩,⟨Z3534,Z7384,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z733 71),(R Z5117 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1899,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1899,Z1899⟩,⟨(R Z2743 u21 21),Z6789,(R Z2743 u21 21),(R Z2743 u21 21)⟩,⟨Z3739,(R Z7628 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4182 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z968 u84 84),Z5296,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6022 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3022 57),(R Z6992 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4913 u84 84),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),Z6352,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,(R Z7198 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z603,Z5034,Z603,Z603⟩,⟨(R Z1658 u88 88),(R (R (R Z5565 u63 63) u93 93) u127 127),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u121 Z2550 121),Z6686,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,(R Z7448 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z782,(R Z5149 u84 84),Z782,Z782⟩,⟨(R (R Z1945 u34 34) u46 46),Z5748,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u62 Z2790 62),Z6814,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3789,(R Z7762 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4309 u63 63) u90 90) u127 127),Z160,Z160⟩,⟨Z1076,(R (R Z5330 u90 90) u93 93),Z1076,Z1076⟩,⟨(R u107 Z2217 107),Z6082,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3114,Z7033,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4936 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u75 75),Z5460,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2428 107),(R Z6412 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3418,(R Z7273 u75 75),Z3418,Z3418⟩⟩,⟨⟨Z657,(R Z5065 u84 84),Z657,Z657⟩,⟨(R u98 Z1756 98),Z5601,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2632,Z6733,Z2632,Z2632⟩,⟨Z3645,Z7496,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z803 76),(R Z5193 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1981 7),Z5818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2863,Z6865,Z2863,Z2863⟩,⟨Z3862,(R Z7796 u52 52),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4050 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z875,(R Z5229 u93 93),Z875,Z875⟩,⟨Z2024,Z5902,Z2024,Z2024⟩,⟨(R u57 Z2946 57),Z6896,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z291,(R (R (R Z4511 u63 63) u100 100) u127 127),Z291,Z291⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5366 u90 90),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u107 Z2271 107),(R Z6220 u75 75),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3203 126),Z7102,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4971 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1555,(R (R Z5508 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2486,(R Z6568 u28 28),Z2486,Z2486⟩,⟨Z3475,(R Z7353 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z704,(R (R (R Z5101 u63 63) u84 84) u127 127),Z704,Z704⟩,⟨Z1825,(R (R Z5646 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2694,Z6766,Z2694,Z2694⟩,⟨Z3708,(R (R Z7595 u28 28) u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4129 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,Z5261,Z922,Z922⟩,⟨(R Z2080 u120 120),(R Z5990 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2962 121),Z6937,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4718 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 (R u24 Z1201 24) 56),(R Z5406 u90 90),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R Z2320 u46 46),Z6296,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3323,Z7167,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z588 76),(R Z4997 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1633,(R Z5536 u93 93),Z1633,Z1633⟩,⟨Z2507,Z6650,Z2507,Z2507⟩,⟨Z3550,Z7394,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),(R Z5123 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1905,Z5713,Z1905,Z1905⟩,⟨(R u85 Z2761 85),Z6793,(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3757,(R (R Z7739 u28 28) u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4199 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z976 24),(R (R Z5306 u63 63) u127 127),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2136,Z6029,Z2136,Z2136⟩,⟨(R u121 Z3048 121),(R (R Z6999 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4917 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5436,Z1358,Z1358⟩,⟨(R u126 Z2386 126),Z6376,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,(R (R Z7217 u28 28) u75 75),Z3375,Z3375⟩⟩,⟨⟨Z620,Z5038,Z620,Z620⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5575 u93 93),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2582 u52 52),(R Z6710 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3609,Z7454,Z3609,Z3609⟩⟩,⟨⟨Z787,(R (R (R Z5156 u63 63) u84 84) u127 127),Z787,Z787⟩,⟨(R u98 Z1951 98),Z5763,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u126 Z2807 126),(R Z6842 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3806,(R (R Z7768 u28 28) u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4327,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1095,(R (R Z5340 u90 90) u100 100),Z1095,Z1095⟩,⟨(R u107 Z2226 107),(R Z6104 u75 75),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3120,(R Z7048 u75 75),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z418 65),(R Z4945 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1392 u75 75),Z5467,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 Z2438 107),Z6432,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3427,(R Z7279 u75 75),Z3427,Z3427⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5073 u84 84) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u98 Z1760 98) u100 100),Z5611,(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨Z2644,Z6741,Z2644,Z2644⟩,⟨Z3656,(R Z7524 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z819 1),(R Z5200 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1990 7),(R (R Z5827 u63 63) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2874 u120 120),Z6870,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z3868,(R Z7825 u52 52),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4067 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,(R Z5235 u100 100),Z884,Z884⟩,⟨Z2041,Z5956,Z2041,Z2041⟩,⟨(R u121 Z2950 121),Z6900,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4562,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1174 71),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6236,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u126 Z3208 126),(R Z7133 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4979 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1578 u63 63),(R Z5514 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2490,Z6581,Z2490,Z2490⟩,⟨Z3495,(R (R Z7360 u28 28) u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5105 u84 84) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1842 u34 34) u52 52),(R (R (R Z5662 u63 63) u100 100) u127 127),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6775,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3715,Z7613,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4138 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R (R Z5267 u63 63) u127 127),Z940,Z940⟩,⟨(R u57 Z2089 57),Z6004,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6942,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4904 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,Z6321,Z2332,Z2332⟩,⟨Z3335,(R (R Z7178 u28 28) u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z592 76),Z5006,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1642,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1642,Z1642⟩,⟨(R u57 Z2518 57),Z6660,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R Z7413 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z762,(R (R Z5128 u84 84) u100 100),Z762,Z762⟩,⟨(R Z1919 u69 69),(R (R Z5731 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6801,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3763,(R (R Z7752 u28 28) u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1053 85),(R (R Z5315 u90 90) u100 100),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6036 u75 75),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3071,Z7017,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),Z4922,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R Z5444 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),Z6384,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,(R (R Z7250 u28 28) u75 75),Z3384,Z3384⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z5046 u63 63) u127 127),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u65 Z1700 65),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u98 Z2598 98),Z6718,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3614,(R Z7472 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u98 Z1961 98),Z5770,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2825,(R (R Z6846 u28 28) u52 52),Z2825,Z2825⟩,⟨Z3830,Z7783,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4379 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 Z1109 85),(R Z5345 u90 90),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z6136,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7061,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1439 76),(R (R Z5472 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2459,Z6448,Z2459,Z2459⟩,⟨Z3443,(R Z7287 u75 75),Z3443,Z3443⟩⟩,⟨⟨Z680,(R (R Z5077 u84 84) u90 90),Z680,Z680⟩,⟨(R (R u98 Z1764 98) u100 100),Z5625,(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2649,Z6745,Z2649,Z2649⟩,⟨Z3670,Z7532,Z3670,Z3670⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5206 u90 90),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u7 Z1996 7),Z5839,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 (R u24 Z2882 24) 56),Z6877,(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩,⟨Z3876,(R Z7835 u52 52),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5245,Z909,Z909⟩,⟨Z2048,(R Z5964 u75 75),Z2048,Z2048⟩,⟨(R u121 Z2954 121),Z6918,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4647 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u24 Z1187 24),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u76 Z2287 76),Z6260,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3303 126),Z7152,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4984,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5519 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2498,Z6592,Z2498,Z2498⟩,⟨Z3503,(R Z7368 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5110 u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,(R Z5689 u100 100),Z1885,Z1885⟩,⟨Z2722,(R Z6783 u28 28),Z2722,Z2722⟩,⟨Z3733,Z7619,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4162 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,Z5275,Z961,Z961⟩,⟨(R u121 Z2115 121),Z6012,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6964,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4908 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1277 121),(R Z5424 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2344,Z6332,Z2344,Z2344⟩,⟨Z3351,(R Z7185 u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R Z5020 u63 63) u127 127),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R Z1654 u88 88),(R Z5549 u93 93),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2542 121),Z6674,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R Z7421 u52 52),Z3574,Z3574⟩⟩,⟨⟨Z774,(R Z5138 u84 84),Z774,Z774⟩,⟨(R Z1923 u69 69),Z5741,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6809,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3780,(R (R Z7757 u28 28) u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5322 u90 90),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u98 Z2177 98),Z6068,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7023,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4929,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1374,(R (R (R Z5453 u63 63) u100 100) u127 127),Z1374,Z1374⟩,⟨(R Z2423 u43 43),Z6400,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3390,(R (R (R Z7255 u28 28) u52 52) u75 75),Z3390,Z3390⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z5056 u63 63) u127 127),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R u98 Z1743 98),(R Z5592 u100 100),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2613,Z6726,Z2613,Z2613⟩,⟨Z3619,Z7483,Z3619,Z3619⟩⟩,⟨⟨Z799,(R (R (R Z5182 u63 63) u84 84) u127 127),Z799,Z799⟩,⟨(R u98 Z1968 98),(R (R Z5778 u63 63) u127 127),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 Z2831 56),(R Z6854 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3858,Z7790,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z268,(R (R (R Z4417 u63 63) u93 93) u127 127),Z268,Z268⟩,⟨(R Z1128 u88 88),(R Z5350 u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2242,(R Z6176 u75 75),Z2242,Z2242⟩,⟨(R u62 Z3181 62),Z7073,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z450,Z4958,Z450,Z450⟩,⟨(R Z1470 u30 30),Z5488,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6548 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3452,Z7300,Z3452,Z3452⟩⟩,⟨⟨Z687,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z687,Z687⟩,⟨(R Z1787 u43 43),Z5632,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2656,(R Z6750 u75 75),Z2656,Z2656⟩,⟨Z3677,(R Z7559 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),Z5211,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2012 71),(R (R Z5852 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2938 57),Z6885,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3881,(R Z7848 u52 52),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3947,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z866,(R Z5224 u93 93),Z866,Z866⟩,⟨(R u71 Z2021 71),(R (R Z5871 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2943 57),Z6892,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z288,Z4442,Z288,Z288⟩,⟨(R u7 Z1146 7),(R (R Z5361 u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6208 u75 75),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3199 126),Z7090,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4967 u93 93) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5498 u63 63) u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2482,(R Z6555 u28 28),Z2482,Z2482⟩,⟨Z3470,Z7325,Z3470,Z3470⟩⟩,⟨⟨Z701,(R Z5094 u84 84),Z701,Z701⟩,⟨(R u107 Z1808 107),Z5641,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2661,(R (R Z6762 u52 52) u75 75),Z2661,Z2661⟩,⟨Z3692,(R Z7592 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4125 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R Z5251 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5976,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z2959 121),Z6927,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4691 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z5401 u90 90),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R Z2316 u46 46),Z6284,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3319,Z7158,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z585 76),(R Z4991 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1606,(R (R (R (R Z5531 u63 63) u93 93) u100 100) u127 127),Z1606,Z1606⟩,⟨Z2504,Z6636,Z2504,Z2504⟩,⟨Z3545,(R Z7390 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z739 71),(R Z5119 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1900,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1900,Z1900⟩,⟨(R Z2744 u21 21),Z6790,(R Z2744 u21 21),(R Z2744 u21 21)⟩,⟨Z3741,(R Z7734 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R (R Z5297 u63 63) u127 127),Z969,Z969⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6024 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3033 57),(R Z6996 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4914 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z5431 u100 100),Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R Z6364 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3359,(R Z7208 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z606,(R (R Z5035 u63 63) u127 127),Z606,Z606⟩,⟨Z1659,(R Z5566 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6688,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,(R Z7449 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z783 u12 12),(R Z5150 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1948 u46 46),(R (R Z5749 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2792 62),(R Z6816 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3801,(R Z7763 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1088 24),(R (R Z5332 u90 90) u93 93),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u107 Z2220 107),Z6092,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3115,(R Z7037 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z392 1),(R Z4937 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R (R Z5463 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2431,Z6416,Z2431,Z2431⟩,⟨Z3422,(R Z7274 u75 75),Z3422,Z3422⟩⟩,⟨⟨Z663,(R Z5067 u84 84),Z663,Z663⟩,⟨(R u98 Z1757 98),Z5606,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2635 u52 52),Z6735,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3647,Z7497,Z3647,Z3647⟩⟩,⟨⟨Z808,(R Z5195 u90 90),Z808,Z808⟩,⟨(R u7 Z1984 7),Z5821,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2864,Z6866,Z2864,Z2864⟩,⟨Z3863,(R Z7821 u52 52),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4051 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,(R Z5231 u93 93),Z877,Z877⟩,⟨Z2030,Z5926,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6897,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z292,Z4539,Z292,Z292⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5367 u90 90),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6224 u75 75),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u126 Z3204 126),(R Z7105 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z473,(R Z4975 u93 93),Z473,Z473⟩,⟨Z1556,(R (R Z5509 u93 93) u100 100),Z1556,Z1556⟩,⟨Z2487,Z6573,Z2487,Z2487⟩,⟨Z3488,(R Z7357 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z705,(R (R Z5102 u84 84) u93 93),Z705,Z705⟩,⟨Z1827,(R (R Z5649 u63 63) u127 127),Z1827,Z1827⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6769 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3710,(R Z7596 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4130 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,Z5262,Z926,Z926⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5992 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2963 121),Z6939,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4719 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u24 Z1203 24),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2323,Z6300,Z2323,Z2323⟩,⟨Z3324,(R Z7168 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z589 76),(R Z5000 u100 100),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1635,(R Z5537 u93 93),Z1635,Z1635⟩,⟨(R u57 Z2509 57),Z6652,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z7398,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z751 71),(R Z5125 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1909,Z5715,Z1909,Z1909⟩,⟨(R u85 Z2764 85),(R Z6796 u28 28),(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3759,(R Z7749 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4211,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 Z982 24),(R (R Z5309 u63 63) u127 127),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z2157 u34 34) u46 46),Z6030,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7003,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4919 u84 84),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1359,Z5438,Z1359,Z1359⟩,⟨(R u126 Z2388 126),Z6380,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,(R Z7220 u75 75),Z3376,Z3376⟩⟩,⟨⟨Z621,Z5040,Z621,Z621⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R Z2586 u34 34) u52 52),Z6713,(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,⟨Z3610,Z7456,Z3610,Z3610⟩⟩,⟨⟨Z788,(R Z5165 u84 84),Z788,Z788⟩,⟨Z1954,(R (R Z5767 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u126 Z2815 126),(R Z6843 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3823,Z7777,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4369 u93 93),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z5341 u90 90),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u107 Z2232 107),Z6108,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3121,(R Z7049 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z421 65),(R Z4946 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1393 u75 75),Z5468,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 Z2440 107),Z6436,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3428,(R Z7283 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u98 Z1761 98) u100 100),Z5613,(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨Z2645,Z6742,Z2645,Z2645⟩,⟨Z3661,(R Z7526 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z825 1),(R Z5201 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1992 7),Z5830,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6872 u52 52),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z3873,Z7827,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4069,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,Z5237,Z885,Z885⟩,⟨(R u56 Z2042 56),Z5960,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2951 121),(R Z6910 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4582,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1175 71),(R Z5375 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2280,Z6240,Z2280,Z2280⟩,⟨(R u126 Z3209 126),(R (R Z7135 u28 28) u52 52),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4980,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1579 u63 63),(R Z5515 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2491,Z6584,Z2491,Z2491⟩,⟨Z3498,Z7363,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5107 u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z5668 u100 100),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6777 u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3725,Z7614,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4139 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,Z5270,Z942,Z942⟩,⟨(R u57 Z2091 57),Z6008,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4905 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),(R Z5418 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2336,Z6323,Z2336,Z2336⟩,⟨Z3337,(R Z7179 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z5008,(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1644,(R Z5543 u93 93),Z1644,Z1644⟩,⟨(R u121 Z2535 121),Z6664,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,Z7416,Z3569,Z3569⟩⟩,⟨⟨Z768,(R (R Z5131 u84 84) u100 100),Z768,Z768⟩,⟨(R Z1920 u69 69),Z5736,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u62 Z2777 62),Z6802,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3764,(R Z7754 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1056 85),(R Z5316 u90 90),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u98 Z2164 98),Z6040,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7018,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4925 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),(R Z5446 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2394 126),Z6392,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3385,(R (R Z7252 u28 28) u75 75),Z3385,Z3385⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5050 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1701 65),(R Z5587 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u98 Z2602 98),(R Z6721 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3615,Z7474,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z796 76),(R Z5174 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u98 Z1962 98),Z5772,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u56 Z2826 56),(R Z6847 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3833,Z7787,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4382 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 Z1110 85),(R Z5346 u90 90),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u107 (R Z2239 u75 75) 107),Z6142,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7063,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z436 u75 75),Z4953,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5481,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2461,(R Z6535 u28 28),Z2461,Z2461⟩,⟨Z3445,(R (R Z7288 u52 52) u75 75),Z3445,Z3445⟩⟩,⟨⟨Z681,(R (R Z5080 u84 84) u90 90),Z681,Z681⟩,⟨Z1765,Z5626,Z1765,Z1765⟩,⟨Z2651,(R Z6746 u52 52),Z2651,Z2651⟩,⟨Z3671,Z7547,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),(R (R Z5842 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6878,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,⟨Z3877,Z7843,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5246 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u56 Z2049 56),Z5967,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2955 121),(R Z6922 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4666,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 (R u24 Z1189 24) 56),(R Z5390 u90 90),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨Z2295,Z6268,Z2295,Z2295⟩,⟨(R u126 Z3306 126),Z7153,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4985,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2500,(R Z6594 u52 52),Z2500,Z2500⟩,⟨Z3505,Z7377,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5111 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1893,(R Z5691 u100 100),Z1893,Z1893⟩,⟨Z2731,Z6786,Z2731,Z2731⟩,⟨Z3735,Z7623,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4166 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R (R Z5276 u63 63) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2117 121),Z6014,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6965,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4909 u84 84) u100 100),Z334,Z334⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5425 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2345,Z6340,Z2345,Z2345⟩,⟨Z3352,(R (R Z7186 u52 52) u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z5029,(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1655,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1655,Z1655⟩,⟨(R u121 Z2544 121),Z6675,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,(R Z7444 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z778,(R Z5141 u84 84),Z778,Z778⟩,⟨Z1924,(R (R Z5742 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6811,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3783,(R Z7759 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4287 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u93 93),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R u85 (R Z1073 u69 69) 85) u93 93),(R (R u85 (R Z1073 u69 69) 85) u93 93)⟩,⟨(R u98 Z2180 98),Z6076,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3102,(R Z7029 u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z369 71),Z4931,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1376,Z5454,Z1376,Z1376⟩,⟨(R Z2425 u63 63),(R Z6409 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3412,(R Z7260 u75 75),Z3412,Z3412⟩⟩,⟨⟨Z652,(R (R Z5057 u84 84) u90 90),Z652,Z652⟩,⟨(R u98 Z1744 98),(R Z5596 u100 100),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2626,Z6727,Z2626,Z2626⟩,⟨Z3620,(R Z7484 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z800,(R (R (R Z5186 u63 63) u84 84) u127 127),Z800,Z800⟩,⟨(R u98 Z1969 98),(R (R Z5782 u63 63) u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u56 Z2832 56),Z6855,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3859,Z7791,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z269,(R (R (R Z4419 u63 63) u93 93) u127 127),Z269,Z269⟩,⟨Z1129,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1129,Z1129⟩,⟨Z2253,(R Z6180 u75 75),Z2253,Z2253⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7075,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z457,Z4959,Z457,Z457⟩,⟨(R (R Z1472 u21 21) u30 30),Z5489,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6549 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3454,Z7303,Z3454,Z3454⟩⟩,⟨⟨Z689,(R (R Z5088 u84 84) u93 93),Z689,Z689⟩,⟨Z1788,Z5634,Z1788,Z1788⟩,⟨Z2657,(R (R Z6754 u28 28) u75 75),Z2657,Z2657⟩,⟨Z3679,Z7561,Z3679,Z3679⟩⟩,⟨⟨(R u65 Z853 65),Z5212,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2013 71),Z5858,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z6886,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3903 u84 84),(R Z7849 u52 52),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3971 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z869,(R Z5225 u93 93),Z869,Z869⟩,⟨(R u71 Z2022 71),(R Z5886 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2944 57),Z6894,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z289,(R (R Z4467 u63 63) u127 127),Z289,Z289⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2265 u12 12) u43 43),(R Z6212 u75 75),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨(R u126 Z3201 126),(R Z7097 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4968 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1553,(R (R Z5502 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2484,(R Z6560 u28 28),Z2484,Z2484⟩,⟨Z3471,Z7328,Z3471,Z3471⟩⟩,⟨⟨Z702,(R Z5095 u84 84),Z702,Z702⟩,⟨(R Z1814 u100 100),(R (R Z5642 u63 63) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2663,Z6764,Z2663,Z2663⟩,⟨Z3696,(R Z7593 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4126 u84 84) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5257 u63 63) u100 100) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2078 u100 100),Z5978,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2960 121),Z6928,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4702,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u24 Z1199 24),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2318 u46 46),(R Z6288 u52 52),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3321,Z7163,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z586 76),(R Z4992 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u24 Z1614 24),(R Z5532 u93 93),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2505,Z6644,Z2505,Z2505⟩,⟨Z3547,Z7392,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z740 71),(R Z5120 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1902,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1902,Z1902⟩,⟨Z2757,(R Z6791 u52 52),Z2757,Z2757⟩,⟨Z3754,(R Z7736 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z971 24),Z5301,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u121 Z2126 121),Z6026,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),(R Z6997 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4915 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,Z5432,Z1352,Z1352⟩,⟨(R u126 Z2382 126),Z6368,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,(R Z7210 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z609,Z5036,Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5570 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6700,Z2560,Z2560⟩,⟨Z3595,(R Z7450 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z784 u12 12),(R Z5151 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1949 u34 34) u46 46),(R (R Z5752 u63 63) u127 127),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u126 Z2803 126),(R Z6839 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3803,(R (R Z7764 u28 28) u52 52),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4319,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1089 24),(R (R Z5338 u90 90) u93 93),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u107 Z2221 107),(R Z6094 u52 52),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3117,(R Z7038 u75 75),Z3117,Z3117⟩⟩,⟨⟨(R u1 Z395 1),(R Z4939 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1390 u75 75),Z5465,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2432 107),Z6424,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3424,(R (R Z7276 u52 52) u75 75),Z3424,Z3424⟩⟩,⟨⟨(R Z673 u30 30),(R Z5071 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u98 Z1758 98),(R (R Z5607 u63 63) u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2640,(R Z6738 u28 28),Z2640,Z2640⟩,⟨Z3649,(R Z7499 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z811,(R (R Z5196 u90 90) u100 100),Z811,Z811⟩,⟨(R u7 Z1986 7),(R (R Z5822 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6867 u52 52),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z3864,Z7823,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4059 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R Z5233 u93 93),Z879,Z879⟩,⟨Z2035,Z5930,Z2035,Z2035⟩,⟨(R u57 Z2948 57),Z6898,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z293,(R (R Z4551 u63 63) u127 127),Z293,Z293⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5368 u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u107 Z2274 107),(R (R Z6226 u52 52) u75 75),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3206 126),(R Z7130 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4977 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1558,(R Z5511 u93 93),Z1558,Z1558⟩,⟨Z2488,Z6576,Z2488,Z2488⟩,⟨Z3489,(R Z7358 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,(R (R Z5652 u63 63) u127 127),Z1836,Z1836⟩,⟨(R (R Z2714 u84 84) u120 120),Z6770,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3712,Z7601,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,(R Z4131 u84 84),Z35,Z35⟩,⟨Z935,Z5264,Z935,Z935⟩,⟨(R (R Z2082 u100 100) u120 120),Z5996,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z2964 121),Z6940,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4730 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1235,Z1235⟩,⟨Z2325,Z6315,Z2325,Z2325⟩,⟨Z3326,Z7169,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1638,(R Z5538 u93 93),Z1638,Z1638⟩,⟨(R u57 Z2512 57),Z6654,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z7404,Z3564,Z3564⟩⟩,⟨⟨(R Z754 u75 75),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1911,(R (R Z5716 u63 63) u127 127),Z1911,Z1911⟩,⟨Z2766,Z6797,Z2766,Z2766⟩,⟨Z3760,(R Z7750 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4214,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5312 u63 63) u127 127),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2159 u46 46),Z6031,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3059 121),Z7004,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1360,(R (R Z5442 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u126 Z2390 126),Z6382,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3380,(R Z7222 u75 75),Z3380,Z3380⟩⟩,⟨⟨Z629,(R (R Z5041 u63 63) u127 127),Z629,Z629⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u98 Z2589 98),Z6716,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3611,Z7457,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z790 76),(R Z5166 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u98 Z1955 98),Z5768,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u126 Z2816 126),(R Z6844 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3827,Z7778,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4370 u93 93),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u85 Z1107 85),(R Z5342 u90 90),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u107 Z2236 107),Z6112,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3124,(R Z7058 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z422 65),(R Z4948 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1426 76),Z5469,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2451 u127 127),Z6440,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3430,(R Z7284 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5075 u84 84) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u98 Z1762 98) u100 100),Z5615,(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2646,Z6743,Z2646,Z2646⟩,⟨Z3663,(R Z7527 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z827 1),(R Z5202 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1993 7),(R (R Z5834 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6874,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3874,(R Z7828 u52 52),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4074 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,Z5241,Z887,Z887⟩,⟨(R u56 Z2044 56),(R Z5961 u75 75),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2952 121),(R Z6912 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4586 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u24 Z1183 24),(R Z5376 u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u76 Z2281 76),Z6244,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3210 126),Z7140,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4981,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1585,(R Z5516 u93 93),Z1585,Z1585⟩,⟨Z2495,Z6585,Z2495,Z2495⟩,⟨Z3500,Z7366,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5108 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1871,Z1871⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6779,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3727,Z7615,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4142 u84 84) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,Z5271,Z943,Z943⟩,⟨(R u57 Z2093 57),Z6010,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6955,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4906 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5420 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2339,Z6324,Z2339,Z2339⟩,⟨Z3339,(R Z7181 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z5010,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨Z1651,(R Z5544 u93 93),Z1651,Z1651⟩,⟨(R u121 Z2538 121),(R Z6666 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3570,Z7418,Z3570,Z3570⟩⟩,⟨⟨Z772,(R (R Z5136 u84 84) u100 100),Z772,Z772⟩,⟨(R Z1921 u69 69),(R (R Z5737 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u62 Z2780 62),(R Z6804 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3776,(R Z7755 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4271 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1062 85),(R Z5319 u90 90),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u98 Z2171 98),Z6044,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7019,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4926,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R Z5447 u100 100),Z1369,Z1369⟩,⟨Z2401,(R Z6394 u52 52),Z2401,Z2401⟩,⟨Z3386,(R (R Z7253 u28 28) u75 75),Z3386,Z3386⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5052,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u65 Z1703 65),(R Z5588 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u98 Z2605 98),Z6724,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3616,Z7479,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u98 Z1963 98),(R (R Z5773 u63 63) u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u56 Z2828 56),Z6849,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3835,Z7788,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z247,(R Z4383 u93 93),Z247,Z247⟩,⟨(R u85 Z1112 85),(R Z5347 u90 90),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u107 (R Z2240 u75 75) 107),Z6148,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7064,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z440,(R Z4954 u100 100),Z440,Z440⟩,⟨Z1459,Z5486,Z1459,Z1459⟩,⟨Z2463,(R Z6536 u28 28),Z2463,Z2463⟩,⟨Z3446,(R Z7297 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z683,(R (R Z5081 u84 84) u90 90),Z683,Z683⟩,⟨Z1768,Z5630,Z1768,Z1768⟩,⟨Z2652,(R Z6748 u75 75),Z2652,Z2652⟩,⟨Z3672,Z7548,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z847 65),(R Z5208 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2007 71),(R (R Z5846 u63 63) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 (R u24 Z2894 24) 56),(R Z6879 u52 52),(R u56 (R u24 Z2894 24) 56),(R u56 (R u24 Z2894 24) 56)⟩,⟨Z3878,(R Z7844 u52 52),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4119 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5247 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2052,Z5968,Z2052,Z2052⟩,⟨(R u121 Z2956 121),Z6923,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4670 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R Z5391 u90 90),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2308,Z6272,Z2308,Z2308⟩,⟨(R (R Z3315 u120 120) u127 127),Z7154,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z519 u43 43),Z4987,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5522 u93 93) u100 100),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2501,Z6600,Z2501,Z2501⟩,⟨Z3512,Z7378,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5113 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1894,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1894,Z1894⟩,⟨Z2740,Z6787,Z2740,Z2740⟩,⟨Z3737,(R Z7625 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4170 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),Z5285,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2119 121),Z6016,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z6967,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),(R Z4910 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5427 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2346,Z6348,Z2346,Z2346⟩,⟨Z3353,(R Z7195 u75 75),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z598 76),Z5031,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1656 u88 88),(R Z5559 u93 93),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u121 Z2547 121),Z6680,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z7446 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z779 u12 12),(R Z5144 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1928,Z5743,Z1928,Z1928⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6812,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3784,(R Z7760 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4291 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u93 93),(R (R Z5327 u90 90) u93 93),(R (R u85 (R Z1074 u69 69) 85) u93 93),(R (R u85 (R Z1074 u69 69) 85) u93 93)⟩,⟨Z2185,Z6080,Z2185,Z2185⟩,⟨Z3103,Z7031,Z3103,Z3103⟩⟩,⟨⟨(R Z386 u88 88),Z4933,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1378,Z5456,Z1378,Z1378⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6410 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3413,(R Z7261 u75 75),Z3413,Z3413⟩⟩,⟨⟨Z653,(R Z5058 u84 84),Z653,Z653⟩,⟨(R u98 Z1746 98),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2630,(R Z6729 u52 52),Z2630,Z2630⟩,⟨Z3642,(R Z7491 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1974,(R (R Z5785 u63 63) u127 127),Z1974,Z1974⟩,⟨Z2837,Z6863,Z2837,Z2837⟩,⟨Z3860,(R Z7792 u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z270,(R Z4421 u100 100),Z270,Z270⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R Z5352 u90 90) u100 100),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2254,(R Z6184 u75 75),Z2254,Z2254⟩,⟨(R u126 Z3195 126),Z7077,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z458,Z4962,Z458,Z458⟩,⟨(R u126 Z1541 126),Z5490,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6550 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3456,Z7313,Z3456,Z3456⟩⟩,⟨⟨Z692,(R (R Z5090 u84 84) u100 100),Z692,Z692⟩,⟨(R Z1790 u43 43),Z5636,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2658,(R Z6757 u75 75),Z2658,Z2658⟩,⟨Z3689,(R Z7588 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5215,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u71 Z2016 71),(R (R Z5859 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z6887,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4049 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R Z5227 u93 93),Z873,Z873⟩,⟨(R u71 Z2023 71),Z5890,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),Z6895,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z290,(R (R (R Z4510 u63 63) u100 100) u127 127),Z290,Z290⟩,⟨(R u7 Z1149 7),(R Z5363 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2269 107),(R Z6216 u75 75),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3202 126),Z7100,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4969 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1554,(R (R Z5505 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2485,(R (R Z6562 u28 28) u52 52),Z2485,Z2485⟩,⟨Z3472,(R Z7330 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z703,(R Z5098 u84 84),Z703,Z703⟩,⟨Z1823,Z5645,Z1823,Z1823⟩,⟨Z2665,Z6765,Z2665,Z2665⟩,⟨Z3707,(R Z7594 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4127 u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z5258,Z917,Z917⟩,⟨(R (R Z2079 u100 100) u120 120),Z5980,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2961 121),(R Z6936 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4707 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R Z5404 u90 90),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R Z2319 u46 46),Z6292,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3322,(R Z7165 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z587 76),(R Z4995 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5535 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2506,(R Z6646 u52 52),Z2506,Z2506⟩,⟨Z3548,(R Z7393 u52 52),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z745 71),(R Z5121 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1903,Z5711,Z1903,Z1903⟩,⟨(R u85 Z2758 85),Z6792,(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨Z3756,(R Z7737 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4191 u90 90),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z973,(R (R Z5302 u63 63) u127 127),Z973,Z973⟩,⟨(R u121 Z2128 121),Z6028,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6998 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4916 u84 84),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨Z1353,Z5433,Z1353,Z1353⟩,⟨(R u126 Z2384 126),Z6374,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,(R Z7211 u75 75),Z3373,Z3373⟩⟩,⟨⟨Z615,Z5037,Z615,Z615⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2581 u34 34) u52 52),Z6708,(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,⟨Z3596,(R (R Z7451 u28 28) u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z785 76),(R Z5153 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1950 u34 34) u46 46),Z5761,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u126 Z2806 126),(R Z6841 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3805,(R (R Z7766 u28 28) u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z164,Z4325,Z164,Z164⟩,⟨(R u24 Z1092 24),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u107 Z2223 107),Z6100,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3118,(R Z7046 u75 75),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4940 u90 90) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u75 75),Z5466,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 Z2434 107),Z6428,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3425,(R Z7278 u75 75),Z3425,Z3425⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u98 Z1759 98) u100 100),Z5610,(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨Z2642,Z6739,Z2642,Z2642⟩,⟨Z3651,(R Z7522 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R Z5197 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),Z5824,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6869,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z3866,Z7824,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4065 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R (R (R Z5234 u63 63) u93 93) u127 127),Z882,Z882⟩,⟨(R u56 Z2036 56),Z5942,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2949 121),(R Z6899 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4558,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1172 71),(R Z5371 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6232 u75 75),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u126 Z3207 126),(R Z7132 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1564,(R Z5513 u93 93),Z1564,Z1564⟩,⟨Z2489,Z6580,Z2489,Z2489⟩,⟨Z3491,(R Z7359 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5104 u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5661 u100 100),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6772,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3713,(R Z7603 u52 52),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4134 u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,Z5266,Z938,Z938⟩,⟨Z2083,Z6002,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6941,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4731 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2330,Z6316,Z2330,Z2330⟩,⟨Z3327,(R Z7170 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z591 76),Z5004,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1639,(R Z5540 u93 93),Z1639,Z1639⟩,⟨(R u57 Z2515 57),Z6656,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3566,Z7406,Z3566,Z3566⟩⟩,⟨⟨Z758,(R (R Z5127 u84 84) u100 100),Z758,Z758⟩,⟨Z1914,Z5728,Z1914,Z1914⟩,⟨Z2772,Z6799,Z2772,Z2772⟩,⟨Z3762,(R Z7751 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,Z4239,Z88,Z88⟩,⟨(R u85 Z1050 85),(R Z5314 u90 90),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R (R Z2161 u34 34) u46 46),Z6032,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7016,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z4921 u90 90),(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R Z1363 u28 28),(R Z5443 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2391 126),Z6383,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3382,(R Z7223 u75 75),Z3382,Z3382⟩⟩,⟨⟨Z632,Z5043,Z632,Z632⟩,⟨(R u65 Z1698 65),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u98 Z2596 98),Z6717,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3613,Z7458,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z791 76),(R Z5170 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u98 Z1957 98),Z5769,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u126 Z2818 126),(R Z6845 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3829,(R Z7780 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 Z1108 85),(R Z5344 u90 90),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u107 (R Z2237 u75 75) 107),Z6120,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7059,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4950 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1430 76),Z5471,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2454,(R Z6442 u52 52),Z2454,Z2454⟩,⟨Z3441,(R (R Z7285 u52 52) u75 75),Z3441,Z3441⟩⟩,⟨⟨Z679,(R (R (R Z5076 u84 84) u90 90) u100 100),Z679,Z679⟩,⟨(R u98 Z1763 98),(R (R Z5616 u63 63) u127 127),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2647,Z6744,Z2647,Z2647⟩,⟨Z3665,(R (R Z7529 u28 28) u52 52),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z840 65),(R Z5203 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1995 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2877 u127 127),(R Z6876 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3875,(R Z7830 u52 52),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z5243,Z897,Z897⟩,⟨(R u56 Z2047 56),(R Z5963 u75 75),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2953 121),(R Z6913 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4587 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u24 Z1184 24),(R Z5380 u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u76 Z2284 76),(R Z6256 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3302 126),Z7141,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4983,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1600 u93 93),(R Z5517 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2497,Z6588,Z2497,Z2497⟩,⟨Z3501,Z7367,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5109 u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1879,Z1879⟩,⟨Z2719,Z6780,Z2719,Z2719⟩,⟨Z3729,(R Z7616 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4147 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,Z5273,Z958,Z958⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6011,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4907 u84 84) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),(R Z5421 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2342,Z6328,Z2342,Z2342⟩,⟨Z3341,(R Z7184 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R (R Z5011 u63 63) u127 127),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R Z1653 u88 88),(R Z5547 u93 93),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u121 Z2541 121),Z6672,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z7419,Z3572,Z3572⟩⟩,⟨⟨Z773,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),Z773,Z773⟩,⟨(R Z1922 u69 69),Z5739,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u62 Z2781 62),(R Z6808 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3778,(R Z7756 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u85 (R Z1070 u69 69) 85) u93 93),(R Z5320 u90 90),(R (R u85 (R Z1070 u69 69) 85) u93 93),(R (R u85 (R Z1070 u69 69) 85) u93 93)⟩,⟨(R u98 Z2173 98),Z6052,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7020 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4927,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,(R Z5452 u100 100),Z1372,Z1372⟩,⟨Z2403,Z6398,Z2403,Z2403⟩,⟨Z3388,(R (R Z7254 u28 28) u75 75),Z3388,Z3388⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5053 u63 63) u127 127),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1704 65),(R Z5591 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2608,Z6725,Z2608,Z2608⟩,⟨Z3618,(R Z7481 u52 52),Z3618,Z3618⟩⟩,⟨⟨Z798,(R Z5181 u84 84),Z798,Z798⟩,⟨Z1966,Z5775,Z1966,Z1966⟩,⟨(R u56 Z2829 56),Z6852,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3854,(R Z7789 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z267,(R Z4399 u93 93),Z267,Z267⟩,⟨Z1121,(R Z5348 u90 90),Z1121,Z1121⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6172 u75 75),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z446,Z4955,Z446,Z446⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z5487 u63 63) u127 127),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2472,(R Z6544 u28 28),Z2472,Z2472⟩,⟨Z3451,Z7298,Z3451,Z3451⟩⟩,⟨⟨Z684,(R (R Z5086 u84 84) u90 90),Z684,Z684⟩,⟨Z1771,(R (R Z5631 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2655,(R Z6749 u75 75),Z2655,Z2655⟩,⟨Z3675,Z7557,Z3675,Z3675⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5210 u100 100),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u71 Z2010 71),(R (R Z5849 u63 63) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6884 u75 75),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨Z3879,Z7845,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4122 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z5248 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2058,Z5972,Z2058,Z2058⟩,⟨(R u121 Z2957 121),Z6925,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4671 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u24 Z1193 24),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2310,Z6276,Z2310,Z2310⟩,⟨Z3317,Z7155,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z583 76),Z4989,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1604 u127 127),(R (R Z5525 u93 93) u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2502,Z6632,Z2502,Z2502⟩,⟨Z3530,(R Z7381 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1898,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1898,Z1898⟩,⟨(R Z2741 u21 21),Z6788,(R Z2741 u21 21),(R Z2741 u21 21)⟩,⟨Z3738,Z7627,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4171 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R (R Z5291 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6020,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3020 57),(R Z6969 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4911 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5429 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2347,Z6350,Z2347,Z2347⟩,⟨Z3355,(R Z7197 u75 75),Z3355,Z3355⟩⟩,⟨⟨Z599,Z5032,Z599,Z599⟩,⟨(R Z1657 u88 88),(R Z5564 u93 93),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u121 Z2548 121),(R Z6682 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z7447 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1934,(R (R Z5746 u63 63) u127 127),Z1934,Z1934⟩,⟨(R u62 Z2789 62),Z6813,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3786,(R (R Z7761 u28 28) u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z141,(R Z4306 u90 90),Z141,Z141⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u93 93),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R u85 (R Z1075 u69 69) 85) u93 93),(R (R u85 (R Z1075 u69 69) 85) u93 93)⟩,⟨(R u107 Z2216 107),Z6081,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3104,(R Z7032 u52 52),Z3104,Z3104⟩⟩,⟨⟨Z387,Z4935,Z387,Z387⟩,⟨Z1385,Z5457,Z1385,Z1385⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6411 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3415,(R Z7262 u75 75),Z3415,Z3415⟩⟩,⟨⟨Z654,(R Z5063 u84 84),Z654,Z654⟩,⟨(R u98 Z1755 98),Z5598,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2631,(R Z6731 u75 75),Z2631,Z2631⟩,⟨Z3644,Z7494,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1977,(R (R Z5788 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2838,Z6864,Z2838,Z2838⟩,⟨Z3861,Z7793,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z272,Z4427,Z272,Z272⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z5353 u90 90) u100 100),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2256,(R (R Z6196 u28 28) u75 75),Z2256,Z2256⟩,⟨(R u126 Z3197 126),Z7078,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,(R (R Z4965 u63 63) u127 127),Z459,Z459⟩,⟨(R u126 Z1542 126),Z5492,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6551 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3458,Z7316,Z3458,Z3458⟩⟩,⟨⟨Z693,(R Z5091 u84 84),Z693,Z693⟩,⟨(R Z1791 u43 43),(R (R Z5637 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2659,(R Z6759 u75 75),Z2659,Z2659⟩,⟨Z3690,(R Z7590 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5218,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u71 Z2018 71),(R (R Z5862 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6888,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34751 ok34751)
