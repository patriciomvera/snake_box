import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s39232 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391835) (lf 855785093397463048) (lf 155653)) (node (lf 55528894275619) (lf 7084369465202851627036) (lf 8191246178216592326704) (lf 55528894275619)) (node (lf 48933166964745) (lf 954873077803057210) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930565173291) (lf 1130517865075179532) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1138699) (lf 864776894657298443) (lf 6272640659568023879692) (lf 1138699)) (node (lf 130304007577771) (lf 1035922479140732972) (lf 8781650087062056714310) (lf 130304007577771)) (node (lf 12396644407632502259728) (lf 1008911876090445888) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1728691) (lf 137999044902938) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 100064618856502) (lf 7305703369191469744150) (lf 5570256915)) (node (lf 34638307581975) (lf 100062672109620) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987481672) (lf 16643981402) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3187075) (lf 1130522265537675312) (lf 3187075) (lf 3187075))) (node (node (lf 1279072873654468620) (lf 1138794) (lf 101166076461092) (lf 1279072873654468620)) (node (lf 106115691421873) (lf 1035927976698921014) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 136347898544234) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 134706147213416) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3539301) (lf 7305793433487435923464) (lf 1204359)) (node (lf 100617059360931) (lf 85769020981276) (lf 107764488405060) (lf 100617059360931)) (node (lf 110514274869385) (lf 1008922871206674490) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941733) (lf 1130496974890811412) (lf 1941733) (lf 1941733))) (node (node (lf 6346382602072256233604) (lf 11543085067) (lf 101164465848332) (lf 6346382602072256233604)) (node (lf 1433647) (lf 94565114003500) (lf 1433647) (lf 1433647)) (node (lf 680003) (lf 1035933475868033088) (lf 680003) (lf 680003)) (node (lf 1040503) (lf 1130514568150859812) (lf 1040503) (lf 1040503))) (node (node (lf 14295408787) (lf 126452897726522) (lf 936831192845123606) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 1035933474257109044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 16644030584) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 16443179112) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 9329000538) (lf 7010555472807673069606) (lf 4228112411)) (node (lf 13624713411) (lf 8265042165009354391606) (lf 13624713411) (lf 13624713411)) (node (lf 59930162274341) (lf 1103472077786349576) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 7969660047360073564168) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 936823496263729160) (lf 4630618117)) (node (lf 7046733833) (lf 123155772080156) (lf 122058139566174) (lf 7046733833)) (node (lf 58829979607107) (lf 1117018059967332410) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906513073) (lf 1130494776001740822) (lf 15906513073) (lf 15906513073))) (node (node (lf 1433739) (lf 1138740) (lf 828753600833699860) (lf 1433739)) (node (lf 16040452267) (lf 125355869110316) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 9150539933640156676168) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708437688) (lf 1103490771497566246) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237129) (lf 954868683447631936) (lf 855785094605422618) (lf 1237129)) (node (lf 12953559213) (lf 868404) (lf 12953559213) (lf 12953559213)) (node (lf 123160135106716) (lf 1035944470984310868) (lf 123160135106716) (lf 123160135106716)) (node (lf 3195157) (lf 1130525565414785092) (lf 3195157) (lf 3195157))) (node (node (lf 12953313437) (lf 126452897759334) (lf 8191210143922015158310) (lf 12953313437)) (node (lf 125908377215173) (lf 954863185017077814) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616103) (lf 1103496267042521096) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260741) (lf 7305604282303086018568) (lf 3260741) (lf 3260741)))) (node (node (node (lf 73735) (lf 3416479) (lf 7305577262904345001996) (lf 73735)) (node (lf 1417261) (lf 9150593952646429409308) (lf 7674737355146901635140) (lf 1417261)) (node (lf 7449731147) (lf 900825487046672448) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1103472078994309146) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 900819990092513334) (lf 936830093333495828) (lf 9731940489)) (node (lf 864788446912544912) (lf 9150593961442522431532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7986733079) (lf 1035937872572366920) (lf 7986733079) (lf 7986733079)) (node (lf 2056381) (lf 1130511270018580522) (lf 2056381) (lf 2056381))) (node (node (lf 972878684649324680) (lf 1035937874518523976) (lf 828753601907441700) (lf 972878684649324680)) (node (lf 96114251527134608856825886) (lf 1117015860944044084) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690051161) (lf 8456585306) (lf 53332690051161) (lf 53332690051161)) (node (lf 3440925) (lf 1130525565817438282) (lf 3440925) (lf 3440925))) (node (node (lf 2885984291) (lf 94568469331996) (lf 909828291207708714) (lf 2885984291)) (node (lf 127007486189767) (lf 9150620988537844842550) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108012517094375590) (lf 1103472078054785036) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178833) (lf 7305658325498614562824) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 936849886690279432) (lf 155659)) (node (lf 55528894341157) (lf 8264961085922410414108) (lf 882809992917844030) (lf 55528894341157)) (node (lf 44535120437257) (lf 109958276907066) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 134699570495500) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 85769020735499) (lf 747674510937079820) (lf 614411)) (node (lf 103915728511141) (lf 7379517379178834346028) (lf 999910174930747466) (lf 103915728511141)) (node (lf 123709085573321) (lf 1116998268757950528) (lf 123709085573321) (lf 123709085573321)) (node (lf 958565) (lf 1103475378200330276) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 109960223064122) (lf 936849887629803542) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 475188) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 15033253984) (lf 136903762026697) (lf 136903762026697)) (node (lf 3252619) (lf 134702926594110) (lf 3252619) (lf 3252619))) (node (node (lf 10537361549) (lf 16644137080) (lf 882795693897973796) (lf 10537361549)) (node (lf 12953575601) (lf 7379562420672666271798) (lf 12953575601) (lf 12953575601)) (node (lf 15369789635) (lf 138000118751274) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 6124949611188743929864) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3457383) (lf 882780300735184904) (lf 1335435)) (node (lf 1035923583015338118) (lf 105563585773596) (lf 999907981276201030) (lf 1035923583015338118)) (node (lf 119311039013061) (lf 116556688949306) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438324327) (lf 1103486372243030036) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 253969) (lf 1026915279751708683) (lf 7969903243938975268876) (lf 253969)) (node (lf 3154468903) (lf 8486367059599694495788) (lf 3154468903) (lf 3154468903)) (node (lf 116562394103954) (lf 116561655005256) (lf 116562394103954) (lf 116562394103954)) (node (lf 974903) (lf 1103503965503078436) (lf 974903) (lf 974903))) (node (node (lf 117108525670533) (lf 9329000506) (lf 999881587628425238) (lf 117108525670533)) (node (lf 12953526455) (lf 13422362676) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357895706) (lf 1117009263874228308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 1130511271360757822) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 1026943867054456843) (lf 792724800862027814) (lf 6375858207)) (node (lf 14161600707) (lf 12214550582) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 1103475376321282056) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277119) (lf 6272568599774962565128) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 999873891047030792) (lf 9463472261)) (node (lf 1400875) (lf 136349911810076) (lf 7969876249829001691198) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 126452293746746) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973613744) (lf 138001058545686) (lf 15973613744) (lf 15973613744))) (node (node (lf 1695879) (lf 126453166161972) (lf 855785094202769428) (lf 1695879)) (node (lf 8781505959783715651750) (lf 11543756844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406084) (lf 1035937872303833160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 1103500667102363686) (lf 2056315) (lf 2056315))) (node (node (lf 14563860617) (lf 1035933476740448320) (lf 972878684917268506) (lf 14563860617)) (node (lf 1564735) (lf 1008922871206674484) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 1026943867054456922) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 1103496271203270726) (lf 3211543) (lf 3211543))) (node (node (lf 1286289) (lf 126452897923174) (lf 7674737338654227218470) (lf 1286289)) (node (lf 1026937276696404162) (lf 100062672404534) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108203214782563847118798918) (lf 1103503963624030216) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 6125057697579801018376) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3539325) (lf 8191020978444014092300) (lf 1122439)) (node (lf 24741897609229) (lf 1026906485403975708) (lf 8191291225207982391364) (lf 24741897609229)) (node (lf 14027448523) (lf 125357211287616) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 1130500273828397082) (lf 2007267) (lf 2007267))) (node (node (lf 1187977) (lf 954863185621057590) (lf 6125012669280108625942) (lf 1187977)) (node (lf 3557187603) (lf 1026915281496997932) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422855913029654) (lf 1117002667207360584) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 1941725) (lf 1103500667370799146) (lf 1941725) (lf 1941725))) (node (node (lf 85232590831888008332066826) (lf 109959619084299) (lf 828755800930730020) (lf 85232590831888008332066826)) (node (lf 106115691372703) (lf 125352782102580) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348688) (lf 9150612004428334268512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 1103500669920936016) (lf 3211559) (lf 3211559))) (node (node (lf 3422904355) (lf 774704904928591900) (lf 909820590197129258) (lf 3422904355)) (node (lf 1035937878814244998) (lf 1116992771602710582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498697) (lf 1130496974353940492) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 747672311913824264) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548899) (lf 3440993) (lf 1071957875511640072) (lf 548899)) (node (lf 125355869642914) (lf 819740902544556060) (lf 972881985465417790) (lf 125355869642914)) (node (lf 57730333810761) (lf 737338) (lf 57730333810761) (lf 57730333810761)) (node (lf 109412288176133265261412394) (lf 1103464382010146836) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1663115) (lf 85770362912779) (lf 7453250294686092181516) (lf 1663115)) (node (lf 103915460010125) (lf 819749697295401004) (lf 8781650092559614853200) (lf 103915460010125)) (node (lf 123709085524113) (lf 1008911876761583680) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007269) (lf 101166076616740) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 475147) (lf 7305766419586253045782) (lf 14161240211)) (node (lf 105015777091735) (lf 7114014772) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 15301689444) (lf 15101272265) (lf 15101272265)) (node (lf 3318163) (lf 138001998348358) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 1026937269984591883) (lf 8781623046772594769956) (lf 103914386186381)) (node (lf 869299194305118384) (lf 8265006136212335362102) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 138003608412254) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 630578721601978376) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3441003) (lf 8191246156226359771144) (lf 1597603)) (node (lf 3288653861) (lf 8486367050803601473564) (lf 999910180299456586) (lf 3288653861)) (node (lf 972891882211819716) (lf 7114276922) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13503516619794991923246) (lf 1103496267847827476) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385035) (lf 94566456066059) (lf 936825695286984716) (lf 385035)) (node (lf 7449468967) (lf 109962706092076) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 126457259802696) (lf 46734814781461) (lf 46734814781461)) (node (lf 136356019617974) (lf 1103512761596231716) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10671546515) (lf 8456192011) (lf 6272640667264605274138) (lf 10671546515)) (node (lf 136352328261814) (lf 1035937872303685684) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 1008922871877861460) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 1103500668712976446) (lf 3293453) (lf 3293453))) (node (node (lf 1826975) (lf 123154363039840) (lf 909828290939273254) (lf 1826975)) (node (lf 8338874188302428700867) (lf 12214681654) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260036) (lf 138001058430984) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408193) (lf 7453160220494521352200) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 5682263784414951669772) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 9150539909450900865052) (lf 8191246185913173721150) (lf 90067113590792198824411146)) (node (lf 113263322349706) (lf 109964048269376) (lf 113263322349706) (lf 113263322349706)) (node (lf 974947) (lf 1130514567211335702) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 8456142855) (lf 7305793440084505690132) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 8486457131592242069548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834291348) (lf 8412724213885960978504) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007675) (lf 137999850209318) (lf 1007675) (lf 1007675))) (node (node (lf 1777813) (lf 105562176995392) (lf 8191210137324945391642) (lf 1777813)) (node (lf 35738356211759) (lf 116556688949300) (lf 35738356211759) (lf 35738356211759)) (node (lf 105785658228184424664121374) (lf 123153758814298) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 108859503738950) (lf 3326231) (lf 3326231))) (node (node (lf 15100780689) (lf 136348770959466) (lf 7969903258232626429990) (lf 15100780689)) (node (lf 1026937276495052932) (lf 8486511180285328752694) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526567) (lf 1103512759717183496) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457353) (lf 7010501413119470108680) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 3441023) (lf 7453160222693544607756) (lf 1122313)) (node (lf 59926672416781) (lf 819749693805723692) (lf 8781650085962545086532) (lf 59926672416781)) (node (lf 13893198023) (lf 12885934144) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 1130511268944838682) (lf 2023651) (lf 2023651))) (node (node (lf 1712273) (lf 1035927978913873974) (lf 693636812966674454) (lf 1712273)) (node (lf 1387172460461703204) (lf 94566456573996) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8120901717) (lf 126458065109076) (lf 8120901717) (lf 8120901717)) (node (lf 69826975227999) (lf 1130534359763107882) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 711654513434574986) (lf 1138778) (lf 7969786163542802956324) (lf 711654513434574986)) (node (lf 105565935485086) (lf 136347898544180) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025179345) (lf 1117015860944126048) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408169) (lf 138002668781648) (lf 3408169) (lf 3408169))) (node (node (lf 12013838499) (lf 864776894657495068) (lf 855785096081817648) (lf 12013838499)) (node (lf 44535120453701) (lf 105559156588602) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274569) (lf 1103486371706159116) (lf 7047274569) (lf 7047274569)) (node (lf 3490133) (lf 7305676339897124077576) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 7969849198544423469064) (lf 1204357)) (node (lf 6912532515) (lf 85767947239452) (lf 891820490707484740) (lf 6912532515)) (node (lf 99135754527523827993837576) (lf 868410) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315742821) (lf 1103472078591655956) (lf 7315742821) (lf 7315742821))) (node (node (lf 9887652990688889487364) (lf 94561892663303) (lf 855785093665898508) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 94564040261676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1026926275271098432) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1103489671851704356) (lf 8121147495) (lf 8121147495))) (node (node (lf 29139004465157) (lf 6040272907) (lf 882787997316579350) (lf 29139004465157)) (node (lf 100617327796375) (lf 12885426228) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189259) (lf 136354877866086) (lf 52233044189259) (lf 52233044189259)) (node (lf 3449251) (lf 134704671424600) (lf 3449251) (lf 3449251))) (node (node (lf 14832345229) (lf 123151745499147) (lf 7453250308979743342630) (lf 14832345229)) (node (lf 5570601027) (lf 9150449851752004452406) (lf 5570601027) (lf 5570601027)) (node (lf 55531981545509) (lf 1130484879457419272) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473719) (lf 828743704423596040) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 8191264170624869285896) (lf 2483101701)) (node (lf 7046832167) (lf 8412616103305648078876) (lf 114361558171728) (lf 7046832167)) (node (lf 972891882211819656) (lf 1035951066443415610) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407076245678) (lf 1130534358286712852) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 105557411659787) (lf 8191029990041315360788) (lf 1302673)) (node (lf 12819243183) (lf 9150485875051465343020) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 8265096218100487585864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583272) (lf 134702523793446) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 819742003734659206) (lf 12886007872) (lf 828755800259641370) (lf 819742003734659206)) (node (lf 11585104751532957909034) (lf 737332) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820701) (lf 1026937270387376212) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 1130534361105285182) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 1117018059967332363) (lf 101166210678822) (lf 12819095703)) (node (lf 11953940559313576148996) (lf 8265096208204882935862) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099008066820014244) (lf 1103490769484300296) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522881) (lf 6051225685288554807304) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 6493920523659648335884) (lf 13221666949)) (node (lf 783720904639398026) (lf 1035913683048022044) (lf 8191327250706466537534) (lf 783720904639398026)) (node (lf 6376005711) (lf 8412616123096857378880) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 1130525562327777302) (lf 1007699) (lf 1007699))) (node (node (lf 5435957261) (lf 100059450884107) (lf 8191246162823429537812) (lf 5435957261)) (node (lf 106114751766673) (lf 94565114265644) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376022087) (lf 1008916276150272072) (lf 6376022087) (lf 6376022087)) (node (lf 893021) (lf 134702523826218) (lf 893021) (lf 893021))) (node (node (lf 1515657) (lf 954873081225707592) (lf 972862188887408666) (lf 1515657)) (node (lf 69823216705591) (lf 136347495645236) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160269275294) (lf 125352782102618) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277083) (lf 1130534361642156102) (lf 3277083) (lf 3277083))) (node (node (lf 1843393) (lf 136348502573176) (lf 999890383721447462) (lf 1843393)) (node (lf 6912794691) (lf 8486529194683838267446) (lf 6912794691) (lf 6912794691)) (node (lf 135805189808295) (lf 1103464381473275916) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244363) (lf 6272640657369000624136) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9731907717) (lf 100064618266635) (lf 7010456379322219577356) (lf 9731907717)) (node (lf 11068532857727317475340) (lf 11543150636) (lf 8191327255104513048646) (lf 11068532857727317475340)) (node (lf 16040714439) (lf 8486457142587358347328) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 1130517866014703642) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 100062672109579) (lf 7969741119849947774998) (lf 1812111379)) (node (lf 1499191) (lf 12214255668) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 15033172058) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529118) (lf 1130512369932877872) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1286173) (lf 15301959780) (lf 891813892295540772) (lf 1286173)) (node (lf 175926223028272) (lf 954863182198292534) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305041) (lf 1035953267077333092) (lf 15101305041) (lf 15101305041)) (node (lf 3260715) (lf 138003205652568) (lf 3260715) (lf 3260715))) (node (node (lf 15235080355) (lf 1026906483658752028) (lf 7969849220534656024624) (lf 15235080355)) (node (lf 48933703852103) (lf 105560230330426) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032777) (lf 1130512367516958732) (lf 8121032777) (lf 8121032777)) (node (lf 3424599) (lf 7305703361494888349704) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 882806691161735176) (lf 286725)) (node (lf 3557138469) (lf 7379517370382741323804) (lf 891809490222497840) (lf 3557138469)) (node (lf 57729259986953) (lf 109957203165242) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930564976683) (lf 1103500665357533196) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 106507) (lf 10469212171) (lf 6494001588452941152268) (lf 106507)) (node (lf 103915460059301) (lf 94565113954348) (lf 936859780147445834) (lf 103915460059301)) (node (lf 1513254010252492816) (lf 1026926274868363328) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 9224480056518695862450) (lf 1130534358689366042) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 100064014286859) (lf 8191147084731138834454) (lf 10134659219)) (node (lf 65425170161703) (lf 100064014286900) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622493385) (lf 1032282) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 1130525564072607792) (lf 3195139) (lf 3195139))) (node (node (lf 10478164980977407000588) (lf 16643981319) (lf 1071957877390688292) (lf 10478164980977407000588)) (node (lf 12953575613) (lf 100062672142390) (lf 12953575613) (lf 12953575613)) (node (lf 7181475939) (lf 137998105485324) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 138004682096744) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335431) (lf 3359079) (lf 7674728314962298044424) (lf 1335431)) (node (lf 127005875298467) (lf 1116978477548388380) (lf 909835988728627270) (lf 127005875298467)) (node (lf 119311039013063) (lf 1026937269984591930) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941677) (lf 1130500273425743892) (lf 1941677) (lf 1941677))) (node (node (lf 702640716170477700) (lf 11543863340) (lf 7453340366678639755276) (lf 702640716170477700)) (node (lf 3288719403) (lf 1116987273641410604) (lf 3288719403) (lf 3288719403)) (node (lf 679955) (lf 1116998268758081600) (lf 679955) (lf 679955)) (node (lf 8523800631) (lf 1103496268921569316) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 126453166161978) (lf 8191327228716233981974) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 105560230330420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 1008922871206723668) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 16845832296) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 9060728922) (lf 7305703377987562766374) (lf 6375596059)) (node (lf 14161584323) (lf 8486403093894271664182) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 1130493675550572552) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 8191020976244990836744) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 8191327221019652587528) (lf 2483200005)) (node (lf 7046832137) (lf 125354795368476) (lf 1071978769453793374) (lf 7046832137)) (node (lf 12175256455500754599946) (lf 125352782102586) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15973843152) (lf 1130496975025029142) (lf 15973843152) (lf 15973843152))) (node (node (lf 1695883) (lf 116557292929076) (lf 747678908983590932) (lf 1695883)) (node (lf 12819226791) (lf 126455380754476) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 954873080621727816) (lf 121510599237829) (lf 121510599237829)) (node (lf 1121531563521802424) (lf 1130512369261789222) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1515671) (lf 105562445135936) (lf 882806692369694746) (lf 1515671)) (node (lf 12953559197) (lf 16643981364) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1117009263874359380) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 134703328591940) (lf 3227925) (lf 3227925))) (node (node (lf 15100797085) (lf 126453166194790) (lf 855775195645329446) (lf 15100797085)) (node (lf 117111478853765) (lf 1008906378532306998) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273252903) (lf 1130517864806744072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 7969687068957837836296) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 3441021) (lf 7453151215494289850380) (lf 188423)) (node (lf 26941055131685) (lf 1008892086894460956) (lf 7969885260326791331908) (lf 26941055131685)) (node (lf 6375989319) (lf 116561118134336) (lf 6375989319) (lf 6375989319)) (node (lf 111830139851395718072385586) (lf 1130493676758532122) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187981) (lf 12214255623) (lf 8191327227616722354196) (lf 1187981)) (node (lf 1466419) (lf 1008900882987483180) (lf 1466419) (lf 1466419)) (node (lf 12618104422856315781190) (lf 9150620998433449492552) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 2007277) (lf 1130512369530224682) (lf 2007277) (lf 2007277))) (node (node (lf 1269787) (lf 109960223342664) (lf 7969741127546529169444) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 123153758814260) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018385) (lf 136347898544218) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 134703731245130) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 8264916049926136627228) (lf 999900283755282474) (lf 2886000675)) (node (lf 127007486173379) (lf 1035927978309894198) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720617126) (lf 1130493675819008012) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211601) (lf 7453232278088559411208) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 972878683709308936) (lf 286731)) (node (lf 125905692565667) (lf 8412535038512355262492) (lf 891817192172601406) (lf 125905692565667)) (node (lf 57730333745221) (lf 1117002666804314170) (lf 57730333745221) (lf 57730333745221)) (node (lf 58830516477995) (lf 137998105378828) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155211) (lf 85771235967004) (lf 828755799320117260) (lf 1155211)) (node (lf 97318390243469) (lf 100067101294636) (lf 8781650089261079969866) (lf 97318390243469)) (node (lf 14027448521) (lf 105561572720704) (lf 14027448521) (lf 14027448521)) (node (lf 958549) (lf 1130496975964553252) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 109955995090955) (lf 972878684648833046) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 6040272948) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368585) (lf 136354475212896) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 138001461477438) (lf 3260675) (lf 3260675))) (node (node (lf 12684861595) (lf 1032203) (lf 891802893152731172) (lf 12684861595)) (node (lf 12953559225) (lf 105565330604086) (lf 12953559225) (lf 12953559225)) (node (lf 15369789603) (lf 138000521404464) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 6493884492663606050824) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3539303) (lf 7453376393276635529224) (lf 1597579)) (node (lf 1035927981061849222) (lf 7822284264148849655836) (lf 108864000032838) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 123151745499194) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324303) (lf 1130507970007253012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385041) (lf 1026915282369413164) (lf 8191264172823892541452) (lf 385041)) (node (lf 4228243499) (lf 864785693569187884) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 13422510152) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 1130525563267301412) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 136347495383051) (lf 8781650060673777647638) (lf 954848892909928580)) (node (lf 136902151184567) (lf 954873077803057204) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584816600607743361050) (lf 116556688998484) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 1130512370872401982) (lf 3195149) (lf 3195149))) (node (node (lf 1302683) (lf 123152416636939) (lf 855785095410728998) (lf 1302683)) (node (lf 15235342531) (lf 123157516910646) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076773038304034852) (lf 1130496974085505032) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309887) (lf 6493929528659879837704) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 8781650052977196253192) (lf 10000343173)) (node (lf 58827831877675) (lf 10470015004) (lf 882809987549134910) (lf 58827831877675)) (node (lf 113263322349706) (lf 136347495776314) (lf 113263322349706) (lf 113263322349706)) (node (lf 15839396016) (lf 1130507970141470742) (lf 15839396016) (lf 15839396016))) (node (node (lf 1433759) (lf 136348502523956) (lf 936849887495585812) (lf 1433759)) (node (lf 1450033) (lf 954857685043019820) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 109958277054536) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040507) (lf 1130522264866586662) (lf 1040507) (lf 1040507))) (node (node (lf 14564139159) (lf 105560230330379) (lf 999900282681540634) (lf 14564139159)) (node (lf 35738356244535) (lf 1026937269984591924) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034719) (lf 1035951066443415642) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227927) (lf 1130517868967493702) (lf 3227927) (lf 3227927))) (node (node (lf 1581213) (lf 126452293746699) (lf 7969885243834116915238) (lf 1581213)) (node (lf 954873085387358340) (lf 1116992771199811638) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798886) (lf 1130525561388253192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 6272631650169745866760) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3359103) (lf 666609717644263436) (lf 1237127)) (node (lf 59926403964941) (lf 1035913684658733084) (lf 936856481612562500) (lf 59926403964941)) (node (lf 14027448519) (lf 126456722931776) (lf 14027448519) (lf 14027448519)) (node (lf 2007251) (lf 134702523695130) (lf 2007251) (lf 2007251))) (node (node (lf 11879456905) (lf 100064886997046) (lf 828747003898052630) (lf 11879456905)) (node (lf 3959873587) (lf 9150620983040286703660) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 14227816532) (lf 1777753) (lf 1777753)) (node (lf 1941693) (lf 1130522265135022122) (lf 1941693) (lf 1941693))) (node (node (lf 85232590957989897477251082) (lf 109960491941960) (lf 7969759141945038684196) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 126452293746740) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315920) (lf 1026943868799320160) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227943) (lf 1103503968455868496) (lf 3227943) (lf 3227943))) (node (node (lf 6644129827) (lf 9150359765465805717532) (lf 972870984980430890) (lf 6644129827)) (node (lf 1035941177416278150) (lf 900825483422728250) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047274597) (lf 1130500272888872972) (lf 7047274597) (lf 7047274597)) (node (lf 3391829) (lf 8781397851398063046664) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 7305766411889671651336) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 864776894657544220) (lf 999903583229689918) (lf 125355399856260)) (node (lf 48933703852041) (lf 15033172026) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288167125515646877738) (lf 1130485979774369812) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 24740957921293) (lf 85771236130844) (lf 7969759128750899150860) (lf 24740957921293)) (node (lf 130303739076749) (lf 819749698637578284) (lf 999917871512141912) (lf 130303739076749)) (node (lf 14027399313) (lf 9150593972437638709312) (lf 14027399313) (lf 14027399313)) (node (lf 2007253) (lf 138001058660388) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 1138746) (lf 7969849206241004863510) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 136347495383092) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 136354743648356) (lf 16711950553) (lf 16711950553)) (node (lf 3326211) (lf 138002266783818) (lf 3326211) (lf 3326211))) (node (node (lf 121506572230797) (lf 1117009264881107028) (lf 999889284209819684) (lf 121506572230797)) (node (lf 1597507) (lf 8412580088802280210486) (lf 1597507) (lf 1597507)) (node (lf 59930430972003) (lf 138004682154094) (lf 59930430972003) (lf 59930430972003)) (node (lf 3359031) (lf 5534689829625983565832) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 891787499989942280) (lf 7158066364012550996100)) (node (lf 2617548809) (lf 9150449837458353291292) (lf 111063023288394) (lf 2617548809)) (node (lf 7969930299079227113608) (lf 136347495645242) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13503584176538181550126) (lf 1103500665894404116) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81605370723245044590002182) (lf 94567329153068) (lf 8191327223218675843084) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 7822320301741961707564) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 13422641224) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 1130534359360454692) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 9329164346) (lf 828753601236353050) (lf 12282159251)) (node (lf 34638576115739) (lf 1117002666804314164) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869853) (lf 9150593983432754987092) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 1130522266477199422) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 123153758814219) (lf 936849888703545382) (lf 10671579287)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 1130507969201946632) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440961) (lf 7969669054559328321544) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 6051198665889813790732) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 954848891365916700) (lf 891817186803892286) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 7822320312737077985344) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 1103496267982045206) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 9060728884) (lf 882786897804951572) (lf 1187857)) (node (lf 106114751783085) (lf 9150539918246993887276) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376071239) (lf 8486511190180933402696) (lf 6376071239) (lf 6376071239)) (node (lf 1007725) (lf 1103512761730449446) (lf 1007725) (lf 1007725))) (node (node (lf 12416360585) (lf 105561572507659) (lf 8191264180520473935898) (lf 12416360585)) (node (lf 69823350956087) (lf 125351037190196) (lf 69823350956087) (lf 69823350956087)) (node (lf 15034212558) (lf 1035953265466703962) (lf 15034212558) (lf 15034212558)) (node (lf 3162395) (lf 134703462809670) (lf 3162395) (lf 3162395))) (node (node (lf 15101075613) (lf 9060728938) (lf 8781559997477323096102) (lf 15101075613)) (node (lf 1026937276696404100) (lf 1008906379203444790) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 127008828350631) (lf 1130534357481406472) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490121) (lf 7305649318299359805448) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4899020805) (lf 3473791) (lf 675616916899020812) (lf 4899020805)) (node (lf 59926403915789) (lf 94561892728876) (lf 8781560015069509140550) (lf 59926403915789)) (node (lf 14966972619) (lf 954868680159297600) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 1130512368456482842) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 1035927979182309430) (lf 828753600967917590) (lf 14027202705)) (node (lf 1387172460461703188) (lf 1116987274044571692) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510288969) (lf 14227947604) (lf 6510288969) (lf 6510288969)) (node (lf 69826975227967) (lf 134702523875376) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 86871888846986) (lf 15033491552) (lf 792723701350400036) (lf 86871888846986)) (node (lf 864796144030826654) (lf 864791188308705334) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321433) (lf 123153758896224) (lf 15101321433) (lf 15101321433)) (node (lf 3522857) (lf 1130534362313244752) (lf 3522857) (lf 3522857))) (node (node (lf 15235063971) (lf 10469408796) (lf 936849889374634032) (lf 15235063971)) (node (lf 48933166964805) (lf 1008911876090232890) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500738633) (lf 1130507969470382092) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539285) (lf 8191120055436793167880) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 8191210127429340741640) (lf 1335429)) (node (lf 6912663591) (lf 1008892084880883740) (lf 909834889216999492) (lf 6912663591)) (node (lf 99135754527527676485877768) (lf 16643981370) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742765) (lf 1103473178103300116) (lf 7315742765) (lf 7315742765))) (node (node (lf 9887652997286160605194) (lf 94561892663307) (lf 909828289194442764) (lf 9887652997286160605194)) (node (lf 8707709976289488486540) (lf 1008900880973905964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 696403) (lf 1026926276613275712) (lf 696403) (lf 696403)) (node (lf 991351) (lf 1103490771363348516) (lf 991351) (lf 991351))) (node (node (lf 46732801187861) (lf 9328869434) (lf 891795196571336726) (lf 46732801187861)) (node (lf 105015642742935) (lf 954868679756480564) (lf 105015642742935) (lf 105015642742935)) (node (lf 52233044189211) (lf 15436071014) (lf 52233044189211) (lf 52233044189211)) (node (lf 3514795) (lf 134705074077790) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 123154631229530) (lf 8191120071929467584550) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 864791192469504054) (lf 5033746499) (lf 5033746499)) (node (lf 59930430971973) (lf 1103464381204840456) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522871) (lf 7231790284410349322248) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 909801898499457032) (lf 4630585349)) (node (lf 7046750217) (lf 9150485866255372320796) (lf 1071971072872398928) (lf 7046750217)) (node (lf 972891882211803272) (lf 123152416636986) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040960209) (lf 1130488178931875862) (lf 16040960209) (lf 16040960209))) (node (node (lf 1433745) (lf 109960223064116) (lf 675621314945531924) (lf 1433745)) (node (lf 16040468655) (lf 116559775957036) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726246480931749908) (lf 8412670170690432434248) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 138001058676774) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237141) (lf 12885426187) (lf 7010528444612839030810) (lf 1237141)) (node (lf 11585104751532957909018) (lf 15033172020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305045) (lf 9150611997831264501844) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 1103490773510832196) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 1117018061242564708) (lf 1071957877524906022) (lf 14966579351)) (node (lf 117111478853827) (lf 8412670160794827784246) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 1130512367248523272) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 6125012661583527231496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 828743704692031500) (lf 13221798021)) (node (lf 95669055742090) (lf 1116978477548650524) (lf 972881980096708670) (lf 95669055742090)) (node (lf 7449747535) (lf 8486403099391829803072) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 134700241584150) (lf 1007667) (lf 1007667))) (node (node (lf 3288473609) (lf 100064886734902) (lf 891794097059708948) (lf 3288473609)) (node (lf 12953460909) (lf 1116987273641672748) (lf 12953460909) (lf 12953460909)) (node (lf 6376022039) (lf 8486529204579442917448) (lf 6376022039) (lf 6376022039)) (node (lf 1711434936395595868) (lf 138001058709546) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1777801) (lf 109960223211592) (lf 8781650062872800903194) (lf 1777801)) (node (lf 69823216705583) (lf 8456454196) (lf 69823216705583) (lf 69823216705583)) (node (lf 123160269275294) (lf 126450951569498) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293467) (lf 1130517869235929162) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880251736208) (lf 136348771008632) (lf 8781650069469870669862) (lf 1008911880251736208)) (node (lf 6912860231) (lf 1026920777712959542) (lf 6912860231) (lf 6912860231)) (node (lf 1108016365720846534) (lf 1130485979237498892) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260747) (lf 6494001586253917896712) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13490004101) (lf 136348502523915) (lf 7453178237092054122508) (lf 13490004101)) (node (lf 97318390292645) (lf 94564040212524) (lf 972886378143219782) (lf 97318390292645)) (node (lf 16040845519) (lf 954868681233039424) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1103500666297057306) (lf 2056371) (lf 2056371))) (node (node (lf 5570207763) (lf 100064887128118) (lf 8191102048734865047574) (lf 5570207763)) (node (lf 34638307680295) (lf 954863182198259764) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 15301640282) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529086) (lf 1130514568956166192) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15944730714125) (lf 15435874315) (lf 936849888569327652) (lf 15944730714125)) (node (lf 21475369022) (lf 100061598400566) (lf 21475369022) (lf 21475369022)) (node (lf 15101272273) (lf 1117018059967381604) (lf 15101272273) (lf 15101272273)) (node (lf 3309867) (lf 1130534362850115672) (lf 3309867) (lf 3309867))) (node (node (lf 12013887651) (lf 1035913683047710748) (lf 855780693203468336) (lf 12013887651)) (node (lf 57729796874311) (lf 1116998268757737530) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030211084387) (lf 1103492968776024076) (lf 61030211084387) (lf 61030211084387)) (node (lf 3490135) (lf 7969786148149640167432) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 891813890416492552) (lf 548869)) (node (lf 6778363941) (lf 100066027552796) (lf 7969903263730184568880) (lf 6778363941)) (node (lf 48933703852101) (lf 1008916274136809530) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076801099) (lf 1103503963892465676) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 221195) (lf 10470121500) (lf 828753600296828940) (lf 221195)) (node (lf 95119232770189) (lf 1116987273641361452) (lf 8191327257303536304202) (lf 95119232770189)) (node (lf 1513262256791076880) (lf 1035933474257322048) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007157) (lf 1103473179177041956) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 105557411708939) (lf 792716004769005590) (lf 10403094675)) (node (lf 65425170161687) (lf 105557411708980) (lf 65425170161687) (lf 65425170161687)) (node (lf 136904298930389) (lf 125359358771296) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 138000521297968) (lf 3219847) (lf 3219847))) (node (node (lf 1279072873654419468) (lf 16644104312) (lf 7969849213937586257956) (lf 1279072873654419468)) (node (lf 106115691389105) (lf 1116992771199549494) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 137999045009434) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 5460866824533992112136) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597575) (lf 3408231) (lf 7969876220142187741192) (lf 1597575)) (node (lf 127005875364007) (lf 85770363158556) (lf 936857586492899398) (lf 127005875364007)) (node (lf 114912455614601) (lf 116555346772026) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676909) (lf 134702523645972) (lf 15906676909) (lf 15906676909))) (node (node (lf 774698310208405636) (lf 954857684640038923) (lf 7453376395475658784780) (lf 774698310208405636)) (node (lf 4228259887) (lf 105564659515436) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 105561572851776) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 1130517866685792292) (lf 974951) (lf 974951))) (node (node (lf 14295474325) (lf 9060565050) (lf 972859989864153110) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 1116998268757737524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 1026937269984641108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227913) (lf 134706147819630) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 8456454155) (lf 7969786164642314584102) (lf 4228112407)) (node (lf 15235326147) (lf 900819989488533558) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280612) (lf 1103473177297993736) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 666607518621007880) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 972852293282758664) (lf 4630683653)) (node (lf 1333122667527847972) (lf 126454307012636) (lf 130854232637544) (lf 1333122667527847972)) (node (lf 12175328513094792527882) (lf 126450951569466) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15973843120) (lf 1130500273559961622) (lf 15973843120) (lf 15973843120))) (node (node (lf 1302663) (lf 116553870114827) (lf 8191120062033862934548) (lf 1302663)) (node (lf 16040452263) (lf 11543593004) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 1008916274136957000) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 1130514568285077542) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1777815) (lf 1008911876090232843) (lf 891813891624452122) (lf 1777815)) (node (lf 12684992669) (lf 1032244) (lf 12684992669) (lf 12684992669)) (node (lf 6510338139) (lf 116556689129556) (lf 6510338139) (lf 6510338139)) (node (lf 3277077) (lf 1130534361507938372) (lf 3277077) (lf 3277077))) (node (node (lf 1581215) (lf 1117019160485757030) (lf 7305793449980110340134) (lf 1581215)) (node (lf 125907571875973) (lf 1026920777310224438) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 1103500665089097736) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 8191047997842755108872) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 3473789) (lf 7674512144379207122956) (lf 319495)) (node (lf 26941055131661) (lf 8486529180390187106332) (lf 891820485338775620) (lf 26941055131661)) (node (lf 7449731143) (lf 12885639232) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 1130494776270176282) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 12214255627) (lf 972858890352525332) (lf 11879456909)) (node (lf 3691421747) (lf 8486529189186280128556) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856315781142) (lf 1035937873914544200) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 2007261) (lf 1130514568553513002) (lf 2007261) (lf 2007261))) (node (node (lf 50031738724379) (lf 1117002667811340360) (lf 747687705076613156) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 1035953265466703924) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12986944728738600517712) (lf 8486529217773582450784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 138002266128458) (lf 3522845) (lf 3522845))) (node (node (lf 3422871587) (lf 8412490002516081475612) (lf 101166479114282) (lf 3422871587)) (node (lf 927851487757353094) (lf 1116992771199942710) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870067985174806694) (lf 1130494775330652172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 7969741112153366380552) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3375457) (lf 999900281473581064) (lf 286739)) (node (lf 125905692565637) (lf 8486322014807327686684) (lf 909831590682116158) (lf 125905692565637)) (node (lf 48933166948361) (lf 109959619084346) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261609034) (lf 1103512759985618956) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1269899) (lf 1116978478555529244) (lf 7010528436916257636364) (lf 1269899)) (node (lf 103915728511117) (lf 8412535047308448284716) (lf 972891875701358672) (lf 103915728511117)) (node (lf 15101206735) (lf 8412724209487914467392) (lf 15101206735) (lf 15101206735)) (node (lf 958517) (lf 1130500274499485732) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 109960491499578) (lf 999900282413105174) (lf 14161207443)) (node (lf 101717107957927) (lf 125351036928052) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 15033417824) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 134703329247300) (lf 3285391) (lf 3285391))) (node (node (lf 14832345243) (lf 1138814) (lf 8191327236412815376420) (lf 14832345243)) (node (lf 12953559217) (lf 7822284278442500816950) (lf 12953559217) (lf 12953559217)) (node (lf 15504007363) (lf 138001460928574) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 7010393326728413020168) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3359083) (lf 7674737322161552801800) (lf 1335443)) (node (lf 1035927981531652230) (lf 8265006121918684200988) (lf 1071965575314260038) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 125351037190202) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324271) (lf 1130512368053829652) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647185) (lf 1035922481624170540) (lf 909804097522712588) (lf 647185)) (node (lf 7449468971) (lf 9150449846254446313516) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369429) (lf 123158724870216) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 134701181108260) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 136348770959418) (lf 7453223280784909303834) (lf 1237015)) (node (lf 16711622839) (lf 1008916274136809524) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 8412724220483030745172) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 1130514569895690302) (lf 3244301) (lf 3244301))) (node (node (lf 1302679) (lf 1117015861950873696) (lf 882806693175001126) (lf 1302679)) (node (lf 14161633475) (lf 125356540198966) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 1130500272620437512) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 7010438362724686807048) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 1071931485487693832) (lf 11074084997)) (node (lf 58827831894059) (lf 8265096193911231774748) (lf 7674737351848366751806) (lf 58827831894059)) (node (lf 13826089098) (lf 8456585274) (lf 13826089098) (lf 13826089098)) (node (lf 974965) (lf 1130511268676403222) (lf 974965) (lf 974965))) (node (node (lf 1695903) (lf 136347495333899) (lf 972878684514615316) (lf 1695903)) (node (lf 4362477613) (lf 8265096202707324796972) (lf 4362477613) (lf 4362477613)) (node (lf 9002984002601856041108) (lf 1117002666804461640) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007723) (lf 1130525563401519142) (lf 1007723) (lf 1007723))) (node (node (lf 1220745) (lf 1116998269764829248) (lf 101165405372442) (lf 1220745)) (node (lf 35738356244527) (lf 1035944469373550644) (lf 35738356244527) (lf 35738356244527)) (node (lf 8523620447) (lf 123152416637018) (lf 8523620447) (lf 8523620447)) (node (lf 3277079) (lf 1103500669249847366) (lf 3277079) (lf 3277079))) (node (node (lf 1843357) (lf 126453166358630) (lf 8191246172719034187814) (lf 1843357)) (node (lf 1026930679425286276) (lf 100064014581814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214755541699262988326) (lf 134699302060040) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293511) (lf 6493992579054663139336) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3383707) (lf 8781316788803793485836) (lf 1368199)) (node (lf 26941055082509) (lf 85770363551772) (lf 972885278631592004) (lf 26941055082509)) (node (lf 14966989007) (lf 12885770304) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 138001058578458) (lf 2007219) (lf 2007219))) (node (node (lf 14026940553) (lf 1008906381149601846) (lf 7010456384819777716246) (lf 14026940553)) (node (lf 12282388643) (lf 1035922480751755308) (lf 12282388643) (lf 12282388643)) (node (lf 6510288981) (lf 123159530176596) (lf 6510288981) (lf 6510288981)) (node (lf 1810621) (lf 1130525563669954602) (lf 1810621) (lf 1810621))) (node (node (lf 85232590957989897410068490) (lf 14228217940) (lf 765702103586127908) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 136347495776308) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401323098192) (lf 9150621011627589025888) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260711) (lf 1130525566220091472) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 774704906270769180) (lf 999892582744703018) (lf 11208532131)) (node (lf 1035941177349128326) (lf 12885426234) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755017) (lf 134702523580428) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424597) (lf 6494019600652427411464) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 7453340364479616499720) (lf 1106053)) (node (lf 125355869642884) (lf 10469457948) (lf 104465953521726) (lf 125355869642884)) (node (lf 57729796874249) (lf 15301640250) (lf 57729796874249) (lf 57729796874249)) (node (lf 109412288176132714901618730) (lf 1103466581033435156) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 80999653353768227677749252) (lf 94561490010123) (lf 8191120057635816423436) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 864785690750566444) (lf 1071975465952804952) (lf 6936768500368374268044)) (node (lf 15101206673) (lf 1008911878103760960) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 1103486373316771876) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 116553870163979) (lf 8191210135125922136086) (lf 1220629)) (node (lf 135802102669479) (lf 8456192052) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 15301853284) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 134704134553680) (lf 3350935) (lf 3350935))) (node (node (lf 10537312397) (lf 116557293273172) (lf 828755801064947750) (lf 10537312397)) (node (lf 4765294659) (lf 8486367065097252634678) (lf 4765294659) (lf 4765294659)) (node (lf 57731139264581) (lf 1103458883646619656) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408183) (lf 6124985639985762959368) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3539307) (lf 8781541966586139164680) (lf 872488965)) (node (lf 7046750245) (lf 864776898818342940) (lf 972891881070067792) (lf 7046750245)) (node (lf 936859236700815496) (lf 8456454202) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911055) (lf 1130525562193559572) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 100059182432267) (lf 972854492306014220) (lf 1187979)) (node (lf 11879702699) (lf 8265042159511796252716) (lf 11879702699) (lf 11879702699)) (node (lf 51132995510293) (lf 136352864600136) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440295513) (lf 1130496976098770982) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12282224791) (lf 900825487650652224) (lf 7305658335394219212826) (lf 12282224791)) (node (lf 34638576050203) (lf 109959619084340) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 1008922873220038740) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 1130525565012131902) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 123154631475296) (lf 972878685722574886) (lf 12819095707)) (node (lf 55531042054213) (lf 12214845494) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 1103489669972656136) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473729) (lf 8191029983444245594120) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 6124985642184786214924) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 1008892084881145884) (lf 8781541996272953114686) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 900825484630753344) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 1130517865746268182) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 8456142859) (lf 7674737328758622568468) (lf 1140957193)) (node (lf 11879702701) (lf 954857687458938924) (lf 11879702701) (lf 11879702701)) (node (lf 6376071191) (lf 1008916274808094792) (lf 6376071191) (lf 6376071191)) (node (lf 1007709) (lf 1130534359494672422) (lf 1007709) (lf 1007709))) (node (node (lf 14563844233) (lf 13422878792) (lf 936833391868379162) (lf 14563844233)) (node (lf 69823350956063) (lf 126450683035700) (lf 69823350956063) (lf 69823350956063)) (node (lf 123160269275294) (lf 125351439925338) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195163) (lf 138001997692998) (lf 3195163) (lf 3195163))) (node (node (lf 1581201) (lf 8456585227) (lf 8191327237512327004198) (lf 1581201)) (node (lf 1630279) (lf 9150593966940080570422) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 1103463281961631756) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 7969732104954111623176) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4899086345) (lf 3506559) (lf 6272586616372495335436) (lf 4899086345)) (node (lf 11068532859376786292772) (lf 864785690750517292) (lf 7969930297422576746566) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 8265096213702441074752) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1130514567479771162) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 100062672109575) (lf 7010510428015306260502) (lf 1204243)) (node (lf 11363716796102272647188) (lf 864791188308672564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120967257) (lf 136353669906516) (lf 8120967257) (lf 8120967257)) (node (lf 69826975096895) (lf 138001058758704) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 85772310036618) (lf 15033524320) (lf 855785095276511268) (lf 85772310036618)) (node (lf 105015575691422) (lf 900819985864540214) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321425) (lf 1117015861346893920) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 1130525566756962392) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 954848888547082268) (lf 101166881767472) (lf 11476983971)) (node (lf 57729259987013) (lf 1026926274868150330) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032805) (lf 1103489670241091596) (lf 8121032805) (lf 8121032805)) (node (lf 3359063) (lf 828759097586614280) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 855758702970912776) (lf 1597573)) (node (lf 56628540203047) (lf 1026906483658801180) (lf 936856486981271620) (lf 56628540203047)) (node (lf 114912455614661) (lf 1032250) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693613) (lf 1130494775867523092) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293082253) (lf 864785690750451723) (lf 936849886958714892) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 1026915279751823404) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 1035933474525855808) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 1130512369127571492) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 125351036928011) (lf 8781541974282720559126) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 105559156588596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398212635) (lf 16643981418) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 122058139721822) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 126452897726554) (lf 765703203097755686) (lf 1302559)) (node (lf 6644392003) (lf 109963377180726) (lf 6644392003) (lf 6644392003)) (node (lf 59930430971941) (lf 1130485978969063432) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359035) (lf 7305577260705321746440) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 7969930263337716285448) (lf 1409392645)) (node (lf 3288637449) (lf 116558702215196) (lf 999917876880851032) (lf 3288637449)) (node (lf 1663051) (lf 1117015860944044090) (lf 1663051) (lf 1663051)) (node (lf 16040960177) (lf 1103472078725873686) (lf 16040960177) (lf 16040960177))) (node (node (lf 1695889) (lf 109955995041803) (lf 7969732111551181389844) (lf 1695889)) (node (lf 11745452199) (lf 11543461932) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400518164) (lf 8486457146985404858440) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988130267224) (lf 1130507971215212582) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12416376981) (lf 12886040640) (lf 7453250302382673575962) (lf 12416376981)) (node (lf 11585104751532957843482) (lf 15301640244) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101304989) (lf 1026937271729553492) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 1103496271069052996) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 125352782102539) (lf 7305766428382346068006) (lf 14966841503)) (node (lf 125907571876035) (lf 8486457137089800208438) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616163) (lf 1103492968507588616) (lf 61029942616163) (lf 61029942616163)) (node (lf 3195205) (lf 828747002958528520) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7010429357724455305228) (lf 7231862348606289805445)) (node (lf 94569476931722) (lf 8412724189696705167388) (lf 999903577860980798) (lf 94569476931722)) (node (lf 5302214727) (lf 900825485704495168) (lf 5302214727) (lf 5302214727)) (node (lf 811091) (lf 137998776467478) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 864791193073483830) (lf 8191264177221939052564) (lf 5435957257)) (node (lf 11879686289) (lf 8412724198492798189612) (lf 11879686289) (lf 11879686289)) (node (lf 5570617367) (lf 9150611991234194735176) (lf 5570617367) (lf 5570617367)) (node (lf 2056429) (lf 1130507971483648042) (lf 2056429) (lf 2056429))) (node (node (lf 1777849) (lf 1008916276754251848) (lf 6272640672762163413028) (lf 1777849)) (node (lf 69823216705567) (lf 1026943867054456884) (lf 69823216705567) (lf 69823216705567)) (node (lf 14966964382) (lf 126452293746778) (lf 14966964382) (lf 14966964382)) (node (lf 3375389) (lf 1103500669518282826) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 774704901304713244) (lf 1071947978162110502) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1026920779055136822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 1103466580496564236) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293515) (lf 828753600028393480) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13490069641) (lf 85765396856843) (lf 8191048000041778364428) (lf 13490069641)) (node (lf 103915728511147) (lf 1008900880973856812) (lf 8781623065464292442182) (lf 103915728511147)) (node (lf 8781650092566125297862) (lf 9150539929242110165056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 1130522264061280282) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1116992772206690358) (lf 765694407004733462) (lf 1812127763)) (node (lf 34638307680279) (lf 100061598367796) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865737) (lf 15435874394) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902398014) (lf 1130517867491098672) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 51129237069837) (lf 15436177510) (lf 972878685588357156) (lf 51129237069837)) (node (lf 175926223028272) (lf 1008906378532044854) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714764496) (lf 125352782151780) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326251) (lf 138003608305758) (lf 3326251) (lf 3326251))) (node (node (lf 15235113123) (lf 1116978477548339228) (lf 7305793455477668479024) (lf 15235113123)) (node (lf 44535120453641) (lf 105561572507706) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084363) (lf 1130514566540247052) (lf 61030211084363) (lf 61030211084363)) (node (lf 3277145) (lf 8191147077034557440008) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548871) (lf 3539291) (lf 909828288926007304) (lf 548871)) (node (lf 6778429477) (lf 7822239228152575868956) (lf 972874283515314224) (lf 6778429477)) (node (lf 57729796874309) (lf 1035937872303685690) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076801067) (lf 1130525561656688652) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 352267) (lf 1026906483658555403) (lf 7453232280287582666764) (lf 352267)) (node (lf 130303739125901) (lf 94566456131628) (lf 972888577166475338) (lf 130303739125901)) (node (lf 12396644407632502259728) (lf 105560230543424) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991349) (lf 1130494776941264932) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 105562444922938) (lf 855785094336987158) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 109955995090996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 126458870415456) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 1130534360165761072) (lf 3227907) (lf 3227907))) (node (node (lf 10537361557) (lf 16643981323) (lf 855774096133701668) (lf 10537361557)) (node (lf 12953575609) (lf 100064014319670) (lf 12953575609) (lf 12953575609)) (node (lf 15504023779) (lf 137999850315814) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 5534653800828964536328) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3424615) (lf 8191237149027105013768) (lf 1204363)) (node (lf 819750800901554310) (lf 7379562406379015110684) (lf 972886383511928902) (lf 819750800901554310)) (node (lf 119310502125705) (lf 1117009263874179130) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 138001058529300) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523466) (lf 1008900880973791243) (lf 891789699013197836) (lf 774704907479523466)) (node (lf 7449485359) (lf 8412580083304722071596) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1116998269160849472) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 1103500666968145956) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 7114014731) (lf 8781623039076013375510) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 105561572507700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 1035944469373599828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 138004682702958) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 9329164378) (lf 8191147093527231856678) (lf 6375596055)) (node (lf 13624729795) (lf 116560447045686) (lf 13624729795) (lf 13624729795)) (node (lf 107598678058756990325784612) (lf 1130494775062216712) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 5682272789415183171592) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 8781623031379431981064) (lf 4630814725)) (node (lf 1333122667527831560) (lf 10469851164) (lf 7305793463174249873470) (lf 1333122667527831560)) (node (lf 12175328519692063694858) (lf 1117019159478976570) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 130857723101360) (lf 134702523662358) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1433735) (lf 125351036878859) (lf 792714905257377812) (lf 1433735)) (node (lf 16040583343) (lf 136350985551916) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 1026930672914874440) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905573990584) (lf 1130517866820010022) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12416376969) (lf 1026926277485690944) (lf 909828290133966874) (lf 12416376969)) (node (lf 105565801250972) (lf 116554273030196) (lf 105565801250972) (lf 105565801250972)) (node (lf 53332690034767) (lf 1117009264277127252) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 1130514570432561222) (lf 3162391) (lf 3162391))) (node (node (lf 1843359) (lf 1117019160754192486) (lf 7453376409769309945894) (lf 1843359)) (node (lf 125908377182341) (lf 1035927976699183158) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 1130522262853320712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 693629116385280008) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 3506557) (lf 7969660049559096819724) (lf 581639)) (node (lf 59926672416811) (lf 9150611967044938924060) (lf 7969930296323065118788) (lf 59926672416811)) (node (lf 7449862223) (lf 123158187999296) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 1130496975293464602) (lf 2056437) (lf 2056437))) (node (node (lf 14026940557) (lf 12214951990) (lf 999880488116797460) (lf 14026940557)) (node (lf 3959857203) (lf 9150611975841031946284) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557378146326) (lf 1117002666804592712) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2007229) (lf 1130517867088445482) (lf 2007229) (lf 2007229))) (node (node (lf 85231410240267290920763402) (lf 109960223506504) (lf 6494019616045590200356) (lf 85231410240267290920763402)) (node (lf 106115691372719) (lf 1117018059967332404) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457348696) (lf 1026943867457142880) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162407) (lf 1130534361910591562) (lf 3162407) (lf 3162407))) (node (node (lf 6644097059) (lf 8486276978811053899804) (lf 8191210146121038413866) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 100064014712886) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 1103475376589717516) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 8191102041038283653128) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 101164197412872) (lf 548883)) (node (lf 94569074278532) (lf 819740901202378780) (lf 936853188446388286) (lf 94569074278532)) (node (lf 57729259970569) (lf 14227767354) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261609002) (lf 1130534357749841932) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1400971) (lf 85770967695388) (lf 7305676342096147333132) (lf 1400971)) (node (lf 130304007577741) (lf 8486322023603420708908) (lf 999913473465630800) (lf 130304007577741)) (node (lf 15101206729) (lf 8486511185782886891584) (lf 15101206729) (lf 15101206729)) (node (lf 2040053) (lf 134702523777060) (lf 2040053) (lf 2040053))) (node (node (lf 12013756563) (lf 1105978) (lf 101165136936982) (lf 12013756563)) (node (lf 105015777091751) (lf 126450682773556) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930377) (lf 126459138850916) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293443) (lf 134703463465030) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 1008922873824018516) (lf 972867686445547556) (lf 86322065875085)) (node (lf 12953526449) (lf 864791190053584950) (lf 12953526449) (lf 12953526449)) (node (lf 15504007331) (lf 138002266234954) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 8190984947447971807240) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3391851) (lf 7969885227341442498568) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8412580074508629049372) (lf 936859785516154954) (lf 8486322024707295297670)) (node (lf 119311039013001) (lf 126450683035706) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826438291535) (lf 1130514567077117972) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 253963) (lf 94567328989228) (lf 8781559983183671934988) (lf 253963)) (node (lf 4228243495) (lf 864785694911365164) (lf 4228243495) (lf 4228243495)) (node (lf 51132995625029) (lf 125357748158536) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 137999715991588) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 9060728890) (lf 7969732114849716273178) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 1026930672914726964) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 8486511196778003169364) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 1130517868430622782) (lf 3260685) (lf 3260685))) (node (node (lf 1564831) (lf 1117015860944044043) (lf 891813892429758502) (lf 1564831)) (node (lf 15235375299) (lf 126456051843126) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 134702523547656) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375425) (lf 7305586267904576503816) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 5534689831825006821388) (lf 13221568645)) (node (lf 58827831861283) (lf 8412670146501176623132) (lf 7969885257028256448574) (lf 58827831861283)) (node (lf 13624688778) (lf 136347898544186) (lf 13624688778) (lf 13624688778)) (node (lf 1007735) (lf 1130512368188047382) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 136348770959412) (lf 101165002719252) (lf 1695919)) (node (lf 4362477585) (lf 8412670155297269645356) (lf 4362477585) (lf 4362477585)) (node (lf 9003002017000365523092) (lf 109959619231816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007707) (lf 134701315325990) (lf 1007707) (lf 1007707))) (node (node (lf 1515669) (lf 1116998270033264704) (lf 7453340374375221149722) (lf 1515669)) (node (lf 69823350956091) (lf 1117009263874179124) (lf 69823350956091) (lf 69823350956091)) (node (lf 8523604059) (lf 1117015860944044122) (lf 8523604059) (lf 8523604059)) (node (lf 3293463) (lf 1130525565549002822) (lf 3293463) (lf 3293463))) (node (node (lf 12953297041) (lf 136347495776267) (lf 891803992664358950) (lf 12953297041)) (node (lf 8412670170696942895236) (lf 8412724203990356328502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118569510) (lf 137997836943368) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342663) (lf 828752500516749320) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1630343) (lf 3408255) (lf 6272568601973985820684) (lf 1630343)) (node (lf 59926672416805) (lf 1116978477951549468) (lf 999906876395864132) (lf 59926672416805)) (node (lf 16040730831) (lf 136352327729216) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 1130507970409906202) (lf 2056439) (lf 2056439))) (node (node (lf 1450129) (lf 1026920777309929483) (lf 8191048005539336503318) (lf 1450129)) (node (lf 12282388627) (lf 1116987273641803820) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 125358553464916) (lf 5973385289) (lf 5973385289)) (node (lf 1126034063100707004) (lf 138000118644778) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 87421711769747) (lf 737291) (lf 828759099465662500) (lf 87421711769747)) (node (lf 105565935550622) (lf 8456585268) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101321437) (lf 1035951068054077536) (lf 15101321437) (lf 15101321437)) (node (lf 3309863) (lf 134704133898320) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 85765799706652) (lf 8781650071668893925418) (lf 11476967587)) (node (lf 1646665) (lf 954868679756480570) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 138001058463756) (lf 8121032807) (lf 8121032807)) (node (lf 3473749) (lf 7010528434717234380808) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 7674701293364533772296) (lf 1138821)) (node (lf 1368103) (lf 954848888547131420) (lf 1071961177267748926) (lf 1368103)) (node (lf 57730333745161) (lf 15435874362) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 1130488178797658132) (lf 1941613) (lf 1941613))) (node (node (lf 9887580933094851559428) (lf 819749693805658123) (lf 792710507210866700) (lf 9887580933094851559428)) (node (lf 8707709976289488486564) (lf 11543199788) (lf 1071978764487688286) (lf 8707709976289488486564)) (node (lf 1008921229322158224) (lf 8486529200181396406336) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523817079) (lf 1130507971080994852) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004465171) (lf 9060433978) (lf 855766399552307222) (lf 29139004465171)) (node (lf 105015642841255) (lf 900825483422728244) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454554312) (lf 15435907174) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3416479) (lf 138002669437008) (lf 3416479) (lf 3416479))) (node (node (lf 12684861581) (lf 116556688949259) (lf 7010528451209908797478) (lf 12684861581)) (node (lf 5033730115) (lf 864791191127326774) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520133) (lf 1130480481410842632) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424567) (lf 6493920521460625080328) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3195245) (lf 7969903241739952013320) (lf 1409359877)) (node (lf 3288653833) (lf 109961632350236) (lf 999913478834339920) (lf 3288653833)) (node (lf 972888033719779464) (lf 1026943867054456890) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911023) (lf 134700107366420) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 3892740107) (lf 1071933684510949388) (lf 1187975)) (node (lf 11879702695) (lf 8486403088396713525292) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 13422805064) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466164312) (lf 1130500274633703462) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 100615985488019) (lf 900825487919087680) (lf 8191102050933888303130) (lf 100615985488019)) (node (lf 32439015923739) (lf 14227767348) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321693) (lf 8486529211176512684116) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 138001460822078) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 125351439925259) (lf 999900283486847014) (lf 14966579355)) (node (lf 11953868501719538221060) (lf 954863182601158710) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9003074083391570215076) (lf 1130511267736879112) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506497) (lf 675614717875765256) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 6272559594774731063308) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1026906483659063324) (lf 936853183077679166) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 8265042170506912530496) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 1103500666028621846) (lf 1007715) (lf 1007715))) (node (node (lf 3288473613) (lf 100064618299446) (lf 7969885233938512265236) (lf 3288473613)) (node (lf 12953460911) (lf 1035922479141044268) (lf 12953460911) (lf 12953460911)) (node (lf 5973270551) (lf 9150593976835685220424) (lf 5973270551) (lf 5973270551)) (node (lf 958573) (lf 1130500274902138922) (lf 958573) (lf 958573))) (node (node (lf 14564139157) (lf 13422911560) (lf 8191327230915257237530) (lf 14564139157)) (node (lf 34638576148527) (lf 7114276916) (lf 34638576148527) (lf 34638576148527)) (node (lf 15034212510) (lf 1117018059967332442) (lf 15034212510) (lf 15034212510)) (node (lf 3244315) (lf 1103512763877933126) (lf 3244315) (lf 3244315))) (node (node (lf 1843345) (lf 9329164394) (lf 972868785957175334) (lf 1843345)) (node (lf 6912811079) (lf 1008906380545622070) (lf 6912811079) (lf 6912811079)) (node (lf 131407143297191) (lf 1130484879725854732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 738665112659066888) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 828747003226963980) (lf 9740205138888510980100)) (node (lf 11068532859376786292748) (lf 900814488306352172) (lf 936857581124190278) (lf 11068532859376786292748)) (node (lf 14966972615) (lf 8412670166292385923136) (lf 14966972615) (lf 14966972615)) (node (lf 2056419) (lf 1103496268250480666) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 100064618692662) (lf 7305658333195195957270) (lf 1543675923)) (node (lf 1387172460461588500) (lf 900819985864507444) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8120901705) (lf 14228111444) (lf 8120901705) (lf 8120901705)) (node (lf 69826438225983) (lf 1130507971886301232) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86871821664394) (lf 15301640203) (lf 882806693040783396) (lf 86871821664394)) (node (lf 1581121) (lf 12214288438) (lf 1581121) (lf 1581121)) (node (lf 15101305049) (lf 9150621013826612281444) (lf 15101305049) (lf 15101305049)) (node (lf 3244331) (lf 134704670769240) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 1008892084880834588) (lf 7305766433879904206896) (lf 12013854883)) (node (lf 40136939708425) (lf 1035933474257109050) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258185) (lf 1103490769752735756) (lf 7047258185) (lf 7047258185)) (node (lf 3408215) (lf 7010555456314998652936) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 8781505937789120135176) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1035913683047759900) (lf 999906881764573252) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 116554273030202) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639370194860933164) (lf 1103475377126588436) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 95118293049477) (lf 900814492534374444) (lf 972878683977744396) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 1035922479140782124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 745555) (lf 9150620994035402981440) (lf 745555) (lf 745555)) (node (lf 8523800679) (lf 1103492970386636836) (lf 8523800679) (lf 8523800679))) (node (node (lf 10537312403) (lf 125353654517818) (lf 909809595080851478) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 1026926274868150324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 1032298) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 138003608961118) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 126453166162010) (lf 828759099599880230) (lf 2080595991)) (node (lf 13356277955) (lf 7822320307239519846454) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1130488177992351752) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 7674512142180183867400) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 8191291192222633558024) (lf 2483134469)) (node (lf 7046832165) (lf 10469720092) (lf 118759604682840) (lf 7046832165)) (node (lf 58829979639883) (lf 123153758814266) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040730801) (lf 1130493676490096662) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302667) (lf 425995) (lf 6494001592850987663380) (lf 1302667)) (node (lf 12819226795) (lf 123156845821996) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 954873079279550536) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905708437720) (lf 1103489671985922086) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14563860629) (lf 954868683179196480) (lf 8191120065332397817882) (lf 14563860629)) (node (lf 11585104749883086422042) (lf 15435874356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832803997) (lf 9150621005030519259220) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 1103500669115629636) (lf 3326223) (lf 3326223))) (node (node (lf 1302685) (lf 125353654730852) (lf 7969849215037097885734) (lf 1302685)) (node (lf 125908377182403) (lf 954863183674900534) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616135) (lf 1130514566271811592) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227973) (lf 7010456377123196321800) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3391869) (lf 7231790286609372577804) (lf 1105927)) (node (lf 95668988559498) (lf 8486511165991677591580) (lf 1071961172301643838) (lf 95668988559498)) (node (lf 6375989323) (lf 9150485886046581620800) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1130534358420930582) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 864791188308672523) (lf 909808495569223700) (lf 5436219409)) (node (lf 12953460881) (lf 8486511174787770613804) (lf 12953460881) (lf 12953460881)) (node (lf 6375923735) (lf 1026930674659786824) (lf 6375923735) (lf 6375923735)) (node (lf 2056413) (lf 1103489672254357546) (lf 2056413) (lf 2056413))) (node (node (lf 14564139145) (lf 1026930675263766600) (lf 6494001601647080685604) (lf 14564139145)) (node (lf 96111964126363120197550110) (lf 1035951066443415604) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 136347495776346) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 1130522267282505802) (lf 3391773) (lf 3391773))) (node (node (lf 2617548835) (lf 774704901707366428) (lf 855785095679164458) (lf 2617548835)) (node (lf 127007083520195) (lf 1035927976967716918) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 1130488178260787212) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342667) (lf 7010510420318724866056) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900799099506311300) (lf 85765799510027) (lf 8781343810401557757964) (lf 900799099506311300)) (node (lf 97318390292621) (lf 1026915279751774252) (lf 999907975907491910) (lf 97318390292621)) (node (lf 1712209) (lf 954868682575216704) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 1130525562596212762) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 1116992772475125814) (lf 7010555464011580047382) (lf 3422773267)) (node (lf 30239992635415) (lf 1026920777309929524) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 868442) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544365527102) (lf 1103500667773452336) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1279072873654468628) (lf 868363) (lf 999900283352629284) (lf 1279072873654468628)) (node (lf 21475369008) (lf 1026920777309962294) (lf 21475369008) (lf 21475369008)) (node (lf 1859683) (lf 1117019159881777254) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 1130534363252768862) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 85770363109404) (lf 7969885249331675054128) (lf 1351717)) (node (lf 57730333745223) (lf 13422362682) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030211084331) (lf 1103496267310956556) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359067) (lf 792708308187611144) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p39232 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5646d353f581ea03f49fa53fd89be157476653fb81be02ca9fcc2f1263e0cea9fbc86d0f393d562e085c71ea94fd69ba8e64a7e703341ba53f1812211329f7c68d05e24fb699d86b8814b022c05253eb8dba19126f1c2631bc54fa633d866f035e4ddc1918374a7cf3b142e38f46a7cb216c39553e39cca39d42e392f51ce54ad633186db256a21029f0c71f0df94f7e343871f26794dbe331936f102d4f7607393db80a602829ecc1411b551da63b493d790b61dd29eac0b3012e4f4e39a88590e514f46045804901414f3e37086df0092012c0cd53c188d24f029e6c46108ca3d1a38ac7cf01661c5439f53cb8e7202ca9e4c0b307ba1ce49e3c8490f914f1603280671d854f0e0ee825ea783022c22653bfa68e0afc9dec02d04bd4eee230846527733bec97a8ef8a73b18241cd8521089137be97a8f4e8e231c449c49369273a37bc76d53b788b6119c77392c31dd94e8e07e93989bdf4e8c9b88711273a4e2416181af06e20dd418d8def1c9201b49db819f00c6035c1328377055a021c9dc93bb01a2114c1684f1189be3c429ddc6dd01e2191a9dcc091115e182478953b79cda4eae0e5937ca7473bd49cec2c326ed1c46161806d273a07b49d181af0e214e669cc80b2a7531d2c4248738a7331c3439d47858f0a36c2388c2c301c64e740f6805301164e64036937106e20dd4068837706364e3c9d48261275a08a49db8ef508a601b433b866f0bb611ac1f0807f1c92018c388478584863c8a388c2a727560b46059873d05a21c443c253b79c92067c73653b5a586191a9d9d3b11cfe069c71d53b1833e068c72c53af8c1239429d6c085010e399a9d5c0df01b6370a9d4c1ed00a6083a9cec1af27394d7e045819526bd4e7e42c8746a73b0b0c1ba830f273e01249ce53a781664d869b08720a74b0b0c03693a3861e089a9d0c8390eb14e7e37086dd0586022c9cc829706e2038c0e580a0a73b3a4c9cdcef5047a36c29ccc1f504bd4e5e1c2830f06d94e563b6870d8e1a1d3409753938116028a9c8c19f025d4e3e0c4937c8ecf21643b3538da7024e229c5c85b0ea94e2637086dd05360a7c04782bf270f07bc12f538588e615723e2c8590f894e0e3aa870590b61cda003c1690eaa1d64382870d0e6e1f6c059800708854e060d782b926ff0e241b85371a6e23c9a9bec08d02e54dee33d866f00d601b41919358a6e34dc49bb537981720b829bbc1af070e0dc29bac1b5268d4dc615c8f0705864dc476a53738e9a20e43b6537182b208dc6e9536f90da21029b4c08f26d11dbe388876ea6db05646e9482f90c220ba9b5c76f01661c4439e5369857e096a10ad2c31efd0846108801b04294d9e188838706d94d8e0469362a6cb15747bf5363821605da9b0c8590e694d7e02880a0a6bb118c22f935b9eb24bd47b35359818a031c1ba5357a6a63aca9aac0b901760dd29a9c1ed044d4d4634b86fb269f4ab435b534d80de0e7c1f4534b803a4d26018820ea58b013c962471f90d61c7c42ec85d0db54d1e0468176a55f11dc2ae436f8d2e4aba1b6c36f01960db29a2c2c70c721e6e06683708e3b1c743cd471786761e743cf871f0e2e1e1c425879505e21ae411a8306a63f4c7c3ce534383ee07e43415341843643e235fc68f0a121afa38dc71b10a94cfe34986eea67b1a5c9915313a6261e7299dc84d0f1321843c44719909e1c643d983788e031c043f08482a67303c40ed53378d4a0f5c271533588fe191a999c6ad26631a3c19686c2a65f07cc019532d8e3e1eba995c6a30df94ca638f87af06f54c9e3d7879390da1e4a992c515261d4c8e36586fc8f171e2c1bd87190f654c86435931f90da1e1a98ec2f325c71b6c971878aa63711fc32146bb8d0e1aea93ec4f307ae49f2422c2e504360c1a3ffc8450cc51fb642887ec8ebb1ffc436875ca633201440a87a4a62f21b43ff53158ffe4c4e436884aa62303bc170530f8d1e1afa986c4e30fd21fd643687f4a6171d84984c8510f154c1e16f82d701a14c1615e8258a6071594980c84f10a2204297fc6910b621ba426452fd8d460d4c18352fb8d1613bc24d84b6a5f3006401783caa5ef11dc96b52f5812211c41d38450a5e733d42fa8ceea5e34bc481e83fb205d4bc6976904107fe40b2977c1bb0aa94bb620883f920654bae03783e4a5d31f2c973c8390e994b9606180c90065206e36d881b25c7214443141f383e207cc34152e180de11c41f252df80de1afc35583eca5bb190c32582bb25b711ec06852d9821212a285cd0e32172135c86c52d783621552362c6ab0d894b56017812aa5a74b0c96352d1816e03140ed46c78a1e1b1a967c68f0d8d4b3606581daa59701a4075807ea59315e437752c79b7e14846e5444b81220e84225455788d601bc20e839f07cd154e2ab80cd0aa54b1603480ed085601fa961c1b1258315d495fc46d0ab14af6034846b084a0f9a225c46908954aee235842507c94ae636d837910be21843d852b7868a1bba95ac86d10b94ace34386b90b4a4ac6426881990c22062248c48909220342957c6b90df64ab642592ab90da21aa954c6870bf213fc35e52a78d0e1a7435d52a5894a129c01952a38d0e1aec32a82f0a5431b44175834b06714a7e29786cf0a8a127c292529d89ea13dc62b529b89ea13dc5d05299992613cc62f42458436091235bc6870d6d) (ReplayFast.packedGroup 6 0x6943b6874710b21c84a0c8e6901de0adc170942b00ee03546ef828b1cc60904740542b882e3a02a07c30f27022a429b0c08b01ca0a2c9ed4e27a70239a2709d4490f652c060fa82bd04bd2a4673282371cd1274e2af85528e1f1dec009880b0e1d23e672c86f71cbd23de15b822691eb1ae438bc6db109a218442f435b86b6274c38b943711ee50d4a1e86e10dba23d470b936303564d1c9c78e13005a375c1808e271c3a0e3c11382bd1c4623e471048f5a86e1c5c1ac89d7286a50f4a2588f491f30a6c1328a9091eb50dc38b835913a650d4a1e8e6d0dbe199c33c81cb14da05745b784cb023635121adc9d3286e1c5ca1a943d11ea2f9c47c8bc911f60d6c1ae8b01039607140ec817317a6385c2a480371cfe1564961845308ee39e473980dd07fa36160598be5a6c201da580cb010e2e2f9c47d8bc9286a50f46cf81ab02e6074c5e985490aa6372a580c8fb13a61c5ca1a943d0dbe199c33c81cb038a056c50781730996385c580811b177d274e4e9808d2855274e38b9435287a0d2437089d3029e0e424e9c717286a50f40a68d9f027638ec08a943711ee39b41978be491ef274c1ac88f697cb3614a1b940f17ce2c045f282e705e61e443dd88571aaa090411d8e631b1a3992a07cd85286e1c5c1758359060a0c045b78d811cca0bcc6c687911cc61eec120940ea86f50dc38b9435287a513473f81d90aa55136618854f189950de4949437035605caa1bc717286a072ca1e53f9829e39b238dc71b0fe1363615b9352984b4c042b3479d847a398a38bc7171b1a39bc494943727f205cc36f86670cf21e7479984cb184a13b40e68c3a8f3b3c2c6188c4d0f3a30ec2a485531e691e76588868d0a2614441988c4b181217e43ce53f998624fe4626543798623134082934727f306dc2a78f349b1b0db4a2681b506ea0b0c15c8d8d28a63aec77a82311d25363638b8b8306da51340da837505720b1c16186770cde0a9c10d8b978bba31123cecc31189a0cbc3ce8c4a90d70e141b6479d9aaa212c436886b0a9e4cf238bcd8d286e1c5c3ce8387172d1e7638b8b010e2e1b24173833b0f3a1e9c43687bb0f0e212c43b93f928ae2f929fcc68d17ce199c33b86dd0d2e1ae417885f503fe4fe2a2bcbe70cce19bc36486c30a2650cc5e94d8d8e2e2c046c687170cce19dc36486dd05ce0cec3ce886d0f0e0bc40ff820727f316cc5ed4d558d2e1ae238bd4370d920bac6aa81ff0e2e0db46c693f916451c5e6aa87171e16514e7368ca5835e4e049ba938f005a00649c4820e8e2f514c1c2871706ea0b1c9f54717a8a632940da81bd1cfe1a8c3648716a8a7515c7374717865e514c38b9454a8af0234a2542a7854e3adaa27c86f100321844004d55994a0bac364944f0d1a0cec3ce87a710da1eec3c3887705e2081c364932b0cce19dc36e85b30a9e3552a27cca50d925154995944f10dd51562a78b56a89f21843cf94228e2f1a1c1758716994b0bac3648ca51b021a1c34e871716dd32961758b6f0d1a50dc65286c906761e744368787065e3c2c73681b506ea0b0c15c8b6f1d763bd411882f0a86f199c33b86c90dba0ddc1b68d8d289e0bac19d879d10da1e1ca1b8b6f05e207fc10385b31af950de36482eb06761e844288797286e4bf411c8f36a8a736042a78d5ea8a31a7435c830704720de2a27c37706da36343648b0105ce0cec3ce886d0f0e1ebc1788379047e3cda994d3290f3951361c38e6ca89706ac0e58172a893214442754478e7a02caa22ce6f26c6392aa21ce4928834d8c73647eb90c21faaa1cc68d05ce0bcaa1ac377287250d4626543f95422bc41a78aaaa87b50e45fc4a9195222a82a1dce651cde19ec3378e3b064e0c04a1c8b8295232bc41ac8a90a87350e41a58359194950e65f3834f172d50dea11932d86f24cb43ce543586a62e0aa19c6a10a9a1bf2a18c2e705e150be79684611e7150b6046825d04b600b40659346a85706ac0828176a85309241c7938f1bc637ac1348e8ca84f06ac9c754258bce4aca9b1c1b326c5063e046818e9c57023401a80371be638ac0c7c105031e05d2a11c2eb06b20cea9afc0e326bd4ece436886b26791d063a0885b0e454d9e73386091ce93c461658f110e224d9c75d82391e453c469b3867b0cde0b1c0d783751e220c8c75d8237028236c2963d2c71b3d3c4616381af06ea4d9c9bd936906363c4431c822908a611bc23d802d26ea4eb49d9837506360dc41bb8e4900c63b6c78b82a301be0b42788c2cb0bae50847248f111e3d508636e92c30c95507e23780d0a83b3bb426f8ee2a80b118c22f9404862306e41888374a83708f4743541984863a029b3d367058e4dda386c68d0e19505e197832d06d95056228941388d2191a386c2e727f118be386862e8edb04bc07e80f71c2d18be032873b0eda02cc317821ea82302cc3828774a81f215c35c536785964faa6f1d3671bc637a2a06c6dd2669502e77292f51dc5500e0f185c7043d50060978e42a7eb036c06b8d96a77f08c411b8da2a6cf09b41328e8a8e4b212439247099b7e4bd46dd42a7a6ce1c4438494010dba3904a0182a68e13020404280871cca3ad40da93be854f1c4472093f500c64dc4a0382a701661ce4384874b070e0db417c812ea8131824762540788c21194a02cec525ea3b0aa01c1a7276a3b32a00c0db27ff)) (q (ReplayFast.packedGroup 6 0x5b42908f6725ea137c7ac41e980c206ac168871128b652f4a4693ad033a07a427085ff0c12181c6c180b30e7221243e493b7060a52a473a81ad25ea38ec26f8e72a76f360c37b86290362393606680bf00c23d8497a84511e9e0e4c1d0948a9b07119c6c14305866a30d40d582d128b64eb40ce80610d9202cc39b87390e76216c42488390eaa1f243d4836505f24edc0d6830501fa059c299849f05f90c161688e4d1ca10bf618282fd25694ede06680bf089a363a270d3ad033a1b247338d89276e06b40d880b31c863bb439b873b10b620e43aa880903d6137ca0541eb8dee03f429086050bfa05b40b48551066614dc27084db256907a69d6874703d206b40d88e431dda1bdc26f8d610a42502a0f4c19d017202fc19a8c4d0de61bdc0f481eb0eea216c39b80b31b0711940d88dee84cf4bd47b041eb859a09520f4cc310d92118428e852301661cdc42d87550eea095c12a800d03d607a4130826504ce059c95a8179014e360aa46d45b275a0674a42c1b11cde3ce476e8f35035a52ec72580b30e6e216c3eb948529194f369e68f5908ba3d9aa61cf350376392aa60c735016552fe9e08f2ca97b526c1528edc85a306b416854bb88be118c79694b9a5ea3caaa5bd4b705620acc75e54b79daa0abc79c4def9bde3d82a45d48b1e8152d62908efaa96717741f554af9dba3b9437b85211ab9521629083038c12111a17dc30305f64ad2749c6091861280619a86090a4230c2168c2d1140239025cdc0db01ba391431f8e54940308ec72e42d18cf619bc09682d1290a52bc1a48327035608ec7408233046e0c040d894ad01964f6c19a8e8d1d260e3c6458b9b02ca152450081c317213a4e76d94551d254f6e9ed8b7aa963182476e5485a90a52be168812d019608ec9f48f36908721844218662a90b0b44096867b0cde0d241939485036252b611d8f7ca957157c24354a9836239faa42c301290a153c5da53db8a9e2e1a168c12d0356032c33d866f1cca4fa40d883271d7a3b341688bfd0a423b1497a84df1d852ff6a42834b06a630d2168c1b11d9a5014065812d27d23af433d866f064e06ac7328085033a033405f806117fa3ad412f825b006209842288ec50a42322c16d8eb701b60a941684c8b971e322c1ac8bf097fb06c476680cb025a4fa475e81ab1cca0cd49ed8bfd0a9e2fc29edc0cb025a4fa475e82ab03623b34a0281c127b63adca53c38f1d754f6e0d58e65010a067405c80bf00c2036c168826104ca098c6f293db1d0d52961cf84c50795528e11b94a184763c12759cef128aa3acaa4fc6391e0d527606680bf0899526e15582a31ded526606680cb08ba11847a78f7f292f175c31c54958c123d820c7c035006e37940c78e1ca92711347a3549185663bc2a47d45b26a63a2aa46cf2d25ea137c7955353819603149a9535785f2032c06293569c9b033406580c5017e018497a84511c9e00c41c983a1045e39342dd948b87ee0f72a44c5bb0451521e233935ca90b2f341a78b7aa90711347b05481a8aa3bbaa3fc8390f5151f611d8f36a8f70ddc13082e0a8f350d45fc4705802602cc3828702a8ef1cf4128947590161dea746ce8d1dae4e1e0479386a8e70aec31c5471a8e23a0aa2ac1ef28a951c619a8ef0a8df114477d47bf90921efaa36c1ef053551ae15a8eb48f9f1eb43e75469811609fc12d54678f56202c3ad53d3a7a602caa32c053050a518e0f7820ea8c31cdc0595383866a02cc9c18166a8bf0aec321545d9dae0cd477b545b811e2c02a2cce1306fd515e07282e0a8ab023c13d825ca8a70b1432253a583da4e92a26c06101aa025403b944b8e4a1cb2a1fc0fd025d50f619a8250a87714bc24f85450a4d2db60778b6ca85301b46c6532d836a355615c837096db06ac9a38021005a4d8c046867b0cde4e045b683268dfb021c128417386b61d1c0b986fd28524d8c04686e10cf619bc36e81ab268e4e3c010938d064e2c0414d80ef16db0adc0688a8304512c463438d54950718d433b866f0dba2db237ec1730e8e02340d59347271e00b458841738e8e4d8c37e932d285a02341ad867b0cde06ac0b9938f1d26072c0e4943b064e3a5ca1f8de315063a32a1dd381061e3a3411b8e86a65b1d1c1ad932d041e50a69b1867b0cde00b40f69375064d4e6e166837ea65b023400c81ab02ed2db62ed846b0c852a0e15b82e08dfb1d1c04681ff0dfa06ac9a3938f005a2c445b7820315e1213e1a783788dfb090437e86871aaa213c42887b3047a07fc3a39363011a0d6c03881ab27364d1c9c7802d162250b4541820306fe2c8ca14838f1dad2a0e3a3808d03fe06ac9c79347005a2c44038835b26c64e6c3648a8315424cb41948aaa8dfb08f40ff874726c602341ad80710d9206ac9a3938f005a4e6c37e820316222bc45508aef265a0cac5554b118dc21b7414f829d0f3f0ad412f46fd86b61b245b78b6d162251541958b2306fe0d3c3d887b910c21eec3cf88770676195437e539b8cf619bc190938127354cb61a7932ca86f19dc33386dd0b654cb6173870d067608f4996542b90de503e430879e8ef320e43bc53f9836a0b0c1b847338fce1eb43994e1780de11ac1cf83e48e631dec40587308edb039414582e08e8f1d1c9fc8e168e8f0d6c17c81151cda0ca40a1815902ba38ec6cf8e7d00c600dca078e6f2876) (q (ReplayFast.packedGroup 6 0x3d2a1afc1b1035e06b40f480dd01aa0b44a2d8b9b06be5234a6c8335186230d4a6d86090dee52fca6b8e58a9b73dfc26f8e5ea9b351c479a435f973606c40d681af03d2037406a80db05a2516ca498ddb296a0cd4a6b94bf0a420d7c78154d789be531e70393c11ed9530e70793c11ee552fe7b38f610dee531a1afc2d128b607a406a80dd0362524c0d794b5066a06b46ed80fd173602ac0d593ad01960e6c2908f7f1c0e18241af8eab26c207043b654b59e6a3cbc6f98521297d376ea668ddb27823952a49ceed1bd23b9c29093c11dc92e6e0d881ad03d2037406d8b9b290a18fc26f8f02a90b137c7b6470f8c7e37ac78193c12969138676b863f1dcd0d7e030803903c21c3c12b41e985a206ac06680cb06be07a473992f5292e52ea0f4c35f03d206ac168945b275a067406680cb00c213840d681af0362530ca4280b30e6e1cec42d88390eaa1dd43eb880929ae525ca6b92f529b25354a4980fd02da0cd41818f2ca9ab397ca6a8f38a9b31b246c48edd2816390c7768ef10dee07ac6b054d79c9e3b8c79594d581fa0cd40b654d382d205ac07e83351c95534619a8c10a99f001403b54939c9639449a98448a91f1bdca4a473f8e7e02ca270c35f03d206ac168945b275a067406680cb018a02fc03081ad035e06c472694c30fca521419a80b30e6e1cec42d88390eaa1dd43eb87a92926138497a94c9299a523c07e8166a91f0cd4364853326ba3d846c7851f0dee3134a478364a99b39642908e50a9933dfc290935a89c3516c3f283351eb23d3c29086f71e8e0d9422882f909c1524e16880cb019a0d7c0d880bf292e3d3c2909492a987530c15582ad1e56525c79c54c3a8b63b747719497291152664248706a73b52249ce535da6a64d72a42c0cd01965214a438f4f2932099aa42d4970c7e3d3c22c8f4a9c9b3cac79a92f50a423cb23f2d40b0a423bb21afc1ab05a2516c9d6819d00c21f94726835f1d06399ca6482ad01653ca63048f2c86bf3ca41af81af28df51c4a37539d9dba0ab479c4f2986be39343f281ab05a2516c9d6819d00c204b40dc94c31dba3ce415680b30e6e216c3eb8f29273a3cb2794c1ab05a2516c9d68e4d033a01841af87e51e723b7415680b3019a032c06280bf08a252141d08f2891f34eb4a668c3502da03f447c54cd866a5232a65c6f706c9532672687e505a206ac06680cb018a02fca5d8451290a0e84738549d87fa01daa47c5ff0c0e0bf21afc2d128b6523c3f2949d297606ac168945b275a39340ce8061291202cc39b885b0eea0cd4a64825104c20d7aa64c7e505a20f5406580c503ba19dc33785db04510d7e3f2949d29760cd40d582d128b64eb4726819d00c25224059873b10721ea41ea81e90172032c06286770cde176c11682e105f20ddc1af547b80c202cc39d88390f521ce442487c90e6e216c3ba83f7072a0f742dd8229045a077417c825128f60d7aa63cc350a42531626f8e50a9770b44a2d81ab293f05cca48d3671d0511263048448a91f06b40d8948d9c86522e26f8eeca9130aaca4854858e7221243e48393006201841fb948907b9520e17c82269c9b1f94232846303623dfa3f2c1e9019a02fc31f87e508ba115c2268f5a8fcb07a406680cb0c7e18e42dd82d10356516c9d6819d017e0184a4187e51dde3dc415583fd01661ce442487c9089a0f741cd8f648fcb520c06680cb0c7216ec0d582d128b602fc03084030fca39341ee84df07260e6c22881ad1ca139369d6819d0f92212439c80b3055606b426f8e428fcb018405f80cd033a0b44a2d81ab275a032c31c85bb2906100c3f281e90c7e06c47768f6d0556121c059855f0e7e1f3c03083dd0736154c72647e58fca1f9c42487ad0f921cfc1ee80b307260e6c15584511dc9520ea3781af035a51c626f8e4aa8df06c40d78f3493a7274c24353b7a72e3c7a3cec7250fc907a616880cd019607a43ce8ef7037206f43888e451e06525c26f8ef88f3b0b440f480cd019602fc3ce93bb1e0e525c77c845d089a3bea3cec2d128b607a476b82ab035639a49d6819d019a032c03080b30e6e216c3aa87750fae1e7477c92f51df64d4ca4b8f0726bb1824222535385560cd4007801102da110412b479d83560b44a2d93ad03d23b5c155819d00c202cc39c88490f92033405f8f0508061e741ee8393073651ba3cec0cd019616ec2df949e89c300c411341e985a2033406581e90c72175c27081ad03621e749a9824326af3df426f8e5ca6a706ac168945b275a0a940ce806101661cdc42d8755019a39cc7a78ee31c9e0cd407e816d0a42360e9f88f468f3b033405f879d1e9e117ca49479d819a02fc231845d290513860d881e905a2033406586390bae06b40d783619c960c1679584df1e6907a60d582d128b64eb40ce80610e2252f4a4281e905a2516c38894bd060a0d842308d8286c306c4168871128b652f40f4830503564eb40ce806101661cec41c87a906c21bdca548eed066a0d7c17c9353047a3aaa1b0c1ab05a2516c9d68711297a067403080b30e7620e43d481e906c60be41b084e1047a523a270c1ab05a20cd49a9879c860b06ac168945b275a0674030947103623dfc9ae80b30e7620e43d4835f047a4d5a0f4c2d128b61c44a5e81ab275a0674030948d03d23a0ca3881ad0362397c7bf80fd26ba02cc39b885b0eaa) (ReplayFast.packedGroup 6 0xc440d18085066a0aaca8586f718925444a8780dd29e5543e37b948700c202cc39a873b10b220e43f087a92a1e0d92a88c46927e1543e048844d0dee19bc97a86770bca3124a4384692a1e171ca778ec6aa1f086c761550baa16035406e94c2aa173b54155866f25ea19dc2f2948700c202cc39d88390f52153ca85550d88d203cca73d4e708a1542e624821b06c9147e1c9844e86234ec428f831128b63b7428dd3810e210c4628f83110a360afc15a8ebd046e3bda28dc3110a360beaa7dc3851d75146e048851aa9e73b1c2e38f4a9e734dc479c43118a3e0bec97a8edd06220beca74c09129d10c46a0e8e4306223b6a28fc2fb0122147ca74c0cf089952fe06d80dd292737ac9e08efc989b1b74323451f85f64ec4626851f28b6521c04281a300c25224059873d101620ec77886f70c660bf62dd806d01220bf41144c4d812207a406980db01aa0374a49825f004603442348efd28d2380228fd3b105f6024428f851b1899363e01a8098989b1bdc9d89487010a068c1a494b700c202cc39e880b10761f9475a86078b8e18ca28fc0911de2146e12f82fd8062113a17dc52105f60bf479682c3057253aa17ec521297e3b9417d82a127623d9c6c7851b0a3e521c0d1808500c21b2419a86f7189a17fc30394e9056e3bec06d80b30e7620e43d483651e260bf40a194cca9d34ec42908f670dee52fc77283351d8a53a41809507299953a61a4867b0cde2e1c19394e582860c7aa5fd3b1290e02140d182fb0542018429082b51df6036c0608b011d8a3d9c15f8f2d0dee24bc2e08f64925f02cc39e880b107618ca17dd4e5276214847b3851b0a3e521c0d1808503d20184a748ee5055a52fc4978f2d06ea0be4a7980b30e6e1ce439d885b109220e43ba874b0f5253ec17d54f381b653ca497cee5066a1bdc499892f2a1303c406854bfa76214847b394e91dca0ab4a7294870346021403094bf0166036c77d93811e5a0cd437b846b1e8e2a0c7b285bf189152fe9d8852129d23b94a7281a303d2018439c88490e9653e4796837506e20be4a5f94fb1d8953e639e880b10763d9c15694870dee53e2a83c1431e2553e62358f471ece18cc2df8f64a9d31484a7442fb83d23b1417d8f2d297e0dc217dcec503c60ab46c781a3010a1b2419a86f704a2095c1b2861b0c0e0beaa72d3b1295952fe11b8f13070a3beaa56c6dd0c854ec638793b1297e18fc78182431ef94ec6a5f93b105760b14a8353b1a97e3db40f494e529f23bb4a5681a127623cd41ba93810636541e78194fd846e3b32a56c6390b7652fc7b081e92a0e3cd41ba94fd295a540e22a80610736540aa83c6390b76115406e808500c20aac05987370e72216c42487550eea1f249a99505295b3d3ca4b94ad1d995416030950387fa0f72a7cd4bf011e5382a72d4bf1ec23db406184791e9e53e479a94e11dda540ca7293b0aa0707a41b883fd297e3d8406e808500c253fc1518f032a030e1478f54ff88aa1c02a7ec2f91ec2115406e808500c21f243e5884910721ce43a680b305523b34a7dc31b287e5332a7cd4bf08f23d3c1fe80c308aa037404280610342538477682ab0e0302cc3808734a9c32c04a7054f784863cda6f5c0db01aa37aaa5fd4bf058a0aec06780c10a421134a75cefb29bf08dc76254bf8a4253aca6f93f1297e1484796938129eb1b7432554dfa97e148423c84751e8e537c26f94cc86bf0d7c77254f3a7023beaa5fc521297e53ae23793f10c7e3bec1218f64a9bb090c77754c9811e097c01186e10dba023c12d825f01a207bca6e54bfa99252fc155870f0a42068c04280611eb6037422c80b30e6a21643f094eb29e23d1ca4b8ec504763d92a78c45901ba53be1fe8545090d53ae04285211eb603740d1806108b202cc39a88590fc211e47a383fd29d553b60008076a9d73d6c22c8c1d0a921202a74c08f06bf2c041af54c9a99253a416394e31e6953a6a718f3526ee3c7aa73c02501a1532638794c90a423cb416393771e2553961888f1ea9c70cd4776808f16020b04a70c25f1d9a07bc1198eaaa9bf3cb416383111e255376073829ea9af023c160825f006211d422854c9866a52fe290870f29773b940478b0105820d7a794c46f0cee19bc0478b0105823b862f086388e1f024423a844c86bf097c76281ef05a308cc75041e9835607a406d80d501ba0b447348ddf1cf24f0431f94ba85a307a406e80db05a2033406581af03620d7c9f8870f1bb63b847948f351ec23dfc19a8e929e533b8438780cd27e206bca5f8c31186a532437b8f28a9931c3ca5f8c350196033416881e901b603741af8ddb035a397c7b984d50a9a3dec2bd8c2aa97f3b840d781ad066a392ca5f84d51e6552fe0d780cd03d203741af8ee1066a3cbca5f8f2a9dc3032c06682d103d2036c06e835f1bb61c3c0d881af035a516c0628edd1dc6390c7768ef11dce1bdc26a8eeb0846333c1f2839f1dc2103c7774ddba92e3be431f8f4a8e1f07a406a80dd019a4fc40d881ad1bb61c3c7b094c909aa3d7aa64c35f019a07a406e93f10e1e3d6ca5f8f468e1f0d7c0d880cb019a0b440f480db01aa037438794c928b61f940d78e4d066a06b433d866f0a4218247a794d71eea07140e38bf9187650d427a8321065a312aa6bc1e901ba06c47b680cd297f02e42118b9b8af6125a387d4970e1e)))) (q (q (ReplayFast.packedGroup 6 0x1cf4405883b0e7221243b580c90726003c008816d07d216ec10f83590c65361e39b885b0eea1d540d0808526b631349a9952683d7068422980850d92361c7668ec51daa1bdc6b085510ac607ac76555298e6a21643f084530905549e39b885b0fae114c17d808508864d6aa06c73510b21c84a064e1d85f63d3c7618f590dee30d419a8e1caa47068422980cf0186021423a84791e8e3b0c15780b30e6a1cdc42c885b0e521d543ba87d7088600149a98df99dc6181c12d8df929cb098404c4e9d834202149a98e1d9dc608cca2a8e9c91f30bec04280610cee19bc1ea845707fa38749db94b70bca23e479a8ebd1e72068ca9348f987aa38749db94b708ae0bec042816303d2018433d866f034202cc39b885b0eaa03bca91809108a2009401780d1056a23e4a728138aa471ce442487c90e6e216c3eb866f07aa19dc2f2845705f60214a9195052a52110c9f3552b9d6a181c6f2552988ae0bec33783d50cee1794a91873710b61f5c04284431ecd548e1cd83d91ec23d9c37b8d5c9c3b0ff422b83d505f6021403086770cde387479a8ebd0346548c79c94b70bca549e2e380b31aba549639a88590fc21534243552388ae0bec04284751e5a0e6ca8a95030b863cdaa8ac7c729c7216c3eb84429c7f37cc3038edc9c3b0ff422b808500c20684a7194b701661cd439c885910921c843e48e3f027601dc00280372a0a38e42e38e1ca9c300bc2274e3f810a068403080b30e6e216c3aa80cf01860bec0b188f929c2515426f8e3f04663902a71c1a108ae021403094e301660abc76684df09a63b2e72081451d95538e23a83fd08ae0f5423f82fb00e21cd439b873910b2216c42487e10eaa1f24a5d9505090e4d5c0a284391806333c2a694e2a6af4d5c2e18ecd09be3902a5dc1a105f60214007839b02da0cd4a5d42fb85f607a4a8a855caa430e4c1cd95171eb5547e9618f2eaa3b0c6c1ba551b81ca53eaa8cd2c327023cbaa8bc09108a14dee9bd80d0aa2b0bec23d846d2959544e60c8c1d2a1f18a460b550b806a025c395885b0fc6274aa80c46d08ee3d2aa7dc06d056e0342a79d2c31df953be96194e99c02181c77354cf9de2181c70753b78cee19bc9db54c788121202a4bc2c5292d530e33b866f057618e495785e0a97f51a42ae54b58c7e08ec7b8546988ee11ec7ac4f5f88020ff47af85711eb5503603094cea76f0aec77053b188da11ec7b95397812211cc2265335a8b64cd49aec1e90ab94cd62368ee713a70ff44e94f41856602140d0806101661ce442487c903d23b9475a8f41255e3b8a7a0c1e90b8e540c9608ee6989b3bc40478b011daa08cc7594b97924a3d1c77184551e523d2a492c3d508ba115c7728f291eb5147e15282af1d6d146e36e82c12992192a188c1e905fb11ec2ae42fba7620bec17e831104ae3cd428d8c4c84af147c04281a1066a095a28fc0d501ba531a12bc09104ae5034a8b8f6c84af4bd45cb8f7f1e9e1194156806101661cd442c87210e7221243e4892500da1cec41c87a90e6e216c3ba81e9056e54347b6851f2a0a16ec114822d03ba0be412b862906c9147e048851e924b3dfc7a7846500c23b342e394cf07b90c4617d82fd1dda02445808ecd124a0c425cbd2f51e9e0fdc1fe8f4108963db2492c091056a538217ed3b105f63dfc0f486770cde3d8417e80d301b6035406e8f031c0e3db49c0808b1e6a181c7768609066a24945cb82b701a211ac7a785db1efa16fc6224b979efe3b345cb85c11ef92e5e33b866f172d3c5e2e38c448c0f0ad4a3442fda7620bec7b082fd1e6a181c626cecd276e1c42303c2fb0a370c440f482b92a020dc217ed3b105f63dfc230808500c2068415980b30e6e216c3aa87750fae0bf4a2d935d1dd90bf69d882fb1efe118404281a100c20acc059873710b61dd476682fd1dda182419a81e304ad0bf617d8ecd27623dfc23080850342018415980b305fa0c4611b8f0285fb023c39a88590e520bec04282b528d2096c70382611b1d0bee9d882fb0622181c17e8c4d01aa037428d94b4989b0c449d882fb0c0e0bf479c82ad0122521c0d1808500c202cc39a88590fc231343888e4d29de545c7974c4da762521c04281a306220bec30382fd1e720ab403080b30e6a21643f081e9056e543462692f529de542a626cf2f272e3c5a17ec1a3010a0cd417e82b7297e024417e80cf08a200c415b82ab290e018405993350e761cf437b883910161ea441d83650c660be403685bb04550bf697a8c4d01aa0374a6186f705fa19dc33785db1891313615594e92a22313299ac6dd266a0244a8b8f72a9d3521c03080b30e7a202c41d873b10721ea403694f30dee0d9417c94e90c6553ce0f4950d290e4bd47ac95131ee553a62dd822c8c0f0beca748606a92716fc768460785f653cc30380db01aa0374a5a93812925181e18893b129e63ce415682fb25ea0244a4381a3010a0184059873910921dac30394fb2a2a543ca8bc46908995456a43808503463ce4156951380c202cc39a88590fc253c2153c2a71d7553ee76182371df1181e9d89487062253cc79c82fb25ea153c04281a3055a018405994fb0c0e542aa7dc1e91d7a53ec1b846078e7a202c41d82ad0c0d5436048950caa1f0ab40f480611d8e3cbc0f185c706ea0be410f550ba7023caaa79d3b10cde0bec97a86770bca) (q (ReplayFast.packedGroup 6 0x1415b806d05f60c0c19a8c3528f605b437b8f45001e3dcc225844329f10c0e39b885b0fae004400282b728b60bec04281e91dce54341818ee49b27021423a846f1eb63cbc773839b055602cca7187368b8b17147964c4da8b60bec0f4855d13a73d3c7768f7f25ea0cd47498f60933f1cdc42d87d7000a516c0f4855d04af0bec0428f7f1dda095c2248f608023004400282b700da0bec0f480ef12e20342008d381002111261cd8448901335842a68d4c8ed730d42a68c2a8023004437ac47f29590c0e1cd844284cf516c776873510b21f8499a4011800a516c17d808500c211ec23a8479020200447958ee31e8e0aac059873710b61d543ba87d711f104060d081a31e6900460428061020202cc008826705563c2a133c00528b6004476d410180220ff423d800528b61cd442c87e1090e3c7c76d8f0b05f60cd42a68c34802311d405e8005056e516c036808500c200440598635045207b408082ab1e6e090474b41019dde09047454011800a0ff415b945b00da0bec04281e900c21cd439b87390022216442d88490b761f843aa874b045a0be418984870abe0e3c0ed8179287e534c72140118e7221243e4873710b61d54a81950529763cb2002d38105f607a400280111e5e03cc08084530c7e50bc13394b8820300140088f2f03d204049608f34820300140088f2f01e60bec04281e900c2068c080863f296e3ce4059873710b61f5c1338f2b00de4bd479685c501a20ad418145c5811e52c44d042679e723af433b866f07aa171c2f2899d133e356c61780d1056a3b7416a824b15ad040600280111e5e3af4042806108d211ac2378f2d1e5652dc79c839b0b8e02cc39c88490f920f742018f368023001417d81e90022114c2ae810082fb114c9f893cc8203114c08094871efe119423082672901040622993b725ea18fc7b6845f1eb50046008800526ba0bec33b866f0186033c236847708f611cc9d895011d8e3d6c2f285c71ab630bc6ae8609069e3d0464280ff85b6096a008c00505f607a4008876b01fe3b347638ed50dee03cc61a89a3134e034419a946a81ff06840428061000a00443b594b701661cec41c880905f603fc1ea92f5020205f419a8c31291e30d20bec06f03d205f42a8cf6d1dda03cc168417d80de06843b582fb03d219dc33786f7134e154407780d1056a3b9c0be83ef296505f617d866f199e108c775930f09ea358a080c1a1010a0184059873710b61f5c3ba875505f6313447c935a81ff52dc17d81e90cee19bc2f2948101fe171c4ce8c2f1aba0cd437b8ecb1dd903fe39b885b0eea1d540d082fb010a1b247bf8d93189a0cd40f18c31186a05ac0b68251185e1bd407c810101fe098430d85c5256a38e40be935f1c1d1dae31f94b51d8d004600282fb002252dc3b58e1d08d63db47638f730dee30d419a8ee728aa08cc752476b85f619dc33783d50bca1dac7668ed50dee524c6ae476b8342021403080b30e7221243b580cf01860bec4e985c7185e357419a83590dee3bb49e1821e93a70684042806101661cdc42d87d70eea1d5417d8f7f1ee6313423494f911f34d4c221401183420014042806108ea11bc23c8f5b1d8e3d2c1cd82af01661ce442487c900220f742018f708023170c7b8400580220014229935c800b001475e801103d2157417d808508ee11ec2398f2b1e723cb42e3839b2a2a540a223c85b0fad001600881e9000a114c22b845b08aa530c9ad4005802207a4002855c85a3023c15a80d083d70cd448d400583420044042806108ee11eca5b80b30e6a21643f0800513a63b0a002c08503420184059873710b61f5c39a88590e5211cc23b80cf01860bec0f583fd28d23d1c22384430c1200146fc41eb810a068403080b30e6e216c3eb87750eaa11ec23b847305f607ac7a38e9d088507ae04281a100c202cc39b885b0eaa1cd442c872105f6548c04281a100c202cc39c88490f9231347a085c728aa540c168401191f207ac0088be5a8fa3af20f5c45908aa37ba008c01111f20bec0f48be5296e07aca40473d81de03420f5d2f5010a068403080b30e6e216c3eb82fb281a104ca7281eb066a30d439e81a1010a0bec39b885b0eaa53540a28f7a83d71cdc42d87d705f602140f58c4ca9cb0fbc037839307c9503639b885b0eaa1cd442c872103420bec0428061281a5394a91c33529db53b40b6473d88921cf2a72c06f0e6e216c3eb82fb010a07a47658443281552067a78f590dee30d44d183351dc63b2e15a8eae97cb068417d808503d201849db82bb00de4bd47578be51d963b347688eb5082a0aac19a80b32a4a30d2765c1a105f6021403082af01661cdc42d87d71b0e10542218f649b0f01843804be58342021403080051b0e3b4420a8eb517ca0aac0594eaf811e096c6f9c2dd01a12f960308be49b0f06840428061055e02cc39b823b0466216c7b28eaf0eaa1dd49a99480802323e417d808500c2030c067845300223cd479581a325ea11e479694b71e7202cc39a873710b2216c39487d7088600146c3830386063b726c3c60704b653946f9401188a623e417d808500c20684a9194b701661cdc42d87d71c3a4bd46c3801103d51cf637b8f6083d707ac37b8d0283d7110c7b0401191f2018417d952308a602140d094b70166361c70e873710b61d5439d883910124bd40f5952907de) (ReplayFast.packedGroup 6 0x4d8c73f40d381120ff46c340119dca5154750400f80c2022438a9502800b07a400280d301b6037400780111bd63bf4045817d0e22528475b417d858e11bc9bb937a80234e04007c00501ba036c17d800f02fa095ca7980111e05095e17d8005001e095c06e81e9054e0adc03685c5133e547ca6c8f35028a134c799425783d20bec00280db01aa03740078257054e0adca86817d01a60cd4618891b29f611b418884e129290c460f482fb000a036c06a80dd001e095c06982a7123653ec2368f7f000a0bec03a8c0309121daa153cbe502fa092417d800501b6035406e800f04ae0a9c1ea831109c24b0c4e94311801e3b54007823b1f050a9e17d817d066a003c33b866f0bca30bc00782fb186230d43148ed50cf619bc10d8f2716f6099e0a1832682fb001406d82671bd63b5c0458b0102f9099e0f482fb000a035406e800f29de38fc133806d28b60adc7768e391bf25234776814509a63baa133c00501aa54ac06e94ef001e533c0f482fb01a6099c153948100de154437b89a701a20ad411d8eee854f19dc33783d50b8e17944ce8d5d0dee1542133c2fb000a036c06a80dd001e095c33b866f08d6179470e85c71aba099c37b84031ef9099e2458cc884af3bf47978f7329d20cd42708c311eda18247ad847304cd003e00280dd01b6034c17d81e9001e11bc31f82571bd63bdc0458335122e0344162817d9d6e001406d94a0801f001406e80d501b6034c17d81e91dfa3cbc70094e905760cd4045891701a211ec6c9800505f61b7c03a8c030ed614442be4005800a003c0be82a726e21c441888237280d0a9e0be800f000a07a403882c706ea3a943878337061e4b0c3c282a6866f4b0c1538237280a3b32153cefb08be3c0a0bec00f05f60a9c28d9487066e05f419a8c31186a18ac10a417d801e146ca1792f502f9146e153800f08a6146ca4b870f19163cac22e8f2c99170beca68451b9d4a4b0c64594fd0a35322e007851b046e50125fec2651531146e002800f03d2146c77c93b908be3cda492cbfd1915146e007800508ba118c77d93971e050a9e00781e9054e521c19b821508ca11846c18dee866f003c7498f7308c205f497a8f5a86234eec78342a7801e00140f482a7066e502c22f83111dd90cde2318925272e3bb2153c4530a35095e77e8ed705825322007c005001e095c19b8711054d0cde12b800f03d201c41638375066e0c3c3c24337801e0cdc47cc2431da10cde11b800e84af0cdc7498d5b010a0184007800504ae516ca5e80b30e6e216c3ba875511f253dc162806d000a0bec04281e9066a246c0b6800d04a20994a7a846f01a2039c1218e0a91f3516ca6e47d7a8123b5212bc257066f00149f542579d26356c007800504ae526c47c833684af3a4c6ad87d704ae003c0028f011899356e0d0951f02011f5e3eb8337000a526c00788f985f6021403080b30e6e216c3aa8775046e3af419a891b02da05ac006817904a2098413282631bca4f7474347d787aa003c19b8f2918990cde0078e93046e3b1a007ce93000a0bec0f48efd1b16003c3eb8f070e223adc47c8ef9277211ac6ad8ed70c1230c46b08337047608cc77a941716ae357c178869727d9356e15f94c891f31c4475b8f070dc219dc33786dd07aa171c2f28d5b185e08cc47c82490c12092c77d8ad727820a6a47cced7057e3a323ebc00f1d26001477e846f058e3c143eb8ddb04763ada3ebc1e9058e11bc31c83750cee19bc1ea85e1061e3bd2007c00527d6001477b81a11d263bf4237800f28b60b146ed8ed71d16100c782400f9d26001477e846f1dee068417d808503d2018428f80b30e6e216c3aa87750fae003c9dc851b11f23b5a007c0051dee06847498efd05f602141ea8f291dae5174745816d080203e407e800e9e830cd41808b7a854f08dc1534f37a55e3c0a780c1e90a353a9600294f49d3b1bdc2e38d5c9d27001423f94f49d1702140308005293602cc39b885b0eaa1cd442c872104920beca2e94ec989b08dc75a413f9e06137c72240119dee1384783400f9c8a3c0409f8e22800b0bec0f482cb000a01b4a2d82b7001e114c0088c4d1bb63a2c79c846104ce03cc06889a70c562682745d48705f607a44e98d83a55e05f2626c01108a60adc1ea845d04ce543431f93cc84cf4fc47ad401188a6115c22d845526b6525c6c1400f8022003c0d093812a320402007d381001e004400282b728b601b416582fb03d237e46ed85c5189a099c71c45c59e5e3ce4079950d0b8a034271ccef11dba3b9c37b80f3134e03426fcd50104ae0c0c224899f09c2274a4cfcf2f08d63caa270c3350dee30d2224c2571ee611ac7ac43039dce11ac771425788de11e47a5400fa702004400282b728b60bec04281e900c2003c12b939d01661cdc42d87d71bf2267c0428061000a516c15b8011001e095c9ce80b300da0bec0f4830304cf0cd461a891b0dee03440798f7284af0b2c03086390c7e13842dd8f2f2a423dc415584032791003e008800528b60214030800f1b264e7405982571e5e11b479a42578e6e216c3eb80111b260014a2d82fb010a099c12b846d08e64ec42248f5a9b2711ec2378f6c801f004400282b728b60bec04281e900c2364c9ce80b30e6e216c3eb800f1bf33b747978f392a1a1124796400f810a0184059873710b61f5c3aa80bd0022))) (q (ReplayFast.packedGroup 6 0x3b1c11b8efc81a7114c153851f000a11ec0be846f0912034a181c00508f605f4237848908f2114c0308e691cea39e473f8e73054a02241fe80b30e6a21643f084870ac6137c73e8e3b029639b2153c00502e607a403082a7060639bca228f39011a05dc715802f060a021c15686091e5a4bd42288f2b08a611a423984891e5e3cd41fe81a71b090c16181851b056a3b72181c2a703d20c0c182945b056e11349f88310860b0c0c00281e9060a112404892f508a239cc017817688930c1415394b7060607a433d866f08924d8c22683270aba0ad49b1800502e605f42e286f5281637bc7628e510dee0c045c3824b05aa2a4a37ac08d03d205dc07a9363000a05cc030808908c2182475a8e43060204bc3a688390e7602cc06a938f1bd11716002817d011a07a40bb80f526c601847788f7f133e021ca43874d10721cec37a80b2889300140f48e73062201bc7654305860607a42ae866f054e19dc1ea85e5296e0c0c00281e900c205f4182843d01221144017839307424d1c7388e831cfe4f8c1fb84650dee0f744e587c910921ce405980d509124f046ef43058cde0a9c181800502e607a433d84490b8a4d8c2268327056a0c145f28609185f53147b04be5a6c6536a37ac0d50c5d1716337867707aa179400281e91cf23a0c7328e7f062203cc37b85c7011e0ad44e480d088930a9c1ea93cd000a05f4a5b830302e607a4030867b0cde0374224808d26c605dc226832701ea0ad418285c5010e02cc39c88490e96267c26f93ae889303741ea93cd000a3a0c7328e750b8e003a188c005293d0c0e002817303d2033c37a831128b62f9422483030c12322c7a3846b1eb52f9606780c9054e516c5f280c303d205dc01682290cee19bc1ea85da97cb00140b981e91cf23a0ca8693668623001437a8b0102fa033c06182a702e607a4a5b831108922f949b18177005a03d412f83030c1230bc645d2f52a1a3d2a617c99d091211ac7a34be59cf211ac7394b01819e030c002817303d211b49d884731cf23d6c0bb8609005a097c77343118dea033c00281e91602543473c83111ed92c06002817d054e52dc06780c302e607a433d866f16024d8c0bb8327005a03d412f899d01aa0c143178609271e37f2182c66f0cee0f542f28eed066e0c12580c00502e63a0c732936728aa08cc731499d88a600140b98061133a021c059873910921d2c4cf86091d8a1e14728499f80c2397c3c28ed4933b114c06780c300c20d7c75a8e4301120c0405993a928011c561fe80dd08a6033c0618061001e0d7c7178087006e361237ac2a70de9110606780c303d205dc016825f01ea4d8c00281730cf619bc193871508e6110448bc1a51cbe39443ebc6091c851106a4480dd08a600140b9806108820cdc04380b30e7221243a587d700c2171c72f8785860204ba220c3d50cde19dc2f280dd08a6033c0618061001e3d9c762835f1ca2078c04384408e2b0f5406181e902ee00bc23f844f08f918be9c78e0e8b8b00140be83d50cde19dc2f2948900c23dfc7768ecd1cb2021c2e381e308830c043178be2866f3bc42e38eb4860b3bc475a8e4305f71bdc1808be2854f00140f482bb060a0bec1538971066e0bec153800503d219ec33793b700de4c1c492832726c6245a19bc1e90e290bee31f800505f6110419b42fb800a11ec0be847908a60324061863f09120aec0f4806105f639cc04382ab26c605dc0598e4f01ea1ce4424874b025e1e141808ec28883001423d84750b8a1104a2d800508f605f422980c9018618fc24482bb03d226749b18177005a08a42dd800f055652324cec44128b6001423d817d08a618fc2448e670556034a220c00508f611d42e2800508f605f422980c3057607a4220936302ee00b412f899d05560abc75a499d8c7e12249ab800e8883001423d817d08a618fc2448e65055e003c2e18e80854f0aec00281e9054e0c16737808d02ee008439e8005288a11ec23c8304854f18fc24482bb000a07a422082a71cf21136046817700421cf2153c63f0912110400281e9054e1134a4b8e73011a1c52226c005089a023448bce6504763a02226c63f091211049db806f057607a439e42a78c7e122422082a70556021c002806108ae4d740be80b301a61cd442c87e129e239fc7b0808d0899122600281e901aa0374700938f1cf11106002847b02fa11e423a84530192030c15382ab010e18fc03080b30e7221243a584410f0a122419b4785800a07a40308e7326c605dc727802d01ea04bc17c88f6891300143c24441854e021c155800508f605f4229806101661cdc42d870308f211d4061863f0882245c2448f5a8883021c002817303d201847398ec31e8e05dc0f1844101ea041400980371c59245e002847b02fa11d4229878581a6171673a8f6126c65312153c63f057600140f482a728b6399c04685c50e2b03bca7d45c5800a399c9b18e43011a11ec23c8eed09be0bea2a8c7c50e41146e00281e91cde3b7412bc08d04ad0a9e28d82bb000a07a415393b700de0f54757940b1dce3ad4777808908aa0abc20a92af02fa361a153c51b05760014061847508f611e415382fb06be05f415784888a37035406e94e88913114c00280d3066f39e46c98311a6c6137c72a42fb800a07a473982571dc50a9e00281e91cca3ad412bd3bd02ed05f60d281a91cb2) (q (ReplayFast.packedGroup 6 0xcde37b8bcc86233bc46c486770cde1b2477185e5066e2e045e38be317be0ccc291851d0de618142fe92b4860b19ec33781eb064e001415d83051cde367c7328e3b00d203ac18083111c7605cc73984df1cfd0c160f5830506c201bc1ea8479255e0aec1af80eb01a21104726897088830cd448943618cf619bc193817306c205cc19a8449299a1104226c8f91e8d112649281d907c91106a6685211d9a0c045bb43e596f61dac76683011cb10d7e33d866f064e00146d38d9d1b664b1c7a04305857619ec3378327000a36ac76e8eb51c8601a40758301060a0c4623c88e701a10c167218173283907ae0f481eb0606050410a4303a9221d1a10ac0050cee19bc6d38db31b7e374c19a860918624b1c95785e51e2e36ea0f5c1e900d6001415d80ef042a4edc06892af0282367c00292c703d636ca10ac005042a0a9e0a08d9e842b11ec0029507042a05046e5421583d20504290847b0c7e001436f8db3066a30d42a68c2b028a15f20f4c00527b104fe77886770cde3b8c2f28337295d041678980d38a423c7a002c0d3020a07a4a2d813f06064e3c9c480051e2232946f14005820a034c181871103d204fc04682c300da4df41b88375039e034423d831b000a39140d38f02827f034c10a810581a607a40828091027e4d8c0bb802f08a2033c9f4418f90721d120b9c47b276d0016069800502e60c0c387871082e7001404881e9027e05dc0178451019e063a002c0d3000a05cc9c0874c800b034c08281e905860dc4a2d82a72756034c0028e670546389a153c0d3020a07a4161837100da0184153808d26fa05dc07a81cf01a2114c18280b3010e02241af430581a607a4161837505f2018439c88490e9604bc06981e905860dd4187800528850c0e9c080d2854f034c082821583d20b0c1ba830f000a39b20b9c0db01a600147134105800a05cc08280d3027e063c15f82c70e2a4dc4244860929bd063e9b193e901a504fe224810581a600140f4867b0cde0ae41b88375070a510419140d3800a07a40698e6f011a05dc0178105089e3cb2082c00501a65114737808d03d205dc07a8021005a0a9c3a681730112146c75e945b1dba11343048f39058a04fc08281a728423cd2082c061020a02ca09fc45308ba525c795410580c21ce4424874b290604ba069c2a7000a07a4069810528b61134387813f25ea024400281e90dba063c7398177005e50520c7c09103d208540c794e102ed063e00281e91c76063c26f855d1cfd0856002806126c639a49d68e8301b61194059873510b21c840c79517074239c401d83f700ed063e36e9412827f4e140be4105854e034c97a843d020a4ee411b8ec2820b0a9c0698105012207a4224936302ee00bc228844108d211cca428e54820b00140f484752a2e00bc9a38a9081a700140b980d3031e516c1889363122e034c0c7945b062202340f48177020a03d4017802d054e1d349b19489027e018410a8f471ca238bc7728037010e0c0c0598453290e15747b0430380da018439a873910b22124390874b00ee04bc1f782f906050856069818f28b60c4404681e902ee041407a802f005a0a9c3a69363000a05cc38a9489027e018404482150166114c22f846126c90856002817328b601b403087350e72216442487210e9608543048ee31c42500401b82f900ee0fbc181c227019e0f9210ac2431f05063e09f82a7000a07a42249363031e06940be92af1c9d063e153813f031e537c9dc418f81a652dc1538449011a4d8c3a681e902ee00b407a8303060a063c22f846108aa08547b9418fa85a0984044808d03d205dc07a937d02f21d349b1806101661cd439c885910921ca43a585c5046e063c04a8de5050a506a2e2c0611c8a1e1475b43058dea4d742e2413f81a60a9c0028173027e516c18893630e9a245c188808d03d205dc082948907aa4f3403087d7060a3b947178087006e02cc39a88590e4201dc1fe8f5f16021562182c1e90aba5224030808901661cd442c8721000a05cc04681e902ee04149be817908da2c04182950b0c1218ba3ebc31126c600140b98c2f0f92522c30494da8f931f5c72f47159df63b5c3048f06827f034c1538005089204fc0be87c908822c0209fc2a701a652dc224808d03d205dc07a802d26c61d34181855d01a652dc1538449011a4d8c3a681e902ee00b407a83030e2a0a9c2249363046e04fa47cc4df1ec10c0e067825f1339034e153800503d2034c18188f900da53d416294971ce60234a8448f9854e146c47c8eb68a370a9ca514449800a2a42181c0d3054e07a4181808d02ee008422494f5058a5422224c0d306061f24153874d08920b0428d94ea8f9300140f4855d02f91d360f4938f1bd5146e1cd845d0112147c0f4936300c202cc39b885b0e06122428d8715a7fa390228dc08d03d205dc08280f500c2078c0098037046e388a244cc4d1dad11261ea86770cde3b82181c2a7000a39a4002941881a70a9c00281e900c2030c06480cf08a611bc23d8479091205f4181936302ee00b407a825f089a034c77c8f471c9e0224059873910921d2c11b812f29063b0a069c2a7019e030c0f4830302ee00b412f844d020a001423d817d08de032406982290b761122226d49b297a3b5a224c7151ee2090c77e4305891201847108ee7006e5272069c2a708de0c1406994ea860b) (ReplayFast.packedGroup 6 0x1146160808f04be07bc226c005277e369a1afc0310046001433b866f0dba36b40b9c64b25761782080c67b0cde04041af8ec51dca06b40d883271ca205cc7b0435f820203340658639002219ec33b866f0dba06b40d88327089a0cd41af864b0bc2056c212930f038a071c492852108a23dd494d8b84889b3b5c75a82391ddd07ae008844d03d60d7a080c00502020cce6df81591e25040600881010922147419985fda58614842e2c1591e3d148e3708159072114769618011000a0d7c963814306210d8619a80110a3e068404286e10dba0a6c28e836104ca035c54c88991542148421f8ecd0166078ca3b451d800a4b1c5fe8d968a374b0c19bc0051b5a0cdc7814491a58611367768521062200140ac8daa87cb1cec0594101802204041f2844c88930cdc76643e58022040417e8250860711549fd425180ca147c0d081eb06060cd40f183371eda115407480851e06037c059873710b61d543ba825104c24f449af81791c6a03e40b34303866e3bb20f5c6e10dba0a6c0f5833506060d8670383378a420cce0ac83118dc219ec337831f07222492181ca97182209942908f0283d719ec3378eed0a423044681835902b20c7c5d441018a3e068404280051b4e370c6d58dad00ca037c22a833503c602cc39b885b0eaa1dd4128826104ca098c6cb8da30116014c9af80e31b32028407c817902cd004600281010022367ca5481ad02b638ec26a8e7c8023004407fc0050881004633d866f03d603fc7628303064e3944180831100223d92188cf670cee19bc19a8b87170618a42ee8b80860703fca8342fb8c1251e2153c0051b4e36746e992c71b960c0419b41eb8202067406680cb0c7216ec07f8ec51eca019415781ad1ca203f4180801103c64e5410f4011846a00420b9c301066a4f6a07fc101019602fc33d866f03d60c9c07f945504b60b6c49281b10a423aac76682351ef903fe08081b10cf619bc0f5832701fe0f541b082a7066a2ddc228830102e50a9e75a87e506022ea207fc10101fe3cac0d6946e81ff19bc08080cd276e19dc2f280cb017e19ec1538ec51ece4f9c0d680fe854f04040d8867b0cde07ac1938101019a4edc1818451038a24920f5c1ad020103fe1938e5106022e045f18335069e3b9407f8b9482e7529c492413f827e3bb2080c00503d6023c15a825f0036008c08081731cde367c7328e8301d6034415392af062239fc74086f70b82346a153c17302023a0c7328e6f0cf619dc33785e51ce6171c1538327066638ea153c173000a0a9a0b9c10103d6023c15a825f00461b741f281eb049205cc71f94551d2e00fc75e8065020250bc7968085296e023c15a825f03ba3cac1cd82fb1c9603f40cf80130e06216c39b80b309be0364a8f8f3485f7001417d8db282e704040f5808f056a097c01186dd02e60f961828642862303ac1f0807e860b03cc23580d085f707ac04782b50622097a0b9c1a1010a04040f5808f056a097c011867b0cee19bc2f28305064e0bec28d81731d8a39447b393e706670c045d741738c0e023ca2a82b504b6098412f8023010a06840b9866f0cee17949e281dd04920ccc1f28449089b056475d44498602393ca8985c706b2346a1f2cbaf176218a45da4333810a397c7b994cf1d663d6407e844885f719ec337808503420c1419381010cee17941998ec51ca23d9c9f382fb1ec10cce0f5808f056a097c01194550c0e096c1308101010a06840b980eb0cde034423e83050cf60c9c00d830308a201fc24883e506b2340a181c66f0cee17941818ed51d863b3476885210b7e2f1a181c303178e3d54a6d8f5886071b2429085230a3a3dfc6c88f5517be2e045f186050bfa0ccc37992b482e74f349e283030a3605ca182c66f02024f349e281eb011e0ad412f802d0046096c130860728aa19ec226851b060a0c0a28dc0f3091311b4068444d820207ac04782b504be0c440b9c66f0cee17940028da71ba636ec9638e9d1b9504060f5808f056a097c002817308f611e40808e7f1ce6367c18884df1c7504060f5817308f211ec04782b504be00140808db31e6a3cac188947082e7023c15a825f00463aba080c085020218fc0f5808f056a096c130825f0c0e515412493c502e62e5c181831109121134728448982e619bc33d8327278a0214303863f011e0ad412f81dd04b60984a2a836101fa122429082db124912267b68f4f1d56381c224c39b007e036404c801329321cb21b0d4cd1822340c1ac8ba8862300b4011867b0cde0c160a3831f02710c0e0028da71b86368c6cb82af007e03640bed3d3013104060808e6f060605f2080c10106074abc0b941eb800a07ac182830306220d84220867b0cde0c9c19a84491d8a39447b38301170e1bdc9578f6088930cd41ea867b0cde0c9c22484890a3630c43e4860906023b5228dc3d50892157422844898cf619bc19383d508ee11444e9892509c20e3c79344518a4253341808ecc88930cd45bd8b830a421824a5f8f7e86c300141b084419b66056478543618cde0c1433b85e506220c0c33d81eb064e0cd41b08ec51ca23d9c9f3830117010d861888305060619ec33781eb064e0cd45bb866f0cee17941b08ed50c1250d475d838f17f10d861808e4f1cbe1f2478b4311860a0c0c33d866f03d60c9c76e8ee51d6a390c778830106220f549578eed0fca))))) (q (q (q (ReplayFast.packedGroup 6 0x1be636586f886731b4419c452b8d9e14aa293c6cf0a4d0cfe368833e867b1b4419e433b8da20cea35ec6870d7912de34584b68df71b2c37d46ff8d961bfa2d5c6890b55168e34485a28b4b1a242d247d790a21ffa3eac851104d1f4e42887f88f2f21443cb474790c21d1a3afc8610ebd1c1e42487068e8721243a147d190b253023ddc8590fa91ee63dd87b88f4f1eec3d347918f761e423c1c7bb0f051dce3dd87728ecb1eec3b247c9902a204a3e1c81510091ef640a87fa8f5b20543f847ab902a1f4a3b1c8150ec51ea641f88328f3f20fc4144785907e1f423c0c83f10391c4e43687128ef721b4416477990da208a3bac7ad10791dae3d687e68eb31eb43e14755901620ea3a9c8390ff9187e42d861e8e07216c381474d90b61ef236dc8690db51d2e43386da8e8f217c36d474590ca1b6a39dc8630db5198e42386628e272104331461f906e187a009c71300251c2e38580128e0f1c1c00947038e06004a39cc2bf04bd1cde07e873580c64e42396c06d11ed1cae34694308e2b1b3ca1d47098d9650ca37ac08f26091b1634786c48de701bc95d45b38d2216ca113c06d044d113e048844e845f01b4117422b80da08aa114c06d045108b6036822c84bf023c12f4259811e096212dc08f04b50976047825c89971a4c26543e780de0f9a09cc06b0271028604580a0814f022c05345b18d2216c22dcc6910b7116d634885b48b6f1a442db44d18d261342266c6930999132634984c8899f1a4c267407f80d201fa360c68f0d811b0e34786c282e302340b84175811a05d21f4c06f07d10fae03783ea887b10f407f46c9811e1e7a002c0050e11199e355930e8c5f0e9c9704607809a4b2a2fec0051ba517160028dca8a4700146e3451f800a370a28ec0051b7d146e0028dba89c300146db4491800a36b2242c0051b5511460028da6889b00146ce4449800a365a220c0051b650fb60028dce86c709e41afc78d066720fc3c0431186820a5a051c08b01c6028a181c7e109090bee03783ec859306c42ae42558ef21d620c3c80b0f5505de3d687de820b1ca4080c8590ea503fe9c0801081674dac10f401181663c4c00880b31e1500460089363016606ac0b1867b0cde0c841ad80ff28b602340bb8021005a089c162810481ff004433d866f26c602cc19080ff0dc20e4408040b381fe004400281591b7e36cc04481ab26fa061c0bc938f26c600146d68d9d27ea365c6cc82a500c6069401e8255012a1cac42d8737060602cc6e1845f2586372a12ac00504c20994a168daa81ff03fc0368011011a06ac0bb802d16da23da0f5c02f07a107a6017801908560f3a07fc01126c619ec3378327000a11040d5937d26c603fc0e5810082e700146d840ff871e05640028da71b3a0c0407f41059db6182479341019c9203fc1808eba81ff04045c5401181fe004478581eb002307a4008817302b2050433d866f06422494a10810482e700440f4852280230b2419a81e90022516c00286e10dba36b40b9825506222fc41668a991b620a5c0f682fa8623001496994f484ab0044370839105f6006c12a4173800a1b746e993b502e50956a2d825501c6022c0028dad00da1b8436e82c505f607b46d1829704c6028454c81c125b64b1a17dc005042a36ec162806d044e0c4ca108d9d09be372a12ac0051b5a1b8436e829b1b2e099454b41e98022516c33d866f05f64e741648255028205641908f27062207a4789431180220beca2d939d0592095437083330dba0c4414e804901de022c0e580a2862303bc15b835f05c1095619a945b275a00146df8dd302e606c49578dbb073600146e9860908c203bc15b831105c2098412a877b10161f74222433382b20cca1afc38f01de0adc036867b0cde050419081c511ee08b40148a8329f50bee00882c905f6056407782b700da19ec337835f0036005c47b822906422a0c1b0c1ad01a10d7e33b86670dba0ccc2d982150c7e03bc03686df0cf619bc33c814100fe0c840ad814d11ee132c218833780620f42199c06d0cf619bc6c6814106410bee19a82fa862300141c78db085f70014077891318224b1c0d8847b29f50b26008800528b636ac0ac8eda854f07b410942518266044a10ac479292d004600880ff9cda00140ac8d9e8023004407f41eb800a05646d9413f858218e2069c069009a01fa008c0d300221b749da813e83d30cd417d413f827e0014199413f827e004400281e90b8a372a0f4c67b0cde14841888267124905ce0028dab258e13846e5413f802200143708391027e05646df413f80221b841c880d3000a04fc9ff833702e60ddc03281e902b251949df41e988c205cc28f81a1010a05640028dcb27ea1bdc059873b10721ea41b182f902860a9a0b9c00502b236b209fc0110dc20e440028173027e11246d3417380221b841c880d30cf619bc0d68172827f034c19b867b0cde04fc0b9c32702b20a9a09fc17301c6022c0698011059201ac068813f042a0cd430482510bfa30c209fc0051b5604fc235825082e700440b981eb06c207a219bc00526d905ce0028dad1d6e146c128410196ee0d3c5da40d3800a0404069833282031b740088101011e0b0412f81ef0062008c33b866f019a18e41af81730899034e36e86e10022040404782c104b6097c0f7829f01c6008c068847b066e11440ac80d30621) (ReplayFast.packedGroup 6 0x3e0c783885d262e23ac0b287149f07228c34e85370d0e1b447a58f7f8e8e213427a86ba9303260479988a29ef714cc4b84f758116005c047802904260a727b9c50309913dc62d28f6d8f021e32799c3410116023c16d8f329ecf0b9417949819302244a7afc08b011a14fc092819a930326040148261002e083c7af80c10052089c130808f22ba3d9c8b3823922d93d9e0608eea9ebf0304014822704c2023c0ac8f5f1fb209048ce4f5f8182023c7758f5e9ec31a1c1ac836e9ebf08cc1188fec9eb74b8c3954f59909a3d563c4872a9303092c4c04f4f8b0616927a5c61b13013d1e24e84b89e8b12e47a0c2f31e731e443f94f37817e009c09c4f359b320a72799c62305353cbe3d487a29e5b1d143c085a29e57269c1ac88ea9e530a74793c0170052084a6f2cde50c1d3c7e36887469dfb1e4477e4f178d761c7442b4f078c3623ea781c2e726393c062a485268ff300d403b944b0ff125b64ba84fb12d91f5e3eb88709c87390c25b4efd90ae1ae277dd141213205ec8644ef9a19a45240bd909e9def0af40fa82289deb0adc77842738d1a1e243a3827305ed07ee0fd81fd0d053bc60f682289dd703bc1c782e09dcf090c8dc4ee581de3b8e0d780d09dc303bc76ec1b101a13b6e23c83ea9daf0ad412c4ed5a14200f48674ed1a766212a766d2b10d7116a62c185a89d97513c2934ec7a23644742e090f69d8b1484221473184ca025439886fc81fb067c07e81669d870ae41b54ebd85720b8275bc79d09053ad63e4874a90c701144314eb3811e0afc0684eaf8586089a3a0c40d09661d0403b4eab81ee03f482847418e820472752c62301493a8608793469d3b016c0194e978d5e1a0a749c4650b7e0f720d9c1b3021604e2746c0e501493a2e98487b29d0f0d6495392ad264539fe28992ce9cfb16042d24e79893613b425c4e718a9a1c24737c5671cdb1f2443a4e698a761322731c6ad0d81397e33e85b09cb318843254e558c421bba728c68f07a70d1431186ee87930f2400e83d29c9f016c1e94e4d8cee1bba725c3a10795392698786710b653916172879105e1390e3d6874a9c83152471fc52f0acd38ee30c8dce9c730d3c19e4e3587821342717c0ef0afa06c496e430985ca0d4c1844e2d8cfa16cc2d8805b07460f2a3bfc77b0efd38ae2788e210971389e3f5854d101e1592711c3c125fd14a62a485289c431eb470ec8550d75383e34b86ba9c170afc1b84e0787721d343f14e01909a1aea6fcc58b0b1200ca6e3c5371b8d37ce16a8df29b6f14c46db41d19c260dea0e1c1d1038603426f7c1250995060e08d81829bd713c46e54de58f521d126f1c6db0c9e1aea6efc7170d6d376e16d8646867f0b9c19f4dd383de09626e7c089010e36ea6e5c7170d75371e04280830301370e38a88031b7f512435d4dbb8b06184a6dbc49d0a5536ce04484610fa136c604580e301a136b600c820e9b570e7c20f92ea9b4f01549c94da3866a0d926cfcd9f1b3b067c6ce4d9f9b3e43b40d391509b3f06940d081a921dd36760d181a1222912260d880f10911366634882128083035c020817c8aa300ec1fb83dd0aa201da6cbc1a5060204ba6c9c0d9008202626c8c055014918f631e86ee9b1f1bac3214d8d8a7e1bba1d5c3ab07521a0a6c5c08705564e0a6c4d373025d361e1d283ca9b0b0e343774d8388d60f9a147c28f0149356e15c80ef07120b82664c35f04e9329603581b901a12f9601a840917c9322e2098c4d80ee121e393876b090d30be0bd8096870b0e141b54bfd8a5e1cea5fcc2bb05c10d86035836097cb267c03b4bdf85c22f1e06784968c8303bc24b864125912e5e0289392952703940298a9296db0cd40d0816696030d14311829c95270a2c05249d3837a274a548c05b0795274e16392da939711dc975499f8e464f9404b499d85ce0ce2492c0592949245e23592ea91f30bc43c487b106f123de9b9821e85274b9c385429185260a443774899873e4baa436c39f079521a601883cc90cf1a3c37748658dd6192a431c4b30239218608e818f831e1c2a42fc39f05f5216e011820e90b3014c9c9485188f20e7c1f3484988d60bea14cc04927250a56247864a832f0a6437582948143014c0718291032e0282423c2c706e5210640d85a8907f1ef4331483d81ce029241dc39f079d20e636d88378f720dea419c19703321bba1d2c3a507461a0a051c053014520b63c9878690531d2c3e48564904f03c424b432580a20654051431d863a19d419240078112001a0bec08302f9208e36593e0903b016496a400f88ba003a40ac0872879204e06e94c69017019ca0148058d964f7a3ffc08328990dbe365836e8ffb1a3c96f47fba53a4a62182c06f06091fe60418d8e8e1b1b4438647f18da2508a3f3c057041d1f9636593508fc31b2c99547df88264bb2363c68f0d8d01de03080768c2b1b3430a46118d9a1842309c6cd0c25183e366860e8c1b1b3430645298d9e14a2292c6cf0a49169e34485a68b531a242d44167810a059a04cc0830131094e043825282d302140b4416d810a05b21eec06707b902560418094888b0224222416b810a05aa10fc065043d04be031812e8887022422140978106025a04dc08301350bd634682f485e71a3417942f78d1a0bda25ec68b097912ee34584ba89731a2c25c42f18d1a0bc235cc6870d71)) (q (ReplayFast.packedGroup 6 0x40129afc06f00d24d7c9c8902ea6bf178c1f780c9016e01bc9c8926308124dea2f1c5e30aaa26b49af8f9ea72b195417953918bc64e3e2aa84f713594d7e27b83ef019202dc24b8025002a0f2c262806f00d240bc86cd0d90826105493d50d9a4ea105c93b4f9f80de01a47cf8f9d21b24354995c41521b543667cf806900de3e7486c80c9018a436c20b90d70ae2156a7cfc3ef019202dc7cf83fd0806100487290e121ce15c424b41e7804a005428383ca83cb079c0f287129f3f01a40358f931f32057426b8fa08bc70fbc06480b700d2157c99585e326be125c7cf535f8abe4d7a9c2c3f520454e0e2c186190b494dde2c385b29fff3ffc7f4535f87de032405b85e3092e4d7a3d5c7ab10a94d7e995806926be13cc81e535f80d24cac865c1572011248620089212525178e2f190cb26560fbc06480b700de4ddc9af841702ae4dee24b9274a6bf13cc9af53778802100c2f190cb26560fbc06480b702ae125c94645e3a6560fbc06480b70bc6100c24b90e0a6e31e2417b45e381920314037855b21b1177e2f186710bbd432e99583ef019202dc9b8849721954dc60a8932b07de032405b84f326e14dce9b98417080248aa9b9d227080648fa9b8c49724694db69b6840f07ee48aa9b6d219080648829b5d22526cf0fdc90e535b898a145a995d35b00de4cac0349365a00a1054037922aa6b74cac9ad815d082a104c037927aa6bf01bc0ab927a9cab1a4472a535d8d2e1be29adc4f3265601a4037935982ba40ba995c3fd07f601a4995900ea6af009400a862107994cae03483fb07fa0fe40ae9044a63b0d3c99e52ff909a4bb63c482f092bf081c395495da66640124acc06f00d240141fd900e91db1fac40788e98a6a159a44fc2e10c951556474855512424c722aad2ff0aaa032406380c5113e398c1b988ed12ce4d64976893491db14542aa489f8aaa13ac28a850d065a25744ac88e1117614d4172932b113e0bc43c787c90acd227e0ff82070406257c476889ea657256424d853509d60ecc25b87eb101e159a97fc32f0aaa23a436086ab12424c749ab932b25fd4d6628a88e0a65701b499591b6a6af14544b053538c4216c22d5c61d0b554d4624d9336a66b14bc411533387fa102490c532b8b864902195c6ad06561b0298ec06f00d24c7493f841520614c761fe83fb20914b4e31286ee8aab24842aa50fb893612da2aad31d266623a423f806f00d210e42aa48f985ca23e22aac55511d201bc0348025002a43ec96983f9082610141e69020a1f701bc03487df11c2086c4b086ab258d15461ca85508aab0324062806f00da43ec2aa91cca1f70324062806d00d6135c2aa90fa91d324844744ffb846208cc7fd53059eda0bc2474c8e9260a4c7603691d5252e08ec949530591d24c1498e52d391c2199c969531d80d601b487d9297047644a23a6c74d076d4c1626b88e9252e01b403791cd047649fa94bc06f00d601a48218fb509ae40c2940c3532381476e8ea84d721f5248606480c50ab5242648491d9239a16fc8ed4909921249fc2e092809213170c2e3929691d30574286851509d6398c4d3890911d223c2484c0c50192156c97f8e630d821aac9ac921312120f5c4e483591241242606280c90ab6484c28a896706b2242297fc06f24514bb61a9855b24254b861a987e125bf0de496dc7b910ed3ffe1188ffea18f1bbc29f83ca9f9b08e47e64f97a18e3e5c11d90bea5ab08dc119916ea5a7086c4b052bb82ba1b02476c6250b7123a647088ed257623a2963c06f00da4b062c385e0907f1a9441f9336a57714d424d93370aca1fd44065299819202dc24b4f358dce3cd2082c0d9034605ec2908097020a1cc28cec53f099145b600e8025005600c495284cc8f7f1efc3ec428183ea0a0437a5167858654723adc3a12a2d1cc607c817b02d11cbe9a182268007111431887550fb9000619a82650006059c000800d0e61000e3ad93a128ea1cbc40a8003012905b6290816ca2bb06a415994ca8e630a8c398515180c6069ca23514b875e1a0a8a4c2a9043d1df6070807e8eeb094c3be87750c6145060e886bca23b11d41d79516a1df1dec3c350ed909a20642d1475d8eba0602424c437109210ea875c5830b453d1632986551e89433634b86b6a193161c2d84e4b8b6616c402d8e4a8a4b14bc2a485249eb70ef41e2803283d700640f54f2b86a60dea4dac68d1eb5266e7ee91ad07ee46ba4c0d195236218248dd48b3843646e2457cf3304d5224e08a82f491171cec98482f08d871434361426b92262604473899b04d6222c28986c3115e030c06080bf0d5622b431c8375116618a41ac9216911726040e980c1017e023c4da888b04960dd4449835923bd26d64c080c3017e02344da81650aba452c795824b0a9e275a795c08f011a44e24dac9811e5626d44d0c24b134126d606080bf011e0dd48ef426b84d626222d5c2050b55266e0e5899a934f1aac360499b91ce260406180c1017e02342aa83751336452c90983591e560594449499b936a266c2a689a6936b15142a789b4a0ef00a41134eb59d6a159a783c5130d8509ae4738f371302228c78381cb110a09ac0ec899a84d71a1c060808b011e00a4046853302ca0bac368913920ee43ac13586db0f4e0cec180822722653fb63318f838f5a12da783c1cb110a228c34386d10a6e) (q (ReplayFast.packedGroup 6 0x14a25f2c0d917c92056155881490170ab440547ff806a1ffa1b7c68706dd39e629d8f7293cb11544f24559836e15622d4c6190b5139d60dc91669ce70d4c3f04847837a211a733c5351cf10a3e073828e9ccb02140448e7525ea39cc0438e6728b63994a6b8e830cee19bc9de53c182ea00bc9be80cd2a2e06d40084f9b818a01a4037851b01923e6c2ae85c48efb01243be4287850e4f04052801b003a09649e2c0cf2a2d4f0e0428087067d4f0605d80bd04b24efe01895168eff1dfc45f53bd8b8e17944bd53bb824a133a9dcc6cb0e894ede1048278a76b140c2be4dcfa8921ae2450c1ed044d1dfe31089770c46185c0418087114208244bf82790efe373a9d9c5eb040a187473e53b1856e08b29d4c02d0032084a9c8c38f03b54e3e0f6822aa70b19fc2f0537385e2198425b514983c645229b6c05702554d5e2989356a6b348cc922860923c9139e278849b09cd4d5e29c8a3ea69f14ec26552f18d4a1a6c3508d7ea1b31abc2c385da965f436497847dfa1b241043ef904494732cbc65d811b147143669d490d88533038414c532b8d060e9494cc58f006527e634b934f0df127961cb84428deb07d437a455988e615624eec9f913ba081c4f249f9840608144fc50ed8c460b821e9c53d07a53ece0f6822e931f0adc11449218d32160487686b88bc713c427a898e83cf079c49085e300d63ecc200840322493ece03580691f660ffc7db52438a62127425b52318a621274818521d8df24ab435d5219841e16da86ac6930d1e145a490c92103cf05740f350318fd612da5cdc4a90d0524862f18921206215d42f18b9b09be178c2018401252540c61f780c9016e125c49085e297372e6c26b85e2a05b19cc9874b9b8bc624842f183ef019202dc24b80690aea137c82149598a461bba3abc1730ddd079e3ab806903ce256480447578bc6100c1fe83ef019202dc0379373173648e20f3c3ef019202dc5cd81e68c83490c918860923c5079e03481e7022a01ac0b045e38eae178c037864107de032405b922b082a2e6c912475783ce01ac3208069022a0582320c5e303ce01bc320815d0eae47fc20b92028eaf05742f1806f00da1d5c20b9021846e473a3abc06f00da08dc8e546418eae4084320475787de01bc3ab929926ae40b4204840f24ed40b6930841524c91d5e1f7806f26ae4dea320c06f00d2146c08a83ef019202dc012801502ba43649bd84970c820f2c1e68579099619f42d982890ead40861f7806f243a3d4c7d7c40f1e753e861a7939c9f331a6c70ec4e30f7a38726ccd3e50129216e03780150046366474d4757802a216a2f1c06900de3e8481685e30fbe40ba08ec03d02f604723a1c7430ead041602281048bc73e647d0850707de009400a83cb0bc53e867cc806900de01ac7d785750af640c426a902e9f3301a4037900500d63ebc7cc93589f3b1adc3d584189f331354279938e8bc701bc03485e3204240b420390328bc7434c81483f12081079e2f181e700de01a47cc939120093e662f18fa100de01a47cc81571f39434e1fd93849f33079c2f18f991f413e6e035806909be11327cccf9b00d20fd47cc4f9b80d2055c7d24f9982ae3e6a2f1cf99081e178c86993b100de436a869c1e700de4db2868c26d01313e662f181e71f4201bc90c815721a13e4e31090c88bc7100c1fb81e71f4201bc9b6815721a5079e7d085e307de032405b8025002a079c1e584c51f260ff420190e10a0e125a7c9c06907de009400a83cb098a01ac26f8f9283cf01bc0f38f9921aa01bc034932b1f393e667cc93b182ae3e829d5c24b2541079e7d083ef03ce4eaa9b2c79105ed3e667cc83ef1f424a662bd92989f3301a49b28f992012100c91c4f99a6ca01a47d083fd02a23e629b2c06f244a01a40379364a75f1a6c35d53ad8d724cec17953ab87de4a6286bc3ff08164082805c38b0ddd3e8603780692016435c7ce8fa107fe3e9286bd00b21ae100c20090e4a1af01bc86b841721b5402e037900b029e4dca805c14f00de01a4802900b07fe403a490c06f00d24ea4978892107f241029bdd37b24c6105c932537b881a103c93d50cb9f3e3d342068f3a9f3f0fdc201840124d92486037806925e241122f1d0cb26f610041fe8f9f1242178c0a792348bc73e7c2f1892121964dec2008575029e48f29d4c40108060ff4946537b9f3e2484865806f26f64ea4209814f24494ea6037814f244d4dee7cf85e30aea01bc0a79228a19724847cf90cb029e4dea9ceced116214dee0378069200a402c1fc9008a1973e7c2f1857521954dae81983f320514d6e77e8f66a43b009400a86930d220f3a865c069029e4032490c5e31f3e01a490e89210ae2055c80649219f3e178c90e935b2196055c28383f100d2400c1f7892086071f44181535f887a1472865cf9f243a01a4865535ba43a4dec7cf4f478a623d1a90ec5e31f3e48741fb8409076601bc9ad857126bd4d6e037815726d548762f18f9f07de01bc9ad857102ae141c490933324394d7e0ab9228a6b70fbc283892102ae487a490c025002a0f2a2f1cf9f0bc624849af855500d24d6c0ab9391a01e0fd4801535b87de4d6a9afc55507de01bc0ab935b26d94a5e119917a9243178c94b840312414a5e06480c50ab64a5a2f1d3911f3e4d7c2f1806f02ae4db29c8cf9f26be4dee037806902ae) (ReplayFast.packedGroup 6 0x2ce2abdc08d0116066aabcc6cf0d9a357a5e4c6cf0d9a2f226f1c8571bc555de2978ba8aaeb347c30d8ac8a747018c9d155739a3a186c56355718a7e049428584d0a8bb1264330945caadf0b8c178556d8c42219aab5c673097e4c3a96fd2df0df555a610182f0aacf126426455658a9e4d72ab1c5ed16224f8c42592ab0a331464a7c55618bc21774aafc47925d55576a25835325bd5176a2e84ce83e707cc107555b8d961b3c6b055598406452aaabc7b106fd1d963b2818491db13b44765555875e16c2aa9c26d05ed55461d0844e97cf1a5c34e8be6aa9f2c44aa6d2b3109a197c976554b8caa4c1298ad3150d7955262978cfeaa8f049426855458a1a550e19792ce8ecb1a343b0876526121b6c32d82f29c8b1874722430383520c0aaa0c3530e1154fe15b8644aa7b34042978d0aaa771524a7c4e4584123912a9cc6af0b1e1a0aa9bc53f2775179633e86730bc954d6686852f1a0554ce3748642aa631a1c6e5552fa36608dc804552d98ce14bc63245e5844617926efc6871bbd4986208840b07fe4982612cc250d7554ae95886b69b9f17b46e7860caa53080c57155278d2e1a6468d4ab589ee2ad2a92c50b0995548e23484750c91548668285371485547e633853714514cae357932aaa3b2cec29b89f29c8b1a3472255198c42190aa82d50519d5486630c8cee9bb718849f8844f08d211d46ed9218aa2b188c6ed55138e321ae2a86c4f51a5d542e3219509a1da1922a83c637038523e61a988f89d9b186476690eaaa0b14bc6764f838c3a1d1a40fd0eb1f06207aa80c6230c854c6e2988cfa9037206c87552b58df24c6c2b245958b2a4ad2a79c79129e553f62988b38a9f318a434f86f89c030b944218e00a9ef081495954f38caa0bc2a04d40927e153c6298853519f153be29885351aa153b633286690bb5222e346888aa9d714549674f419e8212f2a74c01b0e595396355832f0d81538e2a686f8a85b13bc24d942c941314d450454258412160434c9424a9c30b943538712a80b16143149404a9bf13d4696545fa8be192aa39d4730c952cbe3e487bd0f5a1a8459754dd8a9a208a597c49b0a9a2cbaa6dc6af06454ff69fe8e66a9b3126ca6ad42d1ecd500e2a694029cc70cb47314e438d16390aa44d489254d52a6a548b26a9a7189c32154d18a1e4c3aa4cc6992931533e31394cd85961922a65c20922970b9417843ad875a452aa64d3650db5531e9bb85df0c924364a1454c583fe4ddaa5dc61929754866018801d243118362c286290c19530e30d8a78a98303cc17054bf891e190a722ce450db552f6688861d158952ee30d8ac0a7a7096415a93d2a4330ebc1d09218a97313ec08d942ea96b52d451e94b78a6e33b2a5ac5350a722902a59c2cb052d52c630c8c68a85f3d14a1754af852e0a6c029939301ce192aa56c23106f152a63148b20a94f186468254a58c32344a98dc6272635528e30c8a42a9434cec35b549f82363d14a42540988d25022a4ec2071cf9526e2349516a933179c35c54978f1e1e443d686db0cb212ea9ded3bd0975525627d8d04a9271a346e548ed8a9a23b47334eb58a9a3ad2a48c431009e10e241bc83710ed523e30c8746a91b1b342c186192917206c2d2548985ca4bfaa43c2c70c8d521698a86baa9071a842a78822a90339b42b2547d819a0dca980c56726021ada6dfc6971b7d51ee343868916cd4fee1a593faa8f3079c4b3547783ce259249ac1e7126951c61a993fa92c7079c4b1546f8d0e1a34465433f82ca0cfa7bfc69b1efd51ae016802f278a097aa1ac0cb019a50d215fc2bf28d306d41b8545d822a0bcaa27c2cb06fd5136a2c86ba9b7718646dd544b8d460d4c37d5447837e0342a22c8750df1510e36685850d32210ca10531fa63e2672781c6d10d1a3c0aa20c34f16224c4c4ce5319a63236daa1fc7ad103d50f6a1c933b162150eea8b83af074216c20fec1fd03de16caa1ad3bf04bd4fb69f68870a8674c8437d5431876616c2a17c6bb279321343c487eb279150b679c84b8a8474bfc35e53e38d964f8aa10c84d0d71373e34b8dcf1061507642686bca72b1d1c39d884d26124e5435c541b8b0e506635585da95ef2c5c1a98af6a7b31e1c1785315a6e22132292c49d0a4a1a5c98a4b2f896e138c1f885648fbf2cbc3ef527da7b212ea69fccc124fa34faa0ac05b0425384e1bf8e130d7138ae24d8e2aa8271864646540d803a084a98ad3150d71502e33286eea81311d43235407867e4c7c3954ed19da21aeaa02c3d70b9118562c286290c29500e3848e6d11d1500608d8e66a7ff0ed497d4e2b82361a6c71553fd8fe61e447b353fb83a24a9a9fac20d0b6d4fb6a248b10a7d31a1c3458b4ea7cf06ac06853e38e8e213458853e18b8627e29efc32906391c361a7870ca19b1b2c3a3884d219922ee0f388baa7bb13e427d8cdca7b7046c25e93d99e720bda9e9c2c10c894f4621185dea79b06ac0ed527d8c5249f29e4c4b9277b198417953918d961a5c6e5537b8e2e1af28b3c3311e31434e36586cd16dd000e230800280030a940004e878d463a1a6c5c1a11b1524862f389209e6b1b8c79a48b38bde22ca6d1c2ab1b45003e06e800ea1a303bc9c844e78d36139a08ec0f902393e7e01f90d09ee7100c8694ee59f3e4dea0b6c1a302d93a960738ea49d070ae477245298a5e)))) (q (q (ReplayFast.packedGroup 6 0x78c405876904a53a3604e82910c423a342dc565187ea40bab27c2912b310c268a5882d061159363108589052216c2b25d57f16752d5e5ab85490c522d52b24cb1918de2c44b0dc84d0f121cac5f654578bde2ada746c28b23f50a4604586210d223a349bb961b0a7a515c14582910c8a3e6c5419506a63f092c98f563faab60984aba95350e8d586e310961b1f4258fab0dce8d0c424ddc04e820b05164aa431a84970c95487665c8cb717f6383c90e8f592c35591e3579645ac4a1a0a954c649092e033c23585df21b2089a5cccb8517312e1e6868b87166a52245d24b87a5522134b228789170e2c52b22c84d0f12590e3958b44a8af3e84325945f28ad59061a78b74ac7f3644072864a8fcb0d3c3f2563d8a9a30f2b1dc5f90bde301a64fcc9f069e586a96ac203280d2fbe5f78fcf25aa4582a11cb450406508aae9c2030e5553beae994eeac730c8c0868682ac6f02ec05c8370a18f36041258c4e9d1b01548638e8d2c6d58ce2fc9632a00b0fec20a9004ac6f431c7d08e589d0f15347434ab9957258ce2f88aea95532aa45fd562b8d0e2dbc6e5562585da58cab01c06d018e580a9a2d3450ddd3e8602a883c95532aa47d08a9f953e18a45504aa995522aaaa91c0bb017a18e2a21c68728852fbeb128beea18f431c145962b2a461d6ab1ad29524b61bdc949563385de00cab18c46d092d58ae863828b013a0d1431086912c5558b631c8648ac5758b48fdd62b0c95469e8fd901d046e470a7d5cff909be3eaa7dbcfb709be40ca7fecffd234e090c7f34ffd847208ec7fe562f858a08a2b16d5ff0c8a4d169a28010ac57125c2378644ab731a5cadc521daafe2cb264fc54d18ad311e8f5925b066a456237fc6f90dfe1a7c623834f193d2fee34b921c97332fec1ac8b989a47153469156298bde2582b13c34f264650ac19e539d93f24e741a7950ea18f015486354a9892e191a591d4a91645543ea878c189897312c3148c46ac4b08f41188fdca18f0d1431086910b6619dc2c490c6936326c42a289a2ac47403c8fa823723714cde24f854f266d588629f92a50066048c26552a3a54633a42f88d7ea54732f495192430bde3572951c7f30f5a1e4442a92a32c332d8c9548b34ac2f066c0df9346ab135864b0b9588a8472d1460e8d2105ce508ab0fcc290e562d42b0ec681063d586e2a78c029a7f13ec5bc4c7d9a7e317c63e84f9192534fe69f84fd09f6315ab0ccce91a8e13e46ba561789fa13ec66c4ff5869e0ce2691c54f1a452fbe8cf92d51fe92e365f7835917192e161a9834f170958562a78c1eac271e5c4384107820e042434156118a7e0574265560f839201faa23c1c9288d58360d78370ac0358048cf823b1fe9582e0a8819aac1341143ff90b4a63f1cac1a7931e970f452c5c356079eb22c42990d3212895581695586fe9adb086c6b6560380d603141b8831cac0308e41218fdcabff14f437753eda7da4d72afec015004a01a403783d1086d57ee23b8438956713c427b8ab2997f13c427b8cbeabf313dc629554f8412553aafbc14d086557d63398deea9cf11d4a7340038566000aaf9c6cb0d9a3512af8c35306f11c6638c92a6abdf144c98755ed8a26199aa1fd43f248557ae20a8da0a62f4c5c42e55e98a2210eaaf3d3e50135579696d86faa9a31aaca6855e3876a32d2af0c53519dd3dfe3438f7eabbf13ec679554baa96169294cc58d2531559e1d99566abb71a24aed54f78b061864a7b4ed18d2e3b426dfc7091b7e21c22d4d3050b513d3e30c8f4e9b8713d46e154f78bea53daaeec61d0c322bbaaedc2091bc5380634e8e00abb3118422152b189e252227a7c6b725623d3aaebc7f51095575679c84ba8cc71aa41728662a87f50fc2d454efa9de34d2765c6a1093e153c7659322a9cf0244a7355d38a6a14bc69555d1840e2a1aae7c6ab2b5520de41b8708ab9b39cc990d3212295572e092850d09952aa63148aa8ab93160c307481b8d9a206aae3c2092b8b4c147a755c39d160bcaae0c21b0b950eb623a83ad2a2d52f61da8b28a97752eca5e548d8d125232adfc2c50e5d56f62d895bb80b6083aadcc6bb255a1bea6e1c69b1b8556de0668496ab6b1a1c9c855638e8e4ad6407886f2569373eab18dcea62f4c5c2934e2789f2389c97d52b58d42153495a55b38a2a550aad8c055033556be7ad85b0ab5b16cc2d8934980b64d241e555ab865a1b02ad4c2cd25c1569e29a8b36ab4b02f42ad55a38e8e21bc37c55a187664d4aacfc48b0c8556761628226ab3713b468545b58b0e16d26f5c69b1bd554163109376a9e353c4a8255998c4216e2acbc3b31f2556565d895938c362a2aa62c62129894c0e98186baab2333cc30d8abaa987530c5a0558f803600c41e54d4d8d9e1b346a65231a462563a74bc6910b0e3a5aaadc6cd2ab5378e6f1879105e2196c32a8dcaab1f33fc30d8abc9e031274780558d9a12186c55f4cbd8bde32f24aac1e712a932f62fc8cbcab171a7434c8bbcab1334d427f8cc2ab0b0b9434e83069a7f34fc63a5583859a0de269fc4ff18a534ce28b8d331a8e34fc6a14cb9997213b427a9582997332e42789584997334cc27b8cb8ab0f4bac2ef558589de335aac1c4f319812dbe34b869d0d322f8a5abcb6f0a922d5aac0c53f024a07246c8819aaaff15342a28b5aa6f71a1c9bd557d8a5e) (q (ReplayFast.packedGroup 6 0x30e40e68dcb0536181c3ab8bcb19724dd261cc7110b0e18847c9802326ee08341e5839f004a00ac10581ff068a072c0f1853d18720b543038d332852436431a94469a6717842ef86af0c4e18fc69985170fbe48725e5c3310d5e4cac18685e092b306ac9a3471180460d140f186210e220a6c14f81ef039a43ba388c023068a078c5e5871117be07344ac4d33a54634824acc60700460d1431089588e230b2c38881cb0a7a34846378ca318360d3c1bc87af255648125e5c71100460d1431086911796181ca3b820b25f208349f4935f2bfe582c1e5839f0766348428b8d0b196a1f7c23f863f1c4e34ca951c33106da2e6463e4bcb8c42008c0f183451795147628e8ca6a40b4bc499149598d22145c65c89588e2307343884dcba8aa097c05d80cf0582372a664d3f100211c460f18023068a1c44664820b0c421a4428b8cb921de0a6c3038958a1df515461c4dcb892e1922664c62117970a7414f8bcb0b6531f663e921492c7162cade496183ce59344b0896298fb46ac61ac23b20011c4629e8023068a078c3888bdf03fe30d4ac49345109a549c35d4c358046078c1a2871117be082c0ff81cb0a7a188461a8cb918720b2ca2c4c398536097c05d80cf058252a261acc7d1632586c7074bdf8c420a7414f85b717970b542c5825e95b7047c12847118a7a008c1a281e30c420ecc388958915b600c456b81ff268a4a8ca0e47118e2214f43109655059632e4a2c4aeba31e411411991d68e23072c29e8023068a078c3108c7d18e22c64707884d0f122b6c0188ad703fe1cac388964895b70d1431083cb0036083456bc29d053e0b5412f48298a9a20a2129d2c72549008e1298f9315ae0efc310937700b6161c0119657041e07b427595f52ac12b5e65e8252955b0d3ca19872a84eb092c13a45fd962207461a781d084a7073412945cb89e257e21c3d4fd166d094e01182531a4213d466c8d6f15b617e434c8efc84a7072c01184eb2cae0e1caa38252870f0e1c31081cb2caa590c56b43878396008cb2b825309d656041c3867d1bdd0e1e31085b31b5a4d1c06580cd26f258b2129cc7d29e22f2c2fe85ca8047094c2c38f930c424ddc9a483bf00b6083c0f68691004600a41c38aad15d61234a83958695d7363c31a8aea955b57fc3378a832a0e1772129c2532aea072c5568ca715e62dc46278647059a080c66495d2955b2b2468d8cb70bda508a129c1cb155a094a577d0ef0c1d2ab60e58aef155a383c5b1c8570f724e6a577ce0f10ae1ee454b82851549094e12985ca88931244902844895d71884a2f81c284a731bc5a18c1b069e080c129438795d60e1c310937703fe3484aba8ac90d0e54d4b1f8de3109a5862575c38715923484aba86872ab654d46e5869916d6080c6f14adb987e54a45b1464d8d9e1b4461a4387839618841c3937703fe1b2c575957318de2b6ca9e8ac71836598c1a796330a921ec43d78747255619349914aeb8d96383c34b88570f722bac57796330d0e30146e58bdf1825301630d8c1897bf14bc6084aef9c1e212c955884d0f122a5c1a7872b267a29f42a48a7a870f072c1c385cb0bfa31ba554c655264517f6ab986cb2a7a306c1a796330f621ebc3a392ab0c9a1a3437d85fd26450e1e0e58e0f10ae1ee45758387155258ccb1d4ad79b1e2f7cb2a4aa99c1e215c3dc939d2c661a1c554958d187630ac61c8dcf18092aa62a48c10870f515c5548387069e56e456b8549157d2bae343952d154a4e4455cc61b18d92ab6707884d17da1e24ae98b18954709244ce45cb95722a8c5568a8515d62bbc1a7869f0b0a18a437d886f10e221dc3c487d50f721caca5685caacc730f45b0931f1ae158ce1a79582ac1733d429a8d0aa7d302449f453758dc2004429193752c1558b6adb962ca8af58cca2b4a9b869e0cea1c3c3871535598637b918cacbf053c0cd565d8a6a15b2a94d5290e55596e05a80c105c15966b1a815d2482491437b9214a8b3516470753bb856a096a9b4c0cf26d132f6310965897971a1cac48cbd17964eeab2bc53f0a7a595c31096552cb33e4c9a49376acaf14f40e5862117be517c988560f809e583aadbc0b92b6d59568fd9523aa461912b29d52323f532f665e84fb09fa17bc669564f859a091ab26d479126a51dc0f3836f06a623829bcc0cb26f12f7e0798bdeac87548c5fc55bd8c4216ca9b4c0bd05c148169b48f1104ca12120f8c67f03e256f28e8c24b280d36b60168daca06f474481b82372409519e02d85b0a7d30e8401953bbab1a4f8a866c68721992f2e27d959127c52a7e619835917952a6616d829e870f2a7c54c854927d9078e0f1877d03320e1a9a2c789218f590c60e43878686188434886ef02e6376c1c380109d1b545c0084da38cfa16da6a7d2a52775328e2a7854d1a9d2b6e5ac8adb18664c7c6af4b85970a153c3208ca295b31e2c17849618c52258256bcad90c522b5a5f4c68d27d1052e18f814b064d0a46161822883c7078c14886212c9e014c107858b0b612d5e1638638901703e45b694671b451da619383308e232fdc2f68bea8c8f431c57945fd96ae2d8228ecc4f06962fa2142c34f06f5094eac18e8b0e55078e1488f930efa18843488261068a5934746853d2bfe19dc2db844f050a0a2c9a2851d0022121432384910bfa0db438882a31b06182417c84510a36) (ReplayFast.packedGroup 6 0x25cc27a93af10aa1f244d885670a5e268a446d30f13b1178ea5491b68aab26c406480c50ab6053c037806b221a48f426b9228843b15544c2400f801e02de4d88554801f003c96880b70ce608722b2d2db050908762758def0bc502de05b85650aaa25cc34a821d111a264c29a849b09c61f4c40885668867142ca3b421d816e1594219855528ee142c2b28555016e003c10e80c9018a156c46b80c700da01ac21989d912e6264ca01834902ba0c72063c9d9018e031403688fd06e64a0246bc5650aaa02dc4ec800f043a25cc446899311ae23f41a9940291af14d434a86af138a171c73786f8911b02dc2b2855528ee142c219c0c9018a156c2aa89d912e619cc037806d00d610cc93c91d52246264ca4388750f92353c6f7888c8acb159405b945512e515964b9854d0d5a1aac48081e728b214542a689c900da01aca349340843b25cc4a685550a9a254205bc9b112e6003c05b89390d2a1aec42b87b90aca0dec34a86bb10aa1f246a7856b05f2212c3fa89a3093e370c272819f0e6e08743a4834d23191596768834f121d087635d88550f92212c3fa884d100214bc24f8dc3253e1594272808508aa4e8a05bc21d016e2404768834f11ad02de10e89730d2a1aec42a87c910964aac0f3800f0ce639cc4b380b711d226522b5c8570f7221543e4856b126b037c1bf48e181ee128c272421d92e6003c34a8673126a309449f80b78a1637bc968400faa8e26c44b989650d661a5400786bb10964aaca3d9534801f0324062855b0ce602dc037806d00d601a402f80250042005400783ef0a164754891904324f237bca8b939302e24a14859915701120e6c22e803501aa067c03b87210f8a4e7c3e883dd043a1cda007c0c9018a156c4b986b30d2a01b4035806928f2079c35d8bfb1da2256c426884b10aa0acc1a4852f093e370c40087f50f924f7c6ce929f09ca138c2b286b111c216ec180800f1fcd551ea9289649bdf14fc6f7553d80da01ac8ea8301224554d66128994a7bf01b403593deaa5352eca98552589ea25caa83c11b1ecd53f629f81252a49223e2858973132a399c08d81cb111d52de1758306a95b126c27153e18b8e4f82a54c06b06024432a39c11b039622324b2d473130910ce24d853500de01b4035806923aa448c93c948710de21d43f587c9165e12dc2b28965076611fc21954878d2a4c8c37c83010b8e23f435789c4a8f71a54037806d00d64c8c37c83490c4e177c9ef86b0a8e725cca398554936325cc2a689b0a8e756cc0f39458a8d301bc036854d09be13544e4821b239551662a68966a8af0f049a954558a9a2762a28c54d1201309629a84fb184950ce29c84bca847512cb0992fca83b01bc03691af09be46da9cec6d105ce1c4a9ccc7890da20b9c38987470a5a517278bc2e51e2e0c2a9c8c62305b619129c6c84d26eb1fac87d53498d5e066c33f8326a68b18844d6c3c12191178e2f1899309da26b2985c5d72c5d4b1e29f95caa56f1864ae452a98a7252da875c61921d53e7e06b8f9e9a67189469952a38d1a51ea783c6ad065a3c1a918c68728a148760319398a40b102401d80769f073e0c139c6d304e209ccaab4f838e8e1cec3d893092aa60dfa736c6891f050b662b28e6d26450b4e16c82d301a1149e24f81650a4d4646078941ea31b4e2c07e5185a61650e28b5c507269d44be15c9486a1df0aec77050bdab860a126a7c5370acd327ea39864298fb3b94812965120892f7e94992790806410a5e5c34b06f1038633986750225029607080a4970f55f459d4b858b120efc2d8400181ae0002405d12f217a4614085916b231a068c4054a9f8cfe19c41904961a7161c8a3abc5d50d051c4624e84ba84a72134918959083c711a424b419b8d5e1782085d1852cc24642011c71102163e4c1df8023068a078c310869121de066a0e4cbcb0535066e0e58023068a1c440858f93078e18849bb820b1ebe094c1df85870d22583c0b9819b2c061abc95296448337042c7c987110a7e008c1a281e3024a583c0cd81cb078e18849bb820b1ebe094c0ff81b302c213ac0e488bb28ee079ca4488e083931c4401183451ebe042c0e486350c6e511a0e4c7110aa6042c7c9853f00460d140f181252c1e072c1e3862126ee082c7af8253033606cc0b084eb06da07240ff83bf25520b2ca14875728aa31f44b08b871a412586b2c89611c1e17e442b8c9f0f7219041bf8c5c92c32e1454f42538662049435782532c21042e0f181cb00460d14388810b240a2f7c105820d0a7e3d7c4b096031a9d481629f812502ba13424b0c1cb12c2008c0f1834502162f7c10587111ebe083429f8d4e82171c44011834503c6188434883bf021643beaff938d1c4f113c008410b8e2214fc01183450396078c713810b00420314b0193472cbd042e0e58023068a1c447af862103c614fc1df8d33078e4a9401981230336042cb0890ef019e0b54413829b027e1922877d46904520c72713c1cb0e220cc4b0781730a7e1a4431092b7004534ce2c5820b0b652586a3c947703ce58a44b04c39a8b62f2c2ee41fd83fa097a5e5c63704bd1d5e31093770c0e0d1434880910eae18849bb820b041a0d14198965f0d5e4b1c0199625037e04446f98a831d2d1c4638885870c42392c7c9802326ee08341e5839f004a00ac71692f904160d140e581e30d22))) (q (ReplayFast.packedGroup 6 0xfbc1fa83cd204d3dce4ab8fad09be406a4abc6ab0056005c7e594d113264c3c1e785711ee6255a7e5c0c3017e156a7dcc8cf1376005c0478029011a24b410982071fa23ee419a8fca9fa751bc7e98988a8ef030c05f855ca8e70cd48094fd38d561b0419680c10052089c7f080171fa540d681a85c11fc151be0608017005208a47f08fd3846a084c7e95469818603043338638a057023c7f88091205640d430489d12836270aa30c62310cd51662f9869b28a1286ea2c8a1b0a6a285aa2cc5370a723082a2acc750a6e28aaa28d52b21d5511636c90758bea41d2527c5370a6a293aa1ed43d0a6614c450b543d943214e460f53f5aa923422179c625078e4fd2072c29d01ca4e4a174c34f2bca0a1208bc2e9022e0bcaa17c5370e8d500ea99857ca7c337347b783fd1ea54bb6976865f0b4d1da637286e721a203bcabd86650cda1a3c741838f29f61da29efd4fb0bb94f763a68722a747081c69d537f8d3a3bf48a5536f86623c82626c0dd189929f65ae820514f94d0e103820315b94d062d3932b8cbe0bc238ec71d10554c36348804d042607bc10886e70dc61df4303829aa5a31a443498d2d040e2d2283bc61d20ed4a169b785a2a503037490252798d1e1a4c6608b33023628ea40dc6191035334666893dd197520ee027883aa4e71a44349883aa3eb1b943718e2ea3ab3f9c3214e2f891e38bc14a51d38926192a8e3c637232146a631b8644a31b1abc1935173840e581a8b7c6a72b81448e44793b10c8944361a592a106f20924a59409d813a0a7a877c6d12571363634983451b1942e61029382a0ef082443d4869803621a283ac20710f53ffe31285b29fcf11ec8774fd7ac4a4caa7e3c21b296d3ece7d98fff1fad3ece7d98237046645ca7d9d165047a46a278ec19f034644a2757c6970c3a553a746c54926b91efe28384d0886714fc21943b9872e11143df83b8814b01240524e6f953a081c5394e3f9d1a0e840084e0180b213226dfd0fb09364c3219cc35905d60ce25fbc53f099d2e5604782c123212d9e90585c323552cbe339961c951b32845fb835917290c6e0f6831b1d5d29c6160825e93b311ac1f549c9938a46048fa8231237127164e2823f046a467a4e2d16f047245824d8d2db1e55268e078857c932b1a2c29c8746932714149874985930a471c2df91d2930b170c2e0927292e7245c4b3c01d00fd2596101820516cd25864b08aff04062a324b0c207040a29c20f9c04d03e5256e83b80d092a308dc844494d807201da49fc22d04520c549a14939882e100488d490f921e10041ff8fc6921f3f0c201915892030abc3e848fd883a385a47bc39b08ba0f72478c03500ed0cee175833a91bb021c042907491af0134109820f057b18942d841f583ea0af411348d39aca34dc27d8d76874f11c41d382fa919703cc212807e9187018c032830a8623188c18848bb9a7a141c6b5488f858a08b2446c115287921ee43d86512a9521eeaa686b890f3046c29c942e90e7151471f482d858a3eca38dc71b275d203e3468e008b7b203c2de8ac714f217bc2fa8ac3158254140ff8ac91c1e21343c4872b152d203e2de8ac709ee13c45588abb0bde17d456193451581203622a84828b7b16f4406832d15152036564880f101a20b45619325156232f42fb8ac0905b17c49928ab0901f29e417285bd0ce21aac56185eb04362b0431085b303fe0cbc55292fd105a452a406c80d0a12199c35f8ac30ce619c42f58e2315812036558850d0be2199c56147d780b655843a0c223041d16f696785bd0a1a2aea2ded2cf0b7a144c55f45bd8d82126c53c86ad15160b943558ac3259e13ac34a8ac90d961a342a685350a2a2ac441f8b2f0b7a511237cc4f51b7d178e29d848f2769173e08a934e8ad7123caf445678d3218a437c45558fae4c8a219d2a509910e0e3cf887286ab1e4439543098a661d1a149c4f1271a383a10ec6a30611079e2e385c12455026e1cd845d00ce02240cf873f28c205dc9eb93e508861bf40b2809a83cb06bc9bf416982d2258403b40c9811e0af406840c7806e1d02062c3830ddd02de10d85ce816750e402fcf391ccd003e4b9800f016e017c469854d11761a6c2858c25118501ae1e086252191017e00780b702ba13ac4b993af10964aac42687eb03ce0324062855b00be01ac06380b280d713ac02f8973275e21343f581e7019203142ad806b0167223c4b3406ba75e212c955806f00da01ac2a6870917f648a48db83490c4e4f8418e85df11e1017e4b993af10961a6c34380c9018a156c037806d00d6017cb01821d28a221e448088dd1e3a2fec768910d245246dc2b582b308ca0d5426e93e103ca02ca10ec973275e212c955884d0f121a6c0368069018e25448a581ff289a0b2c5f740c780da15342f18708816f003c0ae800f09d60324062855b12e602dca3794551196031c2198992818f2764350887b00da01ac02f85350936159c4078811101a1fac3e992ab21f6399c27284e30e120114a3988e106922534149831d018d003e2aa80c9018a156c4b9806f00da01ac00786cb043a1a1c34b888d1c1e212c955854d0e1249e48ea9123217254f415784dd27c203dc0d2812f03ca23da446d525043b25cc007854d04390a4e26e86a10a9a1b2c29a8567101e20343f592ab03ca43ec38483950526365a007c00f111a) (q (ReplayFast.packedGroup 6 0x19a4332866d0dce188c31f85db13863d0c79d83ff08063cfc6da815f0efa05244df832293870fbc4b549bf9dee3bd414e49bb8d1e0cc44c68f0f1e1a3c5420192c51b5d25ce4b989a112ea0fbc348869307923cf24b9c9bb12e626841f789bf051625e474c82411b6926fe4b989a107de26fc70b8db4937f11ac1f792eb130a09ec4dd89a107de1a4434983c904823a624ddc9a107de1a4434989b187923d0a4d0c9a1081a103c7bb815d1342103c79049a192ea0fbc33486650cda1b9c16d862313423dbc6e6898d0c7e4c343be89730bb60a747a98ef707e63ddc0af81490645268634782db07ea26841988f0f12e636ba4d0c40b07ea25d41f786690cca19b4373862313423d246dc8f4d0c7e057c986877d0292176c1918ef7053926864ba83ef05aa25cc6e0863f08d62684975803104be26124d0cdd10d221a3c13f828b1b5236842cf92f51b7a18242fc8d7a931b1a3c9b749858062007479a497392ea0fbc16e807f003a013c4b989171e7925ce1f7897505ba01fc00e8985081625cc7b4815f1e29261648b8f6e92eb25d4203840508123ddc6e6897d82be3c824bcc05524e525d61f786910d260f247a18415082236d479f815f1e1925ae34886930791256e4ab9181237208cc807495792ae08ec11a8fce92af45841208fdc92a325444ab8f8b04723e224abc23b0486420a4a8d09712a23e424a4d6012c4507c619381f104210dae1a7835316f905de7cb81771f4a08dc861417786d608e47ca40fd9f6605dc07e493786a65902494cbc118520d2c63f41779f6608fc12082351fb503f607e817692470cb418e48ff8c9623ae07588c9809e01fa3eec40724e91e0e00d8031079d110e29c8cf0801b255c0068923119223fc1308017005223aa006c4431192098447f8957002e00a400688eb129100364648261001a23fc4ab89710d0e0b3449487830fba275c1a790ee8f071b3c30d86db0f0609d4a62897c9193244c006844312ae23fc4b8893d12fa16f446082e72a0a07fc39587870f224fdc42b88c9110a059454d898c91930d140e68f5f12da383c4c648ab929224dc9a2894088873ccc47f826b0652255c00b808f0052083ca8288ab1386232449182030885255e2f7800c921b25ac1a7890c929f10742d849299252073445649478d0e4ae24a1c49b09e212e2496d2a726264a82494cf7b1109247e1e08e5f1cf1241e29d85031c6922b64ba852f12e122ae00685f50bde22aca8288ac91ff00342fa897891f7022c0478b0091d7083ca8247dd9e9616f23edc9b11ce5093e0158027095100364c4800d018600ac12782fa88c70aac90e436b8476090c85f424f818600ac00692eb045f1aac99240b58cea19fc2ed4093891e144421c401f85ce42f2006c00d1312398ca3b822f003e02fc06180b50182256c11d824f06e60244047808d012644c48cc91970a42246c4a1834b11d5024e117801f017e030c05a80c112b608ec1278f37011a024c89a84df21d1024e79b822f018202fc1b9823b003e030c05a895b012643d426f91bc849f030405f8373011e02348cd91c1012644da117c32b115d03f611d82430482457a04dc0d50ff102064d0891a801b00347318988801b003404080c3018202fc00f80b512b64b0435589888103003404d822f01860304040863901fa40aa126d2bb261d08be1268625018602d400b802900fe3ccc1178515264a327c7248671258a235a117c331045d093606080b5115e0b82117c0c1017e0dac014822f11fe253c49689c706962d9a04dc09b018202fc457836a81370034048808b011e02343ee84630fb623fc4e8894f1e6e24b447d834b1f7e3fbc7c690151fee3eb4126824b049e035c04d47db801a030c06087db0c72188432240fd8182030c31c8029045e03f481a47db818218843ed48fb811e02347f894731f8103f62e180fc8fb7161c35585e111424dda231c7db08c523ce1738ad888c71f74231894e8fbb022c047826b0c4a0d0414d446391fe24b41a58377003e02fc06180b50182256c3ee89c706622d9a006c00d08c61f6c4dd85eb138e1f7606180c1017e007c05a895b0bbe189c3ee48db8cea4e123eec8ff13b61a8c49688af05d2253a3edc0b5002e01fc28a873f82b24b3a231c00d13121ab405a801700fe14549984443849645a20b5d0ed0c8500360b5800d018202fc22189c7139a248c195837112920d3c0608017005208a41098fdf046a3f42221c16b001a3f4c2e185eb018202fc01489bb137e247c1958371128e0d3c1148fde82ef3f347e4416b801a3f4c07e85c312f903f60608029045e02fc047808d1fb23eec1ba8fdf115e024e19a890711b60d4c4994081818200a411780bf06ea020447d89c313ae24a42e183591fbd020679b80c1005208bc061808f0c72020404980fd0b8623cc4e68359124503f67ec86091fd5024e7f78609203d02060608029045e024480a8fb11fc6261418088f2801b030405f800d01021abc1ba4081801a030405f83752b562622006cfd300ce02440458081011e02347dc95cf1e6e3dcc4ab8d9f01fa3e9c7c38fa91f6a3ec429084630736110c1558521066a1f743ed817728ea4e8439f816d02d6024c006881481fb573c4d38f371ee616ec045808f011a137c7c78fc51fe60cd481c87c7271603f40bd814f1f4540e6048903907361174015801707ba) (ReplayFast.packedGroup 6 0x57f43b44167835e516c4ba40ad84823c82055cdff0ffe05e40bd81751ced00964b980ad01ba009405586911e4e0b540b381691bea4814393876b0906114c22c84571c0a216c7704169804a2df40554167815a098406e87f8815b25cc056410184c21fe2056c025015609ec4c280ad1bfe0404a4d8dfa820318fc706827b0cd238246f386911e4e199416a860902020c146fb85db0b7e3bd44e08337091604c2080ce0d035606bc0d88ddd1be2381437b85211ac102b6130809a815700941308de101aa25cc3fc40558ac61c2a012c28b015a009402a83ef081225e474c4055804a02b4055828b04fe3a2404382dd05aa188c02a8179031206547308e19006e03e4037847f0116018432184791fce01dc6d883611d063aa4390819d1c7a3a5422c939f02021f440b38357025d0156012806f015a02ac145827f1d12021c045806102061a4c16a84451c3200dc0b4801b00aa3a640d184791fce4c2c6d88ea91d0a01dc0ce845905524e9a0d1ce891d624bd422d8e9f072e0b420b4c2dd27250096056847f01560a2c03881030d260b7474d83fd088e3ab4012843502d2068c70c844580a204aa0d1c6910d2649e42fa8a3882d30a2c74d82d5015602b422b827f1d1201840bc8189032a398470c80f91b16322a012c3fd0516022c348869300aa111474f83d11b4e00940bc8189032a3f9c7308e191d5203e401b8521034605a2223c0ad08fe54020dbc1b70905111602a86910d262682168c80d0c1206de3f18447088902b6145827f1d12022c16a8ea30c7e06dc4b98eb1055a02b474d846505a102b6145827f1d12022c24440ab851609fc744808b05ba0b5405580ad01ba3a8c31f89731d623164168848980de11ac18292f509123a0c0d58e9f1d523a545008e6085a33a6431f8eb11d5a3a6c1ca8e930b7e0b443e6806d0eaa12243198ea90dee322e0f28e9498b3022c348869300aa4e4c1e483d109160094a234b7d84f6261434886931603016c1e849c380b204aa4d0c3a107a119ae37b8cb6866f1a4434789c719c617d466d41b78c7e1a4433486650d260b541e4841d0bb606dc114941505a33ab411d8e84836f1a44349801b066d04c634886e705ba188c6f982d101163ca2081c1b7029e06dc09882db05ba1a449d48e8f0072040c01080271be6114c08f815103b63c641e7c55f091a1c2c78a4103819a06dc081869127523a3c0988021004e00b416a8e83037719943368321044e077a0dbc66d0cd6270c0dd81450d224ea409881bb0042009c6f989a1139a114c0178019036e3a8c70c80371602114c348868f0d260f3c74c840918b248120dbc131037600840138df313422734229868f0d2600e40db8b7d12e601dc62cc7270ed652ac28b4b7d826200e42298b0187de275e75b8076836f06ec01080271be6268416e86231ca6275c7a484df036e3daa4ebc4790c85273606e815d1e29268634786930916123428b41bb837604c434893a91d4e09047bb498d834a08cc798830f1d911bc63479166837704c4010802705ba0b5416d81bb0de20344336866b13851bc634786930916123465c41bb89d61a449d48021004e1b9413081bb0abe15f4770847708a61bc40a187511c3238c401c870a8ea300dc3858f4909ae394a385c0dd19151bc627580710d224ea401681610266089c74781df84663ae20ddc68f0d2632e41f78691275219b433581bb0226050c0a48e8e83774f340bc81890ffe37840a4c68f0d2605240dd84ed09ea2d3a0ddc1490d1e06ec96841498d221a3c0a492d109e2081c6b441498d221a3c34984ed09ea4e8a098c2dd00321bc403f82db0d224ea401080270d1e0b5431181df0c86052431a80d102621d444c6870b06623a3c11a8eb8931b190c0988635005a1994336872d131a0564190498d8042009c7414751833a16ec1f780f51ede263472d82f9025e1d443e7870b0bae3d4c22b83dd09ae0e547bb842d1e851c2e332866d0cd6463419181b50b3f054c089414985aa188c16d82dd0de2077c321802f029207a623c82fa82930b5416d82dd0de2077c31181e902be05240aa81b71e36391c26f8f0e83d30b5416d82dd00321bc40ef807f0d221a4c0f5843083bf006403f869127520084013802d0cd21994349863f084a07a4247848b085e176c0688229033a04c40ef8f431d3208d475f41df8d224ea407a81df1c7a3a9c26b8e9a83bf19a433285db008e167c4c68f811cb63d4c76782f900c604bc1ca81df0b8e4b9c4bd870a8b3f167c4d089c7938e17042e18f56938f3b4c2df8ec093431a44347869311a608d476446f185b60b7416a89cd1b8225cc31f8dd11b9a271c34893a91b4200640178021004e1a3c34982cb091237244d083cf1b6a167c66f8c5919ba32ec37884f1289926860998021004e1994336848b1d06511c190814f13412736349869103d611fc16d89c70266366c03182f90d224ea46d080f50042009c016862304c236d40238dcd0c863f9c6e481a7025e1d249f28d931b2a09fc6d4808703c21c0c1ca82351b724c2c6d249c78d1e0cc46d741bb89e22d820dbc021004e19b433592dd037606dc08949a18042009c336866b1342270e0d681ab022526ee39984829343076c28891f492eb19943368135064d25ce16e83ef12ea26844b989bb1ede3cf47a48403119237024ddc2db12ea26844b989bb07de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13ec6ef43af875e113a4c2c20705ce4fba4bac61919fd25ce34692b892cf188c16d864a929b195c95948cb9eda169a42dd21523ca0cd48a647f98c46192a3e6c09108e63b723b7c6eb07211da62a68d4a8ea30b6c1c8474fa086411c37b901884ab01b412a473d8782133433e93528e074b8caac46f184960ce2373c627299a0de2372c53f099610a45fb466b8bea35aa2eac1bd0ab5122633f8671063d111622c81a90fa10eb61638ee282db07b477a82112b763e4a010c02102da1da218ac0bb044d0b462b9855884ab07b42444021804205b612a86e71f09008682c802120d500e63048444805b07d4a14829c804300842dd82d0804309547c2802100da1f32010c00d04aa3e14010816d1bae375401c823b04820b4482a905320b653eca1481ed062a0c4c9d28453061a00b4244905f081e0eb42a89060875b4174836847707c219ac8344039801a05b415d80d100720b4612a8f850476090482a8ef520a500e60b6800d066e419412a8f8508ea418c23c90612a061f3c393847b20d2105416883ad20aa175403b82551f0a00846eb8dd5007600e482f9053285207b424483190de10eb612a823b1f090e160768702805b00341d6905905a241940b68071070a0c140169060870b3e141d69059056e1f321abc4031d250cde07987f8804300848308337005b413c3a8905a804300b482a8337209e0084180905d04aa3e1437282f902da416c1ab838520b11b9615c823720b100b612a8f8500420be4016872d0dc9061e05e92ea8043008423b9069066e413c22981a708d6419416880f5030e11c483180892439008612a8f8500421b96373905880430cdc82780f500420aec15b82b9056a41b482a905d20ae41ac2e091490ede1d3c6cb40218042009c0b6873c8bb3174c2ec8682830f216c150802d044e216c372906d0566061a372c6e508f641a423c906110b60a84016825f20ae0aac82e8e750de3137c82746e590b60a840108027005a05b4068825f20ae0aac82e86f10dc91d5e2e8875690b741541549057054200b412f48158d5e088c2ee45e585da1794a9c47f98576507a168c0dd05a105b6168906b02da1f3611d9054879f1ba432543ad81b60b420c3c3cf20b905b612a906b1f0a032c6eb8dd503620904121906920a6416c82c88a106260c3c18682f9062a413c82e81ab1dd64144755827b0e6e415c3a4874f066a4e2c0c3816d22ba418c1d6906c8eeb108c317476981de41623a8c4d702ba419a1eec06d06321a0c1d2810d254a12a21cdc39b07b91c0e212896725791bc637880e91f091bc6120906a8dcf090c83546e5a0b64e94829463380d203ac068451d810e0aac9e54489874a3a72231d2eb017a01fa223d4e900fd11161568774879f0c3c82d4393884223221abc23920d50cde0a1905a85a33e1412ac15920b507e6ac18e8b2ad1079630e8ac883c331dc1a78c2283bf2a34624834b17c506ee5ee8c9b0696310a0d1c1a317260d645fa41a386a60d3c5bf4195951a0d4c1a78b8082d32e6428e416782ce0d3c1b583531a7d059e5c684fb02932e441ac8bf2826331fc64a84fb194d04ae01881f92b7a0f42081c0d908aa26ec04a4015802a04ac098815d028637146cd84d709aa36e46e4806f020504c600a8daf02570b6c095813102b61bc2098c2db0d1e04ac19881411c8e01a426b84d51e1e3c6c081c1b1020504ae0ac812b02b63c62095c069028219943368e470642135c26a81af1e1e3c6c081c477026102b61ca8e9281571bcc00e88ca804b1a44153401585b61a3c055833105f2005413f808b004a040c37286650cda0b7416a8261029e05740a180ad0abe071c0e6812b03ca0c9ca7d8453091a15f423b87511cae26347988f6901ee0374774808708c504ae70f8e11025605d470a412b83c20be439b874927ae205409540ad815605740a78025015a0524719412b9c520c3c1198e1a815b02ac34782db0286057419882f9002a09fc012803900c20b7413081491dd2395c04381e101ee2634097874927ae1c0c05690d1279a06bc73d88151e6102b61c986910d26027c1e88f3f072a0e5c7a692f51eb902ae3498103002a02b413f802505aa0b6c1308ed903c238940558179031206fc73580f906e23c2440a825516d902ae00a808b004a00e416e82d505b602ac0a28361035a3c6422983cf03b502ae3498103002a02b413f8ed90116009403882dd05aa0b6c0b080ab0af6076c0d781bb0203006c9c940ab9c8e01c40b081e1010e01841308f15139a02ac0ed93cd033a06c40d78e6b1e363c2422c82ab28222052055c0610ae63c6c22c81010e4202aa080cf1b034e021c3e884df05560aa4156941d1e1e3c2479284791d0502b60ca844481571a44349894d240a0fbc1e48f0c802b009401c810305b625cc00a80dd00ee1c849cf80ab1bda05747018149039a1a3c19882f9028605d46ec87371bb902ae00a80dd12e6040200ac9730c461b9c01281ff053a040c16e82db04c202ac0a8814f0276059c00a8179039a1ffc0a48e02802b1a4c09580150159059e332866d064207d40ef40ad835e3acc0ed848d013637fa055c0250156090471b40ab92e6188c373802503fe0a740818261015602b416d868f066218fc04786690cca1b9c16a862302ba050c0b383050bb626fc0b483371cb63ddc26b8f5282d31a44349848f0916) (ReplayFast.packedGroup 6 0x27de29a89f698f728b41a78a1a98830b9c1038e36945b515429c8535145930e660784fb1825308e33f82ef2b5d28766f9864493f3186468f48bb98f218a463d48119a1a292c6628cf68f7b318c58c8879145105fe8c2817e8c17504c648401f8236007a17acf3905e91816198894883770d3c76841a3834606ea2f6cb0d184630dc50e8cc5188107ee33f86750cf61a040fd8c3883ef42cc04d9042800719fc33a850b07d2000c0fb9560873b127c2a784e286eb0d64384425986b21f8208ec69b093e151435b95d709c5000e08e850b25d611dc067955f0a1a141c275860b0d0e000c34d8259195a0b8c1ea825f0c09096608e85070a16143497583750c161a6c27580030d0e11dc067955f122e0b8c1ea839d0c0a545412c439d823a141c285850d00de4bac0618e750c16127c34d84eb00061a1c36780bd07d2557c48b82e30d0212ac1ea839d0bda133c1d987bd117618642c185f325091ef603789f8873b127c34d854f09c61ef442a85f90d6d000e97583e90b7602f4061955f122e0b8c1ea806f0d36127c0018cd51ae6153c27187bd10aa1adc2f989f91acd000e24f869b0d0e1b3c2a284e30fee1ef4400884310ea4a7c1ce8d1f267a000c739460b89d60f543058d711b02127c2a286a109c61f4c4088e408c17342c037891725d6030c05e83e92abe13ac66389f92546182a663c6a11a41182e2a2849f0d9e0b8c1ea84e30fee210c2c18d128c0b127c367854509c61fdc4008843253e181430591ee86eb13ac1ea8375198e0f5434d849f0a8a3872663c5451a42127c35084e318de1ef443a9323069e306a1bacd0b09d60f541ba8d730a9e1a5c24f8e1c86eb4bac05e80c307d2557c48b86870d9e13ac17183d500de1a6c24f8d0d0a9e138c3fb88430b0627e4682411d9cf201bc28592eb018618bc23b80bd019e0fa4aaf89170a1a13ac08e89f9198e332c6668ccf0bea0dd24fcc67f0cea3e4ca8280230c420f1c9c985dd1b1e1924b12802d02d90476283811d19f10dd64fc92890c12097c8f6411d8a1a142c48b955f07d24bac061847700de39d473c8d61017a13ac680811d252227e4203841524e22324825411d8a1618bc975847700de143448b955f018639d473c83e91ac2340406680bd019e39d4285867f0cea1a04255825f1d023a8474483751b223a4c08e8e771b393646a808d9086eb3a042758ea11d121a0425583751b3a04747498d912a2a39ea6cec1451b3936466c89537014d3a068628e8121b93a4e8558e8121293a2689f91531d03182467f4e7b9c1e212c9558ba92a8231926b0c06f1ac613ac33f86750d0235842f684cf076651646ac9505078e17743249625285139e62838e791a05328e6518d629cf3153467c4e77862e558273ac121024e00ca3aac1331fad03c607887549ce71a84a7142758c3609d2735c5f522e5060e29c81829cc314dc0c04001834200026e8c2371dcd1d0e2118742972b142c6e848738cd221ca223c0eb088d11269c4844891e3022ca8d431181aa23c2064c2db062101b603680c89533188c54c48dd81062372040c1af01e20b1ca738f9b0eaa00347b2808d1d024b0c7be852127023c14370808b0dba2e5414d8f1101023bba72fc0e71b4d396e36e8a8327e2395e07f86449b9f1a1c6e74dcb83de372a37fd35d0dfd37ae3458dea9ca71a2c7f64e4785de58e271ec62315ad38de30c95c49bc71a346f14e358d16525a40fc619103d38ce29c949e9c63186cae34e298c3a4eda54cc341153138962988f00998b14e4a5c43a9873e0ea4267474388d6362a398cccf0a9a3312071c0e31b4d047639887430239387e02b932e9c3706d47594e198582374a056c3f5015924be0d486f7125d385e24586210c6a0f84a63495d92ba4892439c6710cfe19dc4394e158252048c94c42c3858608b269cc5f51a7138465c0829e9c1b142c71a4e05a9861d1a701c4990cfa568425b42d98a9a0b626c6c6231b1902de2f880b69bff1e5c1834dfb8a9a1f6a6fbc5f70d520f5c2c08df5843617326f8c6a71f8d37b61148ef50b1616ca6f3c8fd0bbd377616f8dd98c42474a6ebc62305b62e0454c4dd58d56506c9609377058a2282612c69b1849217e21d885f0871374609383c3099902de35483d7016d3706350834f109e4b6c9914dbd8a66059498b4db18d0e4f8a6d4c58122dd369634892d28eab11bc1d646318eaa18c26cfd4c32a61365e2f8821b239d1d461a087509243046ca19417f823614e40bf417592420ecca4c884d2732212a087c10f02e9365630c861d1555065e53881969b2747543254d8b8af6209a6b4c36d2421352e28292ce9a7f4c9c1834cdf8d3a23d634388f49977081c2d247458da20bac42145a58d1a1d1436d87810f221692653c61d041220643c485a5a6561692645c1d11c1d31863dc828498b33d647074c4982660c9a5f9c4890bb92e6627a93ae97270d3c3844b818422084c311946c96fb00c4ab04b6d8cfe0bbc1768f5b26a50eae1d592ea951b038c0534a398a724f6a07cc34b06b23182063c0f9018d280622f8ec48caf1cec32b85a28e3b3f1c38e916e8bdb17b42868d2090e70eac1f445ed8a76343437484c31a0613ac2858cb70d3617b435b88550f9221ca2f6c5f30bda34524e6c5f519bd17b62f685b10b0e346a4e0c4750eb526866518d749197081c46582f6931b)) (q (ReplayFast.packedGroup 6 0x3db6538829a8fff05ec3ff4ce38a7e132c253961692b314fc26584d1094e12944ac8ce29ed70ecc7674f6987663d96a2e880e99c7338c1e64ab589ea2ad27aec4f5165920860b081bf02711f8ea228cba8ee71a6c47a4245840a4ecc16688210ee60912007c00f0fc5061e00781868737003c1cd4e1f801e387a50ec00f143939d60078e749997003c6654e2f801e38ba3aac00f0ea92aa60078aa89847003c6114e15801e3852078c00f01e1386e0078e1a9b27003c6c94b6d801e2db23e6c00f0f993d6e0079298866f003c19b43ad801e0eb27acc00f2c8d37e60078df88867003c2194f57801e471a7a6c00f23e90b4e00782d29e93003c8c84f39801e3f9a79bc00f288d3cc600793e89e53003cb104f25801e589278ec00f1eb53a0e0078e829be7003c6f941c3801e070a4e9c00f13a53c6e00793069e2b003c96e40d1801e0342019c00f00653c4600792a49e0b18741048ebe86ab0d544104f01823602ca729c6191965165629c8a368b2716542c9859b1ca53be61a5837a8ca7390c329953099bb081c2c082e529c24f62660ccc12bc63372777c50d261d3ba65948ca9023628da4aac6d117fd003e00789548a0b11fc981409382364ff2037c9930a0a19cc9a74069868a0a5a007c06f00d2024c0074ee18742445238dc4f10e3614e477045958b2a390a734c5071cd13b9e29d93b49dc714ec2be4ee189e243ea76cc4df224d3b4e11e8fe49aef0e848894ce380b256c233dc67b1aee17dc671467b8be217ac66e46758cfe19d433d86810bc256fc05a44198b0217dc20c42458bd60912767c53f09a13976074815b11921342711c6710ce614247114acd8c42143472447dd8a161cf2231c58b03da16ca140c2e70f121cac42181ff0afe56f20b6c4f509e22b3203cc5d725d61bcc23b807902b6500a03cd2eb017a175c3798649019e118c03c86f325d6033c05e80cd08ee1f742eb864900fe012c22395cf0c861ba4140862302d929f69a18a7c82db05b422382f9004a175c2da877d02b6356c2688cb91df2202e4ee880a8fbb175c03f801902e21924231c643039643b2153c6e30c85061e04693e680f3118c00d818708c6006c03c877d0bae00941128329054e38f417089170c910a9e48b8d8e830f089c06792ea82db013c210807f073e10840c34025809a07b4012807f017602f4778816d11320a9a18ac3f50fb90726936927b07e24a320b6c04d03da009403f80bb1de205b430380ed04260a9c2d7820f0efa3a040e4416d809a009403f80bb1de207b40b683149b33020c044907a931f0594765402583da0094b17804d0426263c10786250c891cce22a84810e660262617c6230529235e29d84d08fc74a9426747c7a3f2135c8fb43d189ae135490043a18742137c26a924e8743494426b9258873739d4266431b893e31ca17ed45b0535009601281ed054f0134109858711ad040eaf387e2804b4b140f68025131e58bc32440259db20a9c0348025001a01f408186af009a10840b683bd2c4a05641908e1707590a8e51e8a4926ae37aa0b6c1ed21b2084a081c025001a4b140f6804d00d23b4c10981331eb500969628ee7004a448496281472471009602681ed0426516c01240df807a30ba012c3c1077a07b41d0962f0b76040c0b683ef084205347738ee908ae4b14151808d011653d401290bb223e441487e90f120e60e6c06f803d04ca05ec6cc87c6804b013401382c5114207b4b178025063212a43ab42a3877a0e8416288a103da58bc2e8810302da10847738ee9009a00940348f5b05460c6c08680112c8d0a8eb1785d10b76115c03383ef1cba447c88290fd1dc202241cd80df054643c49e393cb033a0bf478e43a182064b14324416d83da27040b68227019e1d6a0b6c3a103da0f44771410383da013477a942904260f441de8ecf009a3b9ca14814d03da084c0b682611dea0f442e8828b004a040a4b6c96d1311040e1f78069028203fc85d9073223e3b8401e90f102f6040a774d11b028e48aa773c42d08423b9c0ac922a9dcf135c0ac923e9dc74f141144ee1877a02347ad81112c8d3b7626a927e9d9f11d4a8b43d18d5e05342168421009a436476785db0dd219f42c684cb07a104260848e9704253b6696281ed1da750a411382c50c913b3e76782a7809a0a9a767d0d908424322764c1b10af9130626092d88f0b123cafb44198f021e143cf85a7083208cc2e646c3865a1ab43614ec580a6084a760cfb720913afe34685390236532275bccb119e20ed46874eb397420f5c5e84eb18a9e35aa755cf590d6d3aa695392ad28953a9e8bb823523590c5618a807e9d430814ae84e9f89e22d4274ec0870106423a665c625199634cc7ad4e9b89a613548884e958cea19fc2ee4d7babba2b9c30d8d7a9d2718742de4e89868a2922740c6eb2a0a0a243254e2f8dda1bac2888e2e9cf707fc395483f89e6127c2a2883e9cf30bbc1284e778d3e15249914d3f9a7e0dea40dc689103538de34393949c3b24dc6064d9d81d2034a54dc6990bde1ae243ac23f109d06ee2a481ba8f87201c3e187a710ea2a6a6c8d12f06e1358616383709997332c2d84ccf944a0bda0bfc165023605fa665cdf9041a16e2554cd332b5d289658a8a25023630a2000c17b0001270e97c89c295372aa454d4cc7982614dc50a4c7b98f656e250ec6eb1439) (q (ReplayFast.packedGroup 6 0x13d4335413daab604f41d7856909ea319a2b4c68706fe1ec43d787b70e8e4aac3e4931d0ad2529c61d43afaab61a1c37b84f508fa4ae41d7447da94e153c404413daab61a1c09e935d23de4a2c8ad912b24e221bc39b87470e92180c2cd861e827b1a6c09e854d075f153c640413d85d217d43cd405d8bb2089472d850b0d5e003409e864900ba176c21c8633075e11f202ec223044a0f7c1f085d31cea37cc478863309c608441e1805c8bb31abc00685dd1d2a19f41938b9502663d6a09ec6af001a04bc11285dd0bbe3a540f5867d064e04f42ec4943803a545a474c00d1be61fe21d8c3bb07611e6e2a68c368dcb19f470a86e48bb34f4420e84cc89c71a4c7888f5883d71abc5f9412d83d6088c112812d0a861d3c00684e30c4e18d410a839d0bb21e6c7f8869b0d762fec42a8f8d0cd61f24474479b817200347178511039a3b2421884390dd2369c01282950bdb38f49bc45d98d3611fc2478ff117f619aca77930289c71d3c0f58225025a003427180bd019a122c32490ed1e29167605c816a89c704b400681eb044a138a0f5c12d0e9e00347da859d037a07ac31b839c83d716740f5874f1f6a003474186488b3b1d3c7da812d001a099c272c63709c706c41cecf850ab507ae3a78fb5025a123c96b412f8916124c068412d8e9e138c470839d03d604b41128fef05f21a6c35d88570f720d241b8955b033a30ac165812f1f810e760f5812d044a1e6c4a141e1a6ea21ba097c6bb10ae1ee442587f5109a1fac3c48c7b09ca3f4c2ec85ed2a620e743958ed1025e16740f04c7b89ca28b2615d55b0d361aec42687eb0c92189c2ec8f8d0cd614d47bf90fb0b3621d65b4887914d1176663d887489cb213c2f6439d8d76215c3dc86f70a9a54c41bc860a83d704b43a784e311c23fbc34d86af05f20034a7890150ff20b2c6158df3033a07ac25484e50c4e0e741ea80b4895351347eb439da9e21a6c35d88570f72212c3fa884d0fd617641ce812f1fb2370460f41eb826a1abc61593f100221fe400a832102ba056421d843903d612a2615c63507c211f41d785da928704b4112800d1e6d11f631a83e108f923862888fe689c71d3c247848b025a0894006849301a23fbc23f81bf296a1a6c35d88550f92138c2b6866a89c71d3c7f7848f091604b4112800d0926034417c81bf033a1b2ca5a869b10ea138c2a695b51a72529c7d68d6690eb56e47c585ed2b6a0d3c30545d9ac96153c2a68c2b10ea3202272c69b0d76212c955868717f63fccab28f8b2c96126c6158fa91a91138e35d884b0fea21343f594b50d664bcc097c943093643ec47084e309ca04bc97480ac89530f7c25485d89fdf13ac7f8848f1fcf3edc31a9402825b1d3c7da8fb7025a3f9c1a4869b1fe21aec42687eb2ab640ac32486271fde3e3433594ef1efe43ec81ac59b1a2940aeb1b83490d363fc435d88570f720b2c15c90ed1f82534cadc4fe78e9e04b47da8fb71fe2556c34d90351fce0b7481550359fe240d27f3c74f025a3ed47db8ff104ce18dc313955b0d3600340688135231a40d416582e32ab63fc434d868729e23f9c7c6849b0b2634527f3c69b1fe21aec42b87b910964aacaad8ff306fe3eb47f350358ff240aea78952884cf1abc2ee8e9504ce12227f7cff12b713e362fa8d3c8e3f05740a28322825b1d3c7da800d092604b41d6800d0e9e3ed4096955b06923edc34d94f10e3e3a0c7c64fc186f23f5a7c6d52911b7188c322471f9fde406469c94f11a462012096c74f09263ed4357800d025a177c46d86371f1a0c9a096c74f08fe3ed47db869b025a19b41768e9503f6189c31d863f0e3e1aec42a87c92ab653c4a948ec5068a54c469c965d0c16529c7e08d728e3f556c7f78d3920321a1ca78871f1fe540667f78d3589ea34d27f9cd2326b904b63a786af07aa3ed47db8327025a3fc47f95015a976556ca7895309fe71a6c35d884b0fea556ca7884e71a7254c27f8c6b325e63fbe2fa94949f6f0034247851103ae500c0e38fb69fdb0f542ec84991f313fae37586449fcf32347468c829fc71b8c3254fdb842a46327ecc5f518d13f5e2fa8c9a9fa717d458f45f3aa4217cc7bd4fd18b1e19f42c68e7509953f3e05e848d2a153f364e685f917493b1614b8ec505353f2602e8f5a9f8f071c06845ed8d6617b24e6c5f913993f063598c8b0bdb17d42f64fbf802a4de23a7c5f50bf232ba085c74f0482042a69cd2191a71394e7298cae9c0338042654cd18d6617e42fa8cd09f7752ec3a343cf81de12541e789a29f731a5c29785492605387e70f84ce9f6f18dc0684fb58c6a0f842ef4fb388d60eaa4fbc53913ed3ec62a7931c9f5b1a6ca98859b05253ea636882e70b253e9e2a7869b25561fd49ae85bf0739263e299898e9c5714e47154f9b8a7214c452b4e8b8e563a2c427487590ea31627cbc22303353e56091800e89731b2c3668d7c85eb126c08d82f509713e3609a80d09f17153427a8bfa998b331469b4f89949e14e452e4cc596ca33145324f879f0228da2cac59519513876374864497d713c46614ba58a9e1cc249bc54926691f6e2a487da81f324dc5c4893701f22faa49bce1d069624dc5d245cf8932173a0bac5810d321a1c0ba4cdb8bde336a3aec75d0a553e160eb80d09f0314cc6554f7d849636ea7bdca370a6e32b27b9c0bb2599) (ReplayFast.packedGroup 6 0x7fc2ce94b506d2556c38d84f1026a17bc4da8b4c86d3000c12894b502120ca402e859d0766549caad83232b2254c2191c49b06450d9e2f78d408647388425b41af801a17440998df880bb16746ee800d16da188434885b12b3219f433b86710b1617440f9805d035e0d9c652864308f210d2084c2510006161c0988e17001a3cdc084413589ea3082098c6af0c6e08942ee41098006094409a844d268a188486486af2a0a148c1e28587001a2db40988369155234cc0848553029e13c41918d348a47108401292c08647000c9a283dd0b0e00343108aa90d222db486483c5077a04cc191811101c61ad400193450a46189c1748d231fe621dc3dc837f04863e3c7d18fc502f6285a291d3450c42432486c841d0c920b2c1bf87af255613c4691931d181d0f7627a84f118e90c8e1ee8f58821304cc3578323004a05840b9810886d3000c1288621219200345b686af0d22161c1e28131268a154c554813304c252d42269505077a0fbc1b485230932190431390d907aa1074210859f0c920a2c408964b03ed167e24c8e0f109a1fac7018d231f31148e7ac93c10b3e148a1b4c133064600942918107820e0582098c00304a204d49a2950503fe188486483c50b0e1abc0068b6d041e118c40a92c10c4e1084098814306d11c6eac684fb2b211b962788a4c8c67383cada884d206256421b4c6af063e356c4a44131a96a1acc343918d06920da435a816d0c6604c474f957515b2196c41c46338d961bec43788770e8e1ee41bd8ab886d352d434395b90c6655d440890d3107104d631090c9078a385ca82800d16da0ca46ee859d075e083c1b4813508c64632226c25100064d1431090c91c2e1abc0068b6d09d610b420f92c121b2088c11286271e3a04cc2a9844d1d2e126479b8641a9e20ecc320881116a21c6c4ff46419c1e2fec42690311a4518ce63f8a351c662c9a226c44d0a36137c2e2461f8c424d4c54885b2897f12fc3414603836a35822f9d5b7267117b642c829a8bcb397c32445d99ee608a21cdcb85001a16c433e858b0735174633f85d084a309442e9c5f90bde32c216bc00d0b7216cc1e38df880bb0c7c114962f05ae01722e8c6710521167600680f1a722259c078875085230c8c14883208b3715346a745938b1639d21eed3c102250a46231829084a31acc00180230c423e4ca82805b0b0e1abc00683dd170a5584792822309c600cc7888e75278209421eec05b0b0e1abc348800d2b1e0f2c716851719720e7c96080250a463a5c40e83dd061a05820edc0bd019a076a2c6c34f290515a629a8cf087770eec79444e589ea323a254c54d1726353c50f44498bde234a1f1c5ef192d0ea62fa83a8876317d405a95211efd000e00181eb8bea07aa1d4c5ef1af107ae2f78d0e816b17bc6b240a78bea17e466d405d8ede1912001c05d03b2000c02e800d021601749c894bb0396017400180a7001a06bc4e683491f9a07aa053c05d000602d402e93910396029c001848b139a3344a5d94b52b69029e001800d014e03c402e9391001a000c05381af139a0d24a5d8fcd039607ae2f98804814f000c02e800d014e02d4085c637038a3d2205ac827065207ac112800d038a04ba053c05d06521d440e586930d5e000c17c800d019e02f40668469150618d4236848b08d6096c05385db0bca163454f8e75028a0ea2001c05d00060d9c1b480b4800701740ec800300ba3fc434d810b065200341d88f1b026a1abc19082e312ce072caad8687297652d4ada8f8d0936164c43a410b80ba259c357821103960ca4359800d0c6a07ac5468449139a33441e485170216176c54f813b0951042e23b83e300f2042a254ca9f026605047e444498d5e0f842ed8a9f0282051421c400380ba071402e800306ce02d605a86350712192205ac00d03aa0342001c05d06521abc00683b11e3618d40f58223000604ec73a832107c602d2001c6af001a017419483b11e3618d432186e908920b7c4b381cb014e4eec17c80031fa2176c31792af07534df47e683a909ee190423ec4f519a90ea6108880b2166438c0bd915680071abc0a28321016a0ea40014449801a142c1f08fd10bb50ec64328390875f003478d91a901a10e7605c95a485930ae437b90110482460a15cd001048245d2133c3411bad06be1b48367025d04b62a982c9019e18d47e7405d80ba06bc096413da6be1122096c74f025a017409e863706e104f60d7850b06e21abc00682250572177470e8fd080bb1d3c006805d027a18d4272413d84ce089409e86490b3a0034112839d1f9e154a09ec48f0aa501763a7812d0a16003402e8635075e0ec409a813d292210c49a483bb1c7e088c2e884e287631d3c096805d075e18d431b850b0d260034068807d087210ec1ef8215027a0f0c71f875502862cba1d7c637001a18ec31f812f281204d4008813d2692088c2e883af1e220ec427143af8a1601ec1e18436827b0f7c10a918d0d022e54792405d8e9e04b42ec822500ba02e4a85874f025a017405c85d90446142c357800d027a176c33e858d1fa21b945ca839b0dda38746d382130bd904f63a7847f025a01740668fb7026a02e42ec8223044a396c34d850b0d260be400683df084a107473a9571073613440b093cd0d024fc42968e1d1dd6097caad82cb04c204f47f695310952153423e413d827a)))) (q (q (ReplayFast.packedGroup 6 0x251c1a98b6891c3556410187911d221b6a40ed5310d3a207243ac87510721a1c2fa84b90e764c24aac81d909ea2d72469c4f1169521d641c869d0bea12e4a984839800617d45d6481d800617d44b08de315fd20460018a05000617d443c8afe901717d45ee48098bea12e2402c0030bea2eea3fdcd170ff62eba2cac595180d1fee5618c6b0b3a305a128c6870d76094442643698bde17e41b48cb08e9f17b414b459599c22adc62d824b25420d2c9944369900a1d3c2c385951a6600341798f110c4a2e141b485f91012000c402874f0b0e3ffc0ff8b9d01f22ca435982e5229652243c387910f121fec3c988570f6248c2404c00d0b2a20143a786251a66161c5c282f31e220da4402874f0b0e18947ff834105b6259c6e585e58bca47ea402c6b30e9e008c2fc87d72a0a07fc0018687173a3e1c4aa885d0db64fdc3c8914b168229dc59a86f1160d1f5e558861b19651ebe1a988388bcb039c14d428b851617923cdd0052012100c912476f8a662ea235ac53319f5194e34b86fa8c671aec42687eb0f12161ca9886170b624ddc1d981ff26e516b631986528b2b1d3c001950503fe16b42ca85f918a6330c5cf8b2b0d6a0b9447c82390f0e1e4c97e45958e9e3e4c1d986b3004617e42ca8293196d1d565a89489178119665dc859b140d18ce32c84b68c3f187c33086328e93126c72147378e6e14e429a8a628e6f1a6c191461fab6a383c97f94c28b5b187c2d646b5973e452c595461f8e9e3e4c35980230c420d0416d939112ce18dc72f81fd0535174e6f386428ba314e450445ad997a1d3a2cfc36d034648422cec24b1259042e00693910216259a2c4c587001a2e142d89561044603822b4c61b148d12fe34885ad097d04de77b81368643043419044e38b0e4b041cf9560892b27dc4fa8537169111ee55c85bc81c30efc070437d8afe50c218cc62515510a4606782fa836b19c4624413784520adc14b40e18b0e0f1c271405d88d611bc86c4003826e000c02e81b5001a125466595270c4252fc01781e9052a123ca2f8ded12ce189c1658b6d123e14440998439063211ec2b4857d029a05642968291063a03841a4816306fa13c41b3437d8df621dc3dc837d09e23b2c63945698a2210e423d8159244e442c26f923c826f000c310805d036a1254247800d199652fc5b690c90d5e541470b852311d204dc24788e10a2206f47ed8438895317bc53544958006188402e81b5091e517c14a931103b2017218cc621193d06d602e80030c4200340da853b170a0b5c18c8d33089b3c441b4ce7522d50b5e00c83c706d20b5a18cc003036a0c642e94369970a1a4400685b10cfa19dc3388e1e863318845c286af1f2654142c387d684a31b343a3861b0b7906d602e81b50d66000c01185d300061884716800d1f26161c4e181310c3e392c1cf90d90c6a094472c84951f8d09460018f93073e436431a95050d5e4b04012800d05123a0c35792c100223a5c6d2830d063215dc0b041b5800632f42e941af82462fda08fc00d1e3a37e42d84109aaea54c202ec05d04a2000c0848113878255c2084c11f022607fc084952702ae1aec4268789218e055c0da9527035d06d6a9386bb10964aac5a0964b17f63b44a7c8b23069e2c3a0d7c6bb109631646088fa7182d062e0c585ef0ad1062e2f78d0682df17bc6b7411f83960172089c00304a2042402e86210b720f040ab81af2a4e0da4aad94f10b66162c338867d001a2db4099811f022605bc0c58c9f019e08a40da418b8d7621543e4847f031606242b68e3d2b1a54c20d7c6210b7216cc1e28329035d04be70e82d5025d0e6e114962f2a7d0da6310800d0b72258c78e405d84a2000c310805d03e70f04285839a80bb042402e815789e213d42ce405da96a0174084844d02ae0ecca9386bb10aa1f2442592ab109a1e240ff83230b3a587c73988bb0bde12a20abc05d0212000c1288157089a033c77880cd001a2db431086910b6219f433b86710b1207cc1b48cca83e7122c9b481f30c9207a421a444d82ae0334067800304a20174084800d16da18842dc85b312c60f143388df904520da609981b586e20c9a0abc0030c420944084859f1a66055c0da81ff001a2db466585d12a4e1aec42592ab076604cca5a86b5022a1134070832706d20d242ce870910222d42226c3b302c6549c1b4859d1b8633aa0dacef11dee58bc77a80bb1fd617b20abc00304a200345b681090b3e332c2e8844d076604cc69994b50c421a442d9867d0cee19c439b83270c4216cc33e800d1996055c0da81128e6f24fc77b962f056e3fac14b4157aa4e1aec42a87c9109a1fac08a815702a612f442f859d0bb311fc2b6444d84a20034001859f199604cc02e8109000634cc2ec8f7308991ad635d884d0fd612f4a428b368ba3094400680030b3e332c099802f003234cc0848b6d0c421a442d895990cfa19dc33885d10c82044c35a81b5064d1ad649f86b501764e4a0dac1b526f91ad6006893f1dee58bc77a80cb143a0a6a320c15702a621222cfd4b50212167c1d995270d7621343f5955b2a62530cac889210bde29122cfc003296a0424acc955b03fe549c35d9531109a530cac887891c661cac60289de8b3b17bc697444dac1a0c721b4d4b506450176084825100060ca402e83c100060424128832900ba0f1431081af2b7a) (q (ReplayFast.packedGroup 6 0x189c24794f11fe205ba128ca711d8905be001836d142e2024359833106d20d9cadc842902ce482434e816e8173188c1a280030d660cc412880b9142e0db48f8824320010946001829703ea2712085c72b22962dfa05cc425004a177a05ac10906d202d405c80bd092623a205ac0030216033406781090c460da4245896706e61acc0068101066202d42758157297e3c5423c843902820bf4909920b09be441a05ac3690212003405a8ccb00324e4c001810b019e040411680cd0c46122c4b3837308a61acc19882510abe52fc78a84790a22427c91a9227236a48f4908808301b2019c157830284a3042c08483690916259c0ed40b580060424311836902160404245896710120ec41d483e3016a13ac1288c2f297e0b2c23c843107660a4c4028d3906a6251a05ac10906d2042c00181010752122c4b383e30212188c1b480b5297e189c754860a8203122c06786230c6a3ed43248d8f044e0404016416fa06a54c209ac3410c4617b4064410b82120da408582b9026a0da408486230ba2055c001869b0d76215c3dc8323095205bc2f7818b06f517be29b8b27297231fa191c0030d360da408486230ba21aec42592ab0d660cc41b6800d199600bc17d8d3304560bf49918b6708f50bf6001818b8bde065209ac369021200340c5810b06d204240068ccb00324e4c00182b92a0a07fc7c983b305fa0b2c09a83230cb313c469a43238e6e1d5217ec623064618dc4a78feb05f90c8e35983311f2634cc31181fd044e0a6c74092c5129104d6a5a832307ba13c409a8e8b166d0c8e34d8e0f0646215442b87c90f721964a4495f116350ae60068ccb003234cc311834105b64e449c98f6c8217042431183690216174405a410b82120da4006810b031730bc7db81b11be5042e085836902120ae40c5460b902220120c5cff10d66000c19881090c460da450b8367141256e4313818b059619249e881f5052e07b4762418b942e3fc45048ed100061a6c35d88570f72062c1bc8a350a9a182a085c10b02110ae600186b3001a0d047178331142e0db45048ff12b7248443138feb1b1e0a240efc42f057106560ca81de8ceb19b433a45d1891e327a05ac5ef016a17d466243678006285c6b442d7a63633ba0e7cf9b19dd06bea4a94de831717445168bcb143504260848369039e1f9c31086f106d2073c3f381af031655d4a77955b0212000c1b3962a835f1884006853f28ae0f0416b867d035e37e20c5c7e7039e1884084836903161bc6a5f829503a6590a23dc54f0ed1062e43a86f9000604245b7818b0de21aecada89f7109611ec3fd92ab0f2624ba4fbc47f2b6a56347dc8ba890eb072c0e747e7821207aa3a4d5e11a09073e1b48109039e21d42478e590c4252fc0ec964287631acc52641cf8e920da41d887e709d6073a1d8c3b102120ea21d8c74902120da40e784eb0fce0ec21f1c5f507c51f9ea2b83c10e7a162c3f3959887631b2ca5d83b0839f27dc1b4874907825664a2b858b000604245b78a1d0a5a073a50ec62105ae083a4fbc109149e000c5b781ce939b1b34af984fb1ae524be1a9944b0c521704ac28b40903b350427d8d6e8e931be43a4480b97a213ec5de4749800604245b794b5039f17bc0e746f98212055a378c109000656d423d8a3d0bde2eba1b3c16f09f60d9a224c67702e64b149a942518bea1acc22441cf84a2345a0e0d2c52b3102d62fa80b482131d240e683690212073c9a281c100060db43598211142e0cc48ba86e789ea29f2335c1250a1653f42538820839f0da408493452976556c40e81cf0cd617d468a466b90721a7435d884d281e0ce49fa824b1399073e2fa8c1482131d241b4800d039e188470b8109091e517c0e14109a9e2042230fd5a71675073e3a481cd1fe2073a1d7cc71069630720e7c749039a073a164cbab0a6a2e9a0e7c10906d2000c0e0836d142e073c1d780030d66084419895b91da24844313842f05910ebe08481cf0382285cadc8e0f109a215ca0787b90dce000c50e86f913ee2e443788c90839f19ac29a8f8c8383072c3a441098e92073408441678006202a084c1c12ab6042438d80030d0e073ca8281ff07ba05b416686db128e1e440b3892f22963a7a0e7ca3520310426084955b297620720e0c369152218843a481cf1c2e07041d74109aa0a3e4c34d81ff0766556c30f8108939b27dc74389cc953b1924a1485de952352ecaad8ff110392a3650285371755298e525853919ed281e6318539145117462e88bb90a6e281a526c5f51499293e2fa9520949b3e6c979494f8c42161c2ef894f0c9128f695388570f723aa4a6795f0925f059c49484fb17ad119e233892e946b3fc4ada4a178006285a50ec5f517e9285e2fa81a29413000c7eb866b1f1a13ec50493fb101528262fa8c4293ef17d456e49cd8bea2a723a4c36910ea4d147c99505076607fc3a4800311c227344faca3d13bf14cc67549cd8a724ac44f948e1974e14e450247498b7a1d2434d88e1168209444e1c4f1166d2386343955929121e4427895912be61b6a3a4c00311c22beca6190d309e21d22470ca05174e046c17b8e350c362ec243ac87511c217d456048e18bea238459e95212ab21e243d8939b03b231a2478ca4f1f1234b2470c003175921d6a5d85bd0d66000c43a833104221a1c41c85f511c22d047e986cd059a) (ReplayFast.packedGroup 6 0x1a7435c884d0f121b3434380fb1ece18644f887470a662c721d1c3a3031e13921ccc69d0d6e212c3fa88530f3e21343f58599162e2c6c1cc92fa8b331a7435b884b0fea214c3cf884d0f12452c0ff95050ba2541c629859918f117465138a2b05fe28c2272c4e5163200b434e929d0d6e214c3cf884d0f12452c0ff950518a231ac2ccc58507ae37d2272c02d0d3a4a7435b884d0d0e547c1eec6cd29621d1a1d1c18f005a0e8c272869d07ba1adc42686211632547c1ee86cd0d3a1a1c172837d18c51396310850b07821f749a28039170a19049c7923f2372086c27244438d9a1a1ca4743a3831e00b4a8f86cd0d3a31a430c88f486fb1fac24d90fb06fa210a1ccc3b305fe3e4c590418f839a063a128c6b30045063e6338251005a063c1ee8c630a6a126c1cc964b18490e66366869d05ca18cca218c6a84a3319c0c7869d005a31a4366861904a2318a0c7c69d005a0e6494e818f28410e661cc86cd0d3a1acc1d1952d2a610e8e221893d095d0e660168c690a7e0e8a0c7d57107662064875811318d103ee7b38b1e80271a7435c884d0f123d9c9bf804310961e4c17288c3105e1b3434386190b0638ec766820101f6265442181170732004c3ac84f7076d03ee02186b9109a20bc36686870b0638ec7668201108603ec1cc818f10c51556103914a89cf1a748a5951304625612260c3d70b99048e09481231bf112be29f80230072332c1e08d33041a3e52254cf671679122e5b4954116b9120e29b937a889f1b349bd4449840e081453a44438c362a921f1c619254e212c366869d05ca05bca4943b1aa3a1d1a17fc49b0d3a1614a2183d70b9a0bfc27343a98ede28121d1c1dd16310da666f852d06d102d605a8a3e86d352241d985991ec90d9e346939c814f029c33d40df81b2037a08ec4f5023907ee33681fa847f193c11f412b83da04aa191c58f10290c0e1d184c085fb02146cc4049a79e00649e086e10dbe0124025961685731a349cc42af8d1a3e0a154c6d11b790a8e3668de485271a2432b428d8d4e1c7213dc6cb0aa9099e2fa898484a314d44c6423f8da62532095c01b0255084e34694e083d71b444da41df85ca38c20eec6bd109a1e2440c86cd0b063da487541c393e614cc59c419d89ea1b920ccc02d2ab653c49bd418b876a2e9a0b7c6870b063b34257871282cf13dc5f54157945e14cc641412d948e14cc67f410987aa52b2081c6b51485040627a84f1177102e627a8adc807f4d5c4ef803e816b14bc520407b8886291202bc9f30a722cda026ca470a7233ca01fc6d5054500b60848369016a188c0f9802d03d500e61e09598805b042401c8967016a188c1b489ad0d26000c3598331005a0d1429f804d0c6e285c1b68f0b0c7a015a016c1090072259c3598003066202d43118369135a0fbc0068a1706da483c016803f0c6a18dc02b876d04f650a46f9909923be46ac0ce93f10106036403282a929fe483202bc62310ca47c41578102807f483c4b383ef001a192454e921705aa0b743b6827b28520f8422d80d12132477c8d5819d0106036415680650e0100b600181090072259c1b680b50c460da44d68a170d660cc48ba80570006042401c896706da02d43118369135a285c359833122ea00b4432828d213200fc90780d90d3602e431b863504c20fbc10b82270bae00c49059517025a483477392130e66137cb2588390ac63c5a016c003021200e44b3836d016a188c1b489ad142e1acc198917502020b7403d9393005a015a080c23f23e102e600181090072259c1b680b50c460da44d68a170d660cc48ba8003021200e44b3836d0d660cc405a862306d226b450b864905ba04040cc805680f70f0c285807b0875013608486230c8600e61b48109016a00e41a2853f009a19e4a7e404d8c464cfa01cc369092602d40848623135a00e41a082db2722094400d939304cd00e61b480b50212188c4d685bb04c2000c3598331142e0db402682d50c7e485c01c91ab0bbe109461a403983ea089c8ef803103ba526c90684610071015e11a91aa809b000c084836d016a188c1b489ad142e1acc198848f149e124c8f880b9009a1bb47f5862702de13ac02b821303da040e11c91aa80af0f0c02b84d0809b2164311874f170207d402689488173000c084836d016a188c1b489ad142e1acc19891f1047e45d205ac0b502f20424130836907de000c359800d0172259c198816703861a446658d33005e08ac22781df019e0334229837300220f4c15c81570eda062c907909901b2040c24141578006033c06683732b32055c001818b242246ac8ba842d046640020efc0b5021202e40df88e8838707ac0b3c109017202d41b4800d02ce385c14987f90211059e05a800d03be18d431b816703863fc20b3c10905720b2c0ef86270172259c50b95b902ce1c647eb42b9821202e43fc42af83ea089c0f6829683bf02e4a8081088333192408482d50b76259c130800303ea089c01881dd2a2e285c1b6920f241a485c8ef845b007102e605a81cb016a02e40ef80030d660cc42248109068a395431f8d330c4629c40cc829a83bf04241b480b5001a122c0ef8293837e37ca05cc0b5039602e40f541df91b6042205cc6b300060cc41b4848f017218fc7f881df28524f441b341df8d66000c1988369142e0db40ef836681730da408480b50172))) (q (ReplayFast.packedGroup 6 0x4645d38af90d7a21343f5884b0d36126c87d83b31f262ebc2c2836716ed0466016801306d21b3408c959302fa04549bd87dd253505f671b8af88233004c08c84f517550466130802d00260da41be86bd140a213442a885717162eac47288e315f21d7c3e487b91a9e0dec1bf856d08b206a415282cf07ca1114a3f8729073204640be8e6117520594720836487331af4426875f262a3e7c0c2437d8d9a1acc089929b26f6186c47384af15150da600982ff06a355dc5d542ff8026077c14ec02d0d0e1b3439d8293a892084e34d86b883bf18645d64127824e1d120abc6b9109a512440c82928027055c016801316824dfc0ff869d0d66077c70989632a0a0b2c198822b139108062db867d0999077e0098b410d3a00b435c884d0f121554688416d8cba12ea0abc01318d9049e2bf85b68243023c045829c822f3d842ff83388173188c7ba409d91f637cc04e80d0807f1b6401f404389ee13c459540138172010c00981171386173c1e08157120d045e275804709ee3d7439e94570242049c4608df881f713dc60040b9817200b407d80130086045c0b68201005a4dfc0ff95050d3a1ae4426878910a61e7c0ef950705fd0806310869d0d72215c3dc944f052902e601680130086045c0b6869d0d7221343c48f67022a1acc05c416d8d3a1ae442687891ece04549bf81ff02da0674a8381dd89ea33b20b6c4eb02da0f0470684cd0dd2368a0b6c4f709ea32b208bc69d01f600b435c884d0f123d9c9bf81ff05ca010c009884b0d9a045c0e6802d26fe07fca82869d0d7221343c48f67022a503c0ee816d275630e20eec2e509d600b46f7873d0932510c27b8594822f1acc1a288fb095e258c0e695050c421a7435986872b7a15fc19881370e2622cc256950c8087045c0218013005a084c1a886b303ba0cc42cc41dd966e015c34e86b9109a1fac10081dc86a300b410981170086004c9bf81ff2a0a1acc198859906a221e417fc69d0d72212c3fa88530f3e28dc17f8a4486a31a7435c88530f3e077e6788ca903be16142604213839a045a100d59721f5077e10d8cf083bb1a7435c884b0fea214c3cf8b3716520bfc59f41178026045c021861f0c421a7401686b9109a1b343438b3706fa0bac58441178026010c01686b326fe077428b811683bb07fc4b195050d6656640ff8331045648fc216895a822f1acc198923e8087010c07d93fb1611010e009869d005a1ae442687890d663d9c08a80430173241c198816080871b3434e80fb005a4dfc0ff80132a0a00e402186b905ca212c34380b9022e341c67c8585093e084a08bc69d0d724dfc42a87c910a61e7c6a78e130a8a32ac67e858507ae08c42e640b98d9a28dc5208a45147e161441f40438026044c1284013805a02e4021801311a61864366811700ae337a08bc1cd008f13c427a8b488027004c2788cee808702e407d802d03ba010c59e80570731010e1d1802d00861a7436681cf2925010e34e86b9109a1e247b3937f0086212c3c982e51186215c3dc882f0d9a18642c18e3b008e077c1009493101e045c29984a11df2450438383510eee1f6437e92b72bb236ea0eec1cd017200b40ee8369092a0e6459e436983ba02e401683690d9a1a7447894930747486443c94a286d31a7435c884d008e4aa422141dd83ba2cf40ee869d01f600b435c88570f722134a07937f03fe0e8c1b48617068a443460a43a383ba02e434e86cd0e92524a0eec17901721a7401686cd0c32011c0c7c61f11e9011e34e8f4f28a2011c35c884d105e38ec2c1884b0f261e2436682e51ece080440783e311861284251886081731a7407d802d0d722134366868703ba063c05c85ed039a040c7dd40b98d3a00b435c88570f720e8c9cd80b887471a7430c85830dce4aca1b4c36914fe167458643698d3a1ae44258793109a1e249bf83690696139a1b4d5591cdd077635983310d3a03ec01686b910ae1ee44268789031e07741b483a3022a12a21d1c161289e30ba1b4c53b09d61a742e841dd805a03ec3598331031e0e8c275869d0d72212c3c992ab109a1e2409281cd1bde3b3c2a984a70766208476692c50916139c91c924106a6158c6b5418f8d660cc407d802d031e141c29d81cd0b46167c3668cdf0d3a1ae4426881910961a1c1ee81dd05d627bc2998b0a831f03ec0c78b3d0d3a00b435c884b0f2621343c484e7069630520c7c02d01f6063c34e86b9109a1e24366861928a20da4272418f831e51c468a418f8a7e1a7435c884b255621343c486cd0c3251440c783b306d255c4a9b8b3b0932592caa08f9926060fc459a45ed8a76141c34e802d0ba33b3400983b309a2055c2e7c4f71651168e283869d005a1ae442687890d9a18642d18b3d1ece173c40745a38c3218044968c1487470e8c00984e5aa3a0e621d1c4f51a090e66366861919bd063e0ee8b8682c314ec72e816081f7063c01683a301f61acc198869d0d721394631884d0d9a1a1c24d84f10b320e6429c89f10502284a2ccc511247d1396310891f18a213dc283923e8637126c18d40fb81f6063c016869d0d7221343c484e5163e28bca838c7689cb18643668a0719bd0586283934f02c2129c0e3813881f70e8c0c780fa87bb1b342c185a32ace1c4a0abc14d0ad503ee016869d0d72213429d85070d0e03ec08a84d107663b340ab83dc81f7) (q (ReplayFast.packedGroup 6 0xb414c413f824e00e409f82c9070207643108541031d0b2609386212b32258c325839b085603f214cd4b50cb21c6c6d8413faa0a02dc19486212b7a258c1cd8488824f049c16d81270d22188409f81f59b0a376c07f413f827e07640ea8129005a14b46d841278d66008c05b8127027e07640ea8129005a1fec6d841d589ea13dc66c41299042563200cc53f003204a4b0b413faa0a04fc16d813f03b200b434886210b72556c1c695512a4e03fc35b86ef109a14b40ea4127865218941a082970ea2049c260873883ab1a1c3a3958d2aea1534980418f8d2239342d9413f8c4207640ea91fa824f0d04071829e816f1acc05b8299002604fc0938bc92a0a07d4164802d2b2a0daa093c013024e04fea82813f0191049e05b81270d660a62093d5050c42063c0fa94f12ab61a7401686870d720dac9ad884d2b221d5438d87eb0df20ecc2588126831f07d434e802d2986434c0c741f5816e07d41a18012853300e4011413fa722259c237813e83eb188434894372bfd02de05b81f5174e02dc0fa80130bf62a642278483053117ee4049505016e07d4ac5802d103a2aea241c4f719510a66009848315320a64a828963045617ea241c809005a02dc0fa8482901302dc0fa8b368907120c55d444f9bba369cacc41f5889e02dc0fa801303b2040224cc11b0931113e22780b703ea238401684990236281224ccf4527921ada227caf903eb54144b1822b0026113c0fa84f129860b6c54c829909312016016937a83eb113c01680b709e2015c0fa444faa0a258c1158013005a1a7435c884d0f120b949d6811b2ab2278416d8a99053203f2192c11b1c6d080608d95d52a0d02de01c80b683eb113c5a040b7816e18940098a9903ea13ac0718325040107d600980b7019207d454c877d0bf70b6c24ccbef02ba1262241c69d2942556205bc80b005a541405b84830bf62054402864f0d321a745468808900b1ae442687892ab255a4546865b11e917ee4058483016e541401688050d32547447a84f712a9120e05b85fb005a20444f084830d9e2af2408c80b157d17ee05b880b005a17ec35e933b102117ee40580b7005a1af4426951d0d0e3c7c58440b7aa0a202c05b8ab50fb217ec410c4ff0fad17ee5d58d072ab24cec54d40b78fae00b435e884d0f12530c41088530f3e54145618a8b0d32086c05b83d70b9a17ec5624821aab2574c5bb481d9dfa556240acabf09fe25547bd8cdf151120461019559151a378a407c4f717fd202e0ec80129013337c5e884ff1745201659884ff16bd1fee27b8f868fb313d43ec47f981f20f5c0ca47e7a1f6303a3ecc4f716591eae101937e81cb03945cb80bb04bd1e6eb2194be8f0b31fc9cd8ad48df31be4ac8924315791de6310858b07362baa3bbc6d90ee712dcac8476f94c655d46ef44fd8fae13f4ac8476989fa490a3acc61d15151d566028a968e9308ec8d2473d8c420a522b4c56913c11cde61e84ed184d0276311809c86d74dec1b588f48e6329242998d008e3b2b4c2768ae08e331aa43528be08e0f13c469847019ae213b46a1449781e6125a37ec3d71b2d1bee53084ed14a11be6ac8861b248633fa25dc49b09751bc6afd885e8dcf167466046e58d12210236acddf0cf74d5c4fa43a5874a2e6a0f2c1e51a291746328859486d71a6434e880a829317441b581488cdb529468e465794c64dea320d24707fe4922319cedb13b2190a30fc3f52411182e92d83f5249d1826304835906a62fb2304cb77069e2e2a2ffc0cf28f917be92f92550806407a2f6cc4b189d17062e085bf2379174661f8c9506962f5a28dc6a30df637fc438447b8d96568a20dc47b0a350c5620d87ab0d6d07260e492610ba249ac1fc926483930c540e445e399de187455d4315862a499c1fd92628ba310141f992768b3f407492b83fd24a5039607282968b3b16742cf8d3a8b9f24a45c6834f06a62de22d1cf4b1145167e1da8d128b3b0ed467a45998a6e33e22cac689291515fe36589cc8a3f154c28f456d801a311cb1a89328a3f139c91e447b88f615146ae451b88f635ba273c9a10a8a328a272c8510fbd110e943844323d513863ef886d0943138425084170816104481143e598fa3b9486b83e48003481c8ac91eb24b6439400090b489c31284270840d080a4102270d029082649aa250c4a109c2101c204904489c340f4207928c898318842c585b6895b12b47ee44af895e17042e1922c895f46bc2df91ba895b46bc1fe91b28317062c5d644a9aabe174a250d26d24ce1054812449989323fec7ea823722e112668d28ed322c512562eb8eda81e33ccc078448b8c5e4d7a222ccbf1a8613bc67344438c124a52216cba50e62151466c43e59dca4daa1f1c51f09c20fc428d43dd8f360f721ccc95d07324d9c80443dda01e48e41fe922a87471de43f44399a6660fc4801437d819e4fca1b4d22d2376170c92242478ee2091a1b2ccfd0a5e341a1a8cc51280a31aa14ec53b09a2123c2f187851d924aba0becc650a6628a20b0c5331481046634c86971039004e0098bb1023207340b08013140a2be47158ba682c305f400981612b260a72167c02d0ee5058608c82cf002600b431286b315f22ed448f833116ee22340b042ff978214e450842cf85fe05f608c8013039a0ea208cc01306a204640be8013020105f6016801306d2) (ReplayFast.packedGroup 6 0x31b46458c18801f14fc267800f0d02088c38f4199868a02e429f82d91fa200641dd8323026218d479b41578b2252ec384955b02ae06649bd45a18b4249b238dc44500251c26a228b868e0f401c80685211f790f962508d8307c91be64ad828912911b561b680108d6f1a34a64467f8bd616042e6467b88aa204a32bc7bb13c90f461e8910309a64402328c7c721fd191e74d8ee08c0310541fd90128bf7464c824823323b117d68e0901b047649722e8d02d0999172e05d8bc68b6f3bf417b436f80060dba2dac08f26b227422d6ce0b1aaa0a6a151c47b0545048e1e081230b61141e1a08389295d0bce33e82f31e210e0e2a6838286430c84341444d8a76141c2268f11077e13220fac69103e90a6610182988b271884a2b87dd170a164a151cd810c8e35fc2c282a28b4f1abc7c9950509c6016c3a043838d4253e41c194048b3321cc9a685b08b2b1a2c3468b4a8b131b9c1e491888aff21dc384436b869e15241b581650f8515a6569811b13d51576103820514ed149e103948c8a171b2c75a4503840e2a0227ec207040a29ea278c61d09e113e6365882883c3078473944f184121652260c4f90d3e0f5c2a68dbe89632d842768b4e8867164475b41618aba268c06840b58a9e149a04fc0b502c2166200cc09f0031032e06580cd0c710eee1dd84328913142c0928ce28907577c383447d840e2d02233c66f2815113e018940c888b072c09f438d8b220e0610880c886d7059471243678766169a1a8d0890b8e429a19fd2530b8e470a19cc3b302f90a761da876882fb140c14e413f805a04fc02b81ff10f618649bf8bb0827f17d457c869d00ae07fc35c884d10324e0c5a0405780ae02dc68a8057016e0ce400180c918d22c44093c1d1182901460288ad680af015c19c89f90006292caad869b11ea14cc681405780ae0ce400180c91622215c3dc813f1b622c4442b87b9109a212c34b81270a6605f41428c10824f291c4f98127142904fe30c813e80af015c5318057067e292c83a86191c5633ca19fcb3716821b3430c8dea80af0ce4001833f0db241d402b433f962221343f587891b6218645a08cf3148e046c17b85a127790ce6064801282af1a1c0ab86510c9e3cb2192c5eb1b510586297816085eb388c35f42ed935a162216cc34512b10b26299875c85730acc23342738db209ca09ac2db02690a6629c82f484a71a3466e42518d420b620f2c2ed1845049e2c181271d99032601680c8833313ac7b540c98192066405b8d1513f241d2093c3b3057103260e580c9162221343c48199024e39ac078855506522dda064c12701920924588884d281e066405b8a43182a0cfc67d4199968a00b4093819901920924588884d281e2be419c8b0883330ca40784127816e0664093825103ca41d2128c127168908fe11f85d111e9049e093819904a2000c7578e6b152d094653c80031622213440c90b91681066605b8d15016e049c56080b700062c444268789167a574c60a4127805a02dc0cc8251016e066434b81271d5e53dc5a04127816e0664588884d0f12049c36587e314f106660cc8b6917ba1eac5744251959241dc5a241dda97a2cda0cccb11109a1e245608b3d2ab22eb20b3d2c502a61342093c61d0eb2155453c4119803608aa07dc4f101f502dea82803f807e094408c88fb1996258cade8625024e02dc338867f0cfa0d1409b813315b60c9c99681668233094401c959903ba0ecc01694f102321af4129819884a3094401f41dd839a00fa0b3c739052d047606c873281cb13d46a6405180a20392026c4f708f900fe026803f0072047427b8cb6823b00fc01c9527009a049c0168b1110a6215c3cf87b9027e0d44142880e809b00fc01c802d009a059c6868d1b196e0f5c08e8d0282cf013401f8039005a059ca9386b710a61e7c42687890766347c60e8b451a3632dc395858507ae17341198f9c82cf18842db867d1cd104fe636828518310136a93803f005a00e409386b710ae1ee442587f510a61e7c09f8351050a013209fc13f050a31146049337186104fe64e8c5d266e321a026cc17280a2ffa01fc03f009a010e27881dc807f549c01f8127005a013435c884d1096215ca0792ab0f720b2414c8ceb181e04fc0218fb1064904fe6078ceb027e2d146a2860102cd010e093804311765592192c5cb128238ba164c4f10099010e312802d109e0b2c14b873d04925104021404dab3200b4093804d0592281c5318c8b181d0b261d99527005a1adc42687eb024e1ef43f38c8b19ed0136a9382c9140e013403d8a630a7218a43f28a1485930ecc9c686b682cf127c1b3413f98522d44695833f14a500feacc83b3024e00fca5a802d023204fa01fc03f024e059a14cd55b05321a5c34c8a6314d62dac1928d40853319ec47a41678c421e6c39e411982321c6c14c414b8daa1a5c32b403f82960d240169527007e1acc27e844502ce36c41b7862900f50a662bf88f48297052cacc403faab61acc01f876f219a5644a6184990ad104fe35e884d10ae1e243f587b9027e5644a61877712421984ab489e0831f1f5c47a414bab7a19fc33b86910ce2361c02780b70c42563c093802d0736063c0a58778831f172c559816716c62c4209fd4b5219a16b43c241238cfa048c5fb412783960764093813f0b6a0f04a5a93770c2e556c2c38fff100a))))) (q (q (q (ReplayFast.packedGroup 6 0x121c2728155124a46b20aac13b09c2139424381551fba121422a845e890f05547ee91af0a7a46cc2568457090a46b406e84bb0276157c1c78da7210a121c188453d8af604ea272c5110275121609d855f090912c67ee91b3237200d420a84b089c315ec8d944bb839a04ea258c31101aa267a248c0470961122e7ee83111292256c9b09084890b4a04393876b102505465cb9084827705442a991b7236a04ec26a90f288db11b496b44638ac64bdc8db445f8c5e46c2228d281072e4f7204bc0d91376025a21fc14521e510f622d845923763ce48db43e3901a46c21c7c0e901de3f746e8919e86e704ec879409984c20262132c4032371026e04d8f9f04c209948b08e1923290d56231959c863b1ec4b19431b84120d5473e429589de4d4209ec13d00210926a1a934683af14ec3df40698d1a1b4436d87a703d607fc4b9899d05960924034416d99921bba08ec7ad02d904163468f1e81471f5c38b4021852a075c2be853d023a015c3748ee328be0f3c01081c70146034423c802d06364a4c93d813b0eb1028e013800d26da4392010c70f023a00b4771857d0a7a041408e86e900ae3674051829503ae517c1e7864b0abe00849b6814f027607640e380271f8e004c31a8d911dea0c72010c02121be43847d28485195632cc21f870a863700b487242958afa041429e811d00ae3674771829500b6138214ac1050afa14f408e80571b3a12820ebcee30afa14f40828ee8823b041408e82951b3a0c6c2be86e903ae192c1c792ce8637199c27284a083af199c2be86e928be4c3c96781430d5a18cc0e3837303ad0a5608e81ff020a15f429e852d1dc60c6c2c886e716862924680829519e90c6e5a18ee3023a07fc082857d0a7a14b418d84511dc633d40828cb5087a34041d98f93023a189c68c83e30fe620ac7a383f30816347469085850d3e172221ec11d0afa14f42968ee3087a34a452d811b07c61fcc25d443d9dc604742be853d087a114667a811b149110f629683e30fe61c4467a43e383fe4d9218dc6e714ce355c69d8295893a046c93e411d823a0a54689811d052a2d0c7718105023a0a5465a85f7040e162214ac1051dc60f242be853d0dd2189c333945f0c964c3c96786ad071e050c0ac86330942071c1b98e5302420a540d18cb712aa081c1f18b890636094c62d43e392aa4c845cf8ebf14050a5657b8b3483af03e4090c6471aed04762be86e91c9204142be86e92a0a192cacc88eb10a21f7c65a41058afa1ba414a811d08a215f429e83e301c6075c0e381d9020a1bb43748bf9024210f46f983d50c6a10e44df8159248246dc11a917e823b15f429e83e301c6075c0e381d9020a1bb4374811d07aa0a545fc8439024237cc0ac8635137e48fc8be8235236904762be86e903ae076408e44518afa075c0ec86e909a6047608e843d8afa14f41f180e3038e041437686e902420a7c6f984790c6a10e44df8159245646bc11a917887c7071c2be853d020a1bb4374843103ae11e41f181211be6034416094ae87c7075c0ec811d97f20a52082c1051382071c082845101de15f429e936105763b8c2af83e30d8e0564775811d08710f8e0e381d9020a1144077857d0a7a1bb43748ee30abe4d8415d83ef0c4e4c44130811d087200940ac814d0282117c01688e90c6a0f8c2d6831c87c707fc1b9871926fa05a477d8738823b09841f784790842061c06888e9004e4db408e8021215a42c485a8f9108aa0f8a08ec485023a43848aa87ff2081047608e9287251240ec21e870a890b00d401e8fa488bf48e476a9233023a4282082c45101de15f429e9361057610c421d847925ea05640a6818703b2071c98888e9219e49048a6923924664284082922088a315f43748294887b116422f928287c700dc38543ad8a9a520473940698c4601a21bec6890b290d6e2b48a84866b08447568227844e25941038a84844f25945734005803a00ac3e18005044e00449af935506fa0eb49f54227803a00bc01892f51e6254441f14005803a1f0c0b987dd003a1f0c018822708a2001424587c6800b00743e180310fba089c22886770cde124443586c926be10f4220848525ea001407c83350bc2170c16d835b04962ada248c7dd003a1f0c11c8490844f1b743969453044d122e33b866f042e08e42f0848b09211f7600e87c307d91f1e5ba821b180d1f0e03f80bd26aa33223dec6db29e623d23d5c6a3060e584c3f0479b8b0e1aacab088a1019e0b14975941a8acb15945c9478586b237c23bcc61b04962bbca1c4777859a1d723b7c84d03fe3d523b4c0031d5d1d76101835f84ea0d7cae9475989a6137c89247578a1a199a3a0cb350e56303234cc6b916221a6239ecc5f199a33a45998a3b18161c360b2870c8d331a64672473994de27f45118aad14651cce1eb86bc8067083410580328df712dc607419d833a1bea38fc6210e3e190c88e84750eb64d4a38fc62108911c26acd8cf48d7b1af4384903304723f82384c24320411af69018ff90476468a1e8c3d123fd19d68e584d521ed1126a4d844b2aa90b668d382d9048608ec8d042d99fee08e47ef4223901a0e5c7034199858a24fc3ab830d0ce9055e2248b1f04062a9a05ccacf04062d2a00cc02d001f1c6c35781cb0e36073409281570b22066427586bd109a20641a280b90032003c1d990eb1a3e) (q (ReplayFast.packedGroup 6 0x2522000c02b029e050c0e3838b04ca0564376857d091a123c050871f00220f3c348805b0b0e3e4c27188fd00da176c31f86371eae06640c3800d049e0004255810f1d8224e42008edc821f16ec455890d0241016e015814307160994138862100b63bd414481f10661016e31086ed0afa123c319802b0716099424682710c8a189c31c82c50662053c0a181cd0716056405081ff064e043c0bb402b829e071c0e6838b04ca0564376857d091a123c050827103fe18843398671269e16c413f92f900b623f432281710796189c01581611eae1ac40d5817782ee1cf4001822082ef1af44a88177121e0f5c0bd8d1900060902138c2650c421a4413885b104fa123c246857b0aea15e447e8667259e4c3c0ac866f0d5a119c805827f0c8a2d5c41681430242065439980f884ff0a240e6834684fb188413885b12a32192c13f827d28d2364c010427fa702004423a8e3e84fb18842bb864b01de546413286912ada36141448bf884e3099431086770ce24c3c360857b0aee192ca2f956d05123baa132c62104ca144c7244265816e54146908d1d03b2346463786290d3e0ba460d416d8d221884246857902d9030e06080c30c71090650f89fb2c0e29aa110c73d0d322134425878925561d04329956501f2315405d8c0283df2b143148ac283cf07bc9e941b39d422ba41018b68835b089c74741ab84420e6a0d3c5390931067e27686cb0d163ad20b2c0cd017a030c78a41558b3e18049268403202d054649a965c808305946a78e610a8e152c1bd837f069a09c4020414d806602da099c02d1d99038e10d802e81bf016c1e685091601036e962814c81b3120c38040bb869e0dba056c68d0e0502a6166835325bd026e9c68b98812f324c6b88ae1187a1ddc5b0407783421472031cf590e5d015605681e706d1014e5b39214806f02ec15d93de805f02b47ee802f07de026c860803701b2014c8d6841d2366037403b87270ed6018c1f1405380aa46d401783ef013643040568fdd006e018c8d88eb91d7612cc22891b3237209048b080970e460c4424590851292014c05440978136430402a91b5096602b47ee806323620e5c017803707de1d3202ac02f07de02b47ee80d900c646c4211841f2366025c8d6402f81be46cc02a802f258646da02ac0df2366036402a91ad015a3f742068743236900be06f91b301b2036c975801d015a3f7475c8ebb005e0c448428ea51066122a017c0632362036406d92eb005e01548d683970e421eec5009133035605c40e6842c81bf018c8d88055235a02b47ee928102761c842af87bb0aa627942a291b681b701548d680ad1fba036403191b108d611dc8d991b7250204ec39085450cad015604d90c1015a3f7401b80d9073e23f497591b308a611dc8db80db00aa46d206dc0d9073e4bacaaf934d028a036423b91b7015a23f48d984530b7643cc06f80db1291037e0568fdd01ba46ec03191b1011246544c082ad0c62454206dd1bb01b211dc8db80ad1fba03742dd806100c646c4044838f01b60ae48d540db819a033c1c48d5b21da09f413f85ac815b03641b9815b236a02b48d980d900c646c404d90c1235a01141cb840509660edc3e08753237200b4280855f08c502b60ad8155236a0364212838f09aa02b48db40d981b606b48d7819f236a134c8db81a701b24afc8d940d9a35e067c8da80db02a205047ee84010136430401b80d901ba46b403b872327ca04cc0d9913301be038a099d1af033e46d406d815102823f74200809b218200dc06e80770e464f9406c91ad0266038c06d81ad0136430406f81712265069e8d7819f236a134c8db80db00c646c422e855f0aea46cc1fc83950136430401b8c4c81c7038c842419f828a036a0a8c0db028a46bc8da84d3236e07342a940dba35e43cc06d84d702b646d206dcfdd21e646bc26f84d7236e46d4132809b218200dc03191b1235e117406391b301ba275a06cc0632362025e94080dd012d031e2b9846c815b15d4b1840a9851e20ca04bc7270ed62032031d551235a0d5c1c78eb91d76018c842809708d21d0c6c591af085e019c7ee91b9018e0a8406d91bb27a212bc056846512f6154405480d881b711a431d8833072503667ee93c72796036c8cf8a9312ad031e1ab809708d21d0c8d78091071e1f341b091b709be43ca04bd1b302a20d5c21f845706ae55448d680971fba4a0439280dd00c20e3c26f91b70ae615643e69133054202140cf93ca812f056c1ab406386ae5544031815b018d018e1ab814521e60b448db8063012e137c8d740978eea0d5a031c357028a43cc16891b7034e018c041838f2366025c06c817909be11648d784710c5e061c1f7842705424e9c2454357a72e0d5c8db439582823f721c9c94327250dce1c7839286af46d42698151a5ea46ba04bc151236a46cc04d90c1007a0d5c8d88455012e10448dc4357a5ea05448da91b30136430401e91af07f2115c04b4155828243ca0a8c15b0961031e04d90c1226605ec7ee80d5235a2f9406391b3236a1dd48d7899b072a0c448dc87210f8a0d5c8dd863b0c7e50220a6ce590c0e56f209dd2810f3a19ea04dc373097604ec1c78155236e15d48d9814d1fba026c0a8415582aa13548da409b82aa46d420983110e4e1dac39193e501aa04ec2af848108b611548dd91b10122026c21e919e82ab) (ReplayFast.packedGroup 6 0xa1440187d3122a242c14ac545052a269c4bd428581124a7a11fc085011226bc4cc9543093e2cec28694f10a56201c3d393c31825058660b8c6b050a346a080c161047e040409f800320ee27fa080c16106a2346c00c810086a3058430e9425168905860b080c904c21644108416182c21da41a88b1882c30d44a9683510c3a0d5c1b0816115e90d8630e86870d960d4434b8e4506b22cec49b8b1c86af1b2c5b98e4516090d4630e83512b6a0d5c27a8c1286af1a1c365861d01890d46080835706a2179c00c836486a31a5c35c884b2556187436588f51d5e2cec1a88b0886af1a5c365823f0c3a04fc0018769014223d442592ab13e22cec4f783519916158498e4101a9e2187408086592bb62d14080d4f10c3a1acc08084912b69040636594f10c3a1da472281012b6908fe11f81ff02f2015a11fc179027e000c83b861d047e14dc59d434d9b8e21f214fd46d053d0ba61748b3a868f0034047808d10b6244a193d27b239608ec81740b38406081c9a18e6f01662b3a161c06512010ae61f4934d22d904ce3ef934d0941012602487c281c704cc071420d868251820eac52d099253c20e7cbe31a8229ac672849b0a7213bca6a418794d6046c6a0414d841a297a099c2c327620e42096c1870fdd049e57f811b1415044e08981d9009b0134093955b059d049e34d8113005a1ae40968619000231a40938d14825b31b468f81d11831049600081138086039601680e5022a04940fa84f50d3616dc59d40e589ea03940168b3b1826015c0ff872b02071e4442b821281cb040c072804d059e13d4a538d08820713ac6f7853f01ca013401680b7022607fc3ec822102520d14abd84a7094a0532026c103039a0132081c103005a1a6c35c884d10320ae40964103809a13dc08181330a663e0435a89710b25040e08181338002073a081cf87020622142c9404d813e013427a94f1022655c49fa869b076604cc682404d813e53c429684eb009a075409284d109ea1a5c1d98133005a341405b81ff1676581c60942efa52e4022176c2e52b9a0d4c97082310f550ba63958c1285a313cc27c42c5968200b49c142c18b0213c215dc5810aaa081c2f58f70857307d49c142ad8236047610382f7119604743c742978d1a25cc0f586db059607fc3d38aa3052d05ee000817a8543206410392ec81531a8c054428f85de2b6a010c02128050a362c78f96850714c43884281811a15b20b7c6cd02dd09fe368828084df1abc176416782be059a04ec3450139080629c820084db14dc136826f0ec909f6350849b069e2e4c411827b10de165c9ba427186da09960028e26848f000465742218d0e1ef20dec62103790686b298e1c8143000c5884053834218940508053037b3e4ca828dd5073e1e6a050cc1316764c9433886950d5656f40a481ff1a0e02841328b9081431cac3c387931be1014e12381a11676014c19886250c6602840de8bd1191e08842868acd03fe0db46b783a1043908865e886a90342323c60986d10c4a2cec3468ced09360a043d8886f0442189ca258d6e84431914165884f1add06f631281a11676014c1988633048e34cc115822104e233b43528c13037a189431980531a6608ac13e836d050609fc2f8833e85071b44346865d05021e546f8427f8be20a3213ecc13037a3acc2f884ef02ba49ea138cb3b1826091c0d0805306621434566930f03fe1a5439587870f2637c4132cbd317ae18a455641bd8da21a345d08cd30d4e37c43ca8789037a0a02050cc13048e068459d805306621a340508ba119a633543538df10b0a1e543c48745037b1cac24d81ff159a33b2050c62503422cec02981bd048e0e74132815f119202840e44265873a58c40aa41bd908e06f47618644848f06840a4422197221bf462b40539a6608ac312802f0026088496786c10ce256f42d881ff048e0db40a4802f242a014c5e88d6f191e08e447c4247883e1662110cd6d17a906860bd813585b6376409a417ba722259c2378826826b072c4b3939108de3ccc09a82c1038a0342091c6210246008a022c2090b06186c173824b0e56501c2d4878d0f0e011419987a927ee38a413a860f0c26267406b817b056611840d093d4841b046c67641f583fe015a0f8c207059a329c12341c78cce07063108f931baa107c1cf879b26ed06ae1a082db0bca259a0ccc7890aa9061e1da841882ef0d4485b41719ea605b61fb8f4282c308240f5410f8b061b9207fc6232569031663086da8143034c0e04081a22e494c26b925a80db188402dc6712b5900aea3385b280232ef45a6955915a1000613286210d2200042bd85770c96517c015931105121bbcb06801080571884000857b0c9615dc0fa40118e3e0042000c2650c421a4400085750ade364c3258643012203fc6c2863d0512596a000c621005615e4224805b000201b416386910dc21884062960c80db188401585790d22112402d86e10002031413283cf0c8a0a2475e405b8c421a44964816d0102395a015c0210c850006015800103b2071c0e686210dda15f4247848d0e3e0f3c138826501a60d1c10682891a660a0c322937d00b601b400680d11eae06ac37c406d90b6306a02dc00310b648cc91f9241229a03ec290891b089900ae0ec81cd0c420994015864505120d1a015c6ed0afa123c00083cf04ca18fc31080d306aa))) (q (ReplayFast.packedGroup 6 0x46c08182f6819b0f5c35280cd1a5653c409693fe819b033427b8d62819b13ac0668bcd01d235643338d5d1bee20940cc8b5a81d313cc0008d50819b3c1c2798d50816302c411b824323ad02c63a49206814303a4050924102b648fc0a084d5221d028603f801d02b6050491f910f1396135c91540899fd240cc2e3904c810f342c5248cf51e02306a02fc11b00be0bda042c02d26fd020e000866c808b0024022400b8bd65272004c97f0016002401680891c75002e004800b06ee004c0418085010e2754050884d281e38e44934083801200b40418089852620c2041c08312f625dc004800b06ee004c2c39505026200240168089010e4e1c38f91e88107022404386151315002e005893b001203240ff8085010e2354a03893080170024005802d1621002e488884d281e4f0c45f4009801600240418895019a002404180b1114e371c3b087ed130e060444b86c3280222920c0c0090106033405888a71b8e1d8498489872296541c2aa81ff114a2b3445440b1810600244c3800111523c1c28988970cce0b944bd85550bd6086c35385810f1a1e1c3c0879f0f2652742e6830b0da613741294083819a02140418087059a02c413b86d903021d8c3db939a81630ccc3da939a801302c40048891134a02140448083093e0b22066c009110502c611f8085010e02c40668927129638e43d087a526121d8c6e389ab000226dc4af8b40819b08fc0668183010a021c45b8e391171060e1b480cd8162261c04480870f461e943d487631c7618544bd8183019a24743338e630381060e004834d118e000459d40cd930e1aac0428083030603344c88dc7132626a2066c085010e18949bb81ff280d02c600480850112021c43f88890162188c3d187a91c761854443897b26ee07fca03887c8163002411f8085010e21fc71c8880815f13b495a400b847e24ea004c987047e073410f80af00160024058832d010a022404180871e26426c8a391e103260afc906834f049102c6057800b00120224041889b01620cb40c4909a81630214044808705fa44f4a3288b7040644b2057c911001602bc1b686d5010a022404180b112060d2c19d914f21461e8c0c881930f5239544de8e3b13a902c600580af06da02140448083069e453c0c490a2815f02144828953128a237c3f887a710ee0dd2005c085015e150c05880cd0016241446f87f128560962005c0cd016202bc2a18085010e002c45b83511169002e00480af0a8602c4066825706da002c2ac8285010a020c0439627069e501c34f86a320f207fc104897b050e4ddc4774257810a021c1ab889a819b02bc2a18009043e033412d421f801222744828085010e0972066c0b1010a021c0668c131c72503c18e40cd8162002400586f5015e11cc06687b1043e560a066c0850112021ca0788011c7214a448c40b18012002c37a80af08e6254c4588931019a02c410fc34925de248a058c085010e02c419e40cd926222c44a9808512060d2c19d80b1a81e1ec4ac1400b8012095c0048085010e002c44e825d1209002e0578559010a021c058800b06da23641a9913a80170214043800a8163150c0428087019902be043821f015e02c4041909503263bb40048249010e087c0578279120a0d841b688d906a6479a1b0c32d23c509e600480af010e096c04286a12c4e097696a88b884b70214043889d113622c4066c6a12c4d02be00480af04b603342a688a6819b02bc12d80cd0a9a304a066c0af019a25ec0428083010e0cf43d183330f5209744d5861b1c7609e4a6289a884bb02bc2a6825b810a021c4a9893126520cf2057c009015e095a124c191049102be2a686f7015d095e4588931010a021c96a88d4819b16ec10f80b10012020c04383a7019a02bc2a681891d3a134c1eb90930a2a25a2124c085010e22c449888d5280e0824ab689bc819b087c05885bb074e062404180871d3a171c84080cd27f24232066c36f0199087e12480b0819b1bdc4a989310696240a058c0090162096c12e80cf277d02c646e8e650d1e1dfc41940af810a022404389451366304c45389ab1c72186c797861080170cb489c4009819a0d841bd82fd0106022404390910012428cb1b8e1a801302241bd808306c20024857855306e642aa004c361010602241bd82fd0c06428c9b190710aa642ac26f84d5214a42a400485151db5002604180890016002405780b10b76175c84383011b12087a066c36106f60bf40448083010e424406780cd04ad0dee2a9836106f6021c04188dd26c641bc84a92f509be3a721bdd4d7286a382c124855306c20214041907d20fe41e41b9c6f7136615144d2436f8106021c196908a86d34f0c488436186c239946c6808501120da449889a5132e36dc40387a7278623521b4c3611cca36341b4896f010a022429488070f4e0dbc48293c311710dbe04280890a52201c3d380871c7224421b4c0850112021c4a28999182633b498c8e3886cb1e9c2bf4361832639440448083010e39941b08de9049237f21b0d4271cc90d5e44b83518d46589a142c90511b256a4498423f847e0a1414ac5132a850926a358248850b08fc14a89cf1c7620d43d3828512550a5600089b8850b4f0c466423f847e261c4b795430a1a14541978295065e550c28a850d050a201c3d393c306a10a5614288030fa622f414a88c486a3) (q (ReplayFast.packedGroup 6 0x17f458c403b805a1cac60784fb00d500960b2801f8c4a161c7c995050d5e00940cd85dd09c6108420f8635135a007c31289ad07de161c098800104c205e479b808b001a25b4b04402581121894699816102ca00ec3578587026254147c98691004a0c3418780dd07de385c4d680411c7e1a0c1278f36808302240b2804700020584a8281ff1f260984273801f18de436414588fd1b5619240fb82cb09221cdc0208e8b1a8d037601d8313061e0c34a8280250b0e04c412f81ff1f261abc02382f900021a4401184e70e7a03742e2826f0a2e32e45ef81db0755037634883ed0d060c0c92e91ed2252412487382ab034a03dc03a80dd08a62264a1d927f08ba4a2201dc6af008e54147c980010076138c012817709ce49020bbc173007609bc28b8cb90a3d0596044833100260584000836d02d2139c909416183620004312855b257e059201ac03516d504d600082f50a8104b65a08b0902c22d1458c8629017504966858d1d196a0e0c69040d598be335c41b8ce880830004092959a803f0004044862703fe007c0fd800310964aac020869701aa04b4b038e8d1825035600193ed1676152458e80bb161501060fd88570f7221543e4884d0fd61e243af94f103fa340cb0f80d516762c9c58a89ff11a213ec020924281ab1cac667401f803e340c6a38c4f14de05fc5b8401f8002022431381ff01aa007c5198a5b144629841a7872b0a9258143c3401f811204d46948c33003e322209ac1ff011204d4631870d184d04d600080890c4e07fc08d82f70f0e1e3c95587ad05060ecc7c984e70dfd035659d8b4f16262d644fe836b164902563a78a7100364e4c14f4089826a05ea03bc003021901863678bfc806b061c0e740098c42082c0aa80f90be21db4310820b02aa0624891800102f2154c00483dd02ba1f7a004c63f2982125c48481770112098422981a900c200d406a80950e5201dc00482b323b9088e338824c8443170419f41558312188489180010aa617d420d842d0be2055419f863f0bdd087e2f5852683f30b940fc421d805a17c468c4213967635c4570835f1825082e30388eb0b71069eaad814b9b3e3aac3aa937a81f7206465381dd0b55011e109804680d7303c0d38a14808f5314019806b008e07ec42687890e5603ec3f580030d660bc417b8661287a00047c98a250a2e154c1d99293096e5852019c06b0b4e011c0fd884d0f12161c05b81ff0e56244c34886af04160bcc01986df2ade1a0a019c0b70416189410981ff008e07ec426878900060bcc0a593c102263e4c5c28f79098a39e401942138d6601ac011414b8b0e1a4435780e10d061a041718893099d01ae023821300d60874a7886d903f621343c480b703fe0bc432d8113000601ac0e6814a843b161c10982bd0766011c05b806b03f621343c481ff05e2198439587eb02261bea109c213008e07ec4268789016e07fc17886550cc2196c3f5811300023e4ca7883b30ee6524a109c1fb109a1e2405b81ff008e0bdc08a89ad0dd23832023c587008e515c02380b70d5e000c0008f9316761f6427180252afe154c1f6929324820c3425f4047800253c40fd94490d0e011c30b90d30e75011e0018001008e2cec5a28f930b0e00ac0988b411f16189c38f90d9064621b420f825f088507f60fd884d00061a1c3a38db10c9907ee00182128373084402b4111a9e21cac36c800310f6000460a410d8442193c32d93ee820f0bb410e84db04a5002600482c281eb002438240dd8012487203bc0090fa1018e68e8ac70496306a01dc58726a6018c1e2828d2a0a083c1de803b001a0f1479286af0d22161c031828d2a0a148c0b9819b044a16bc08f832103fa58340e5850680c70f8401d800d0d5e1a442c3841f2a0a148c0b983bd078a3c9474b80dd1e3a0c8c12a831f058e536c0dc80d11bba58da01dc5872b7a161c01d819b2456018c1f785bb004a403c03b846f1f261d6c91988f70f9e1c9c07a808b0622428207ac03b24560fbc2dd806300ee11bc7c9875b246623dc3e592e7078a0ef42c3828d1e461a4478e80f51eb101de2c3803b033600949158063087201dc21a403b8b0e00ec20f9352807700ec0318f230d5e161c34885d71c8e1b1408389890631041e7c985bb0842403c1f780630bae00bc17c82332302161c0988dd312924794549914921421d9c390831080c700ec2c386af0bba4364191822500c610749a9406387be161c2ee92f5020e107c2108062820f161c15e86f526b2269c68e40638b0e177479186910d8a10ec1e285b500c63c7406ec10d020d00ee11b803b0b0e02dc0cd922b022648fc9a98077804a403c21485af247201dc9198475287501de06e845700ce0fbc2dd88f70f964f1c973811103ca07ec18b808d23ca485403b914c82230f0479185870d221abc74b83a501eb0be407a810d0222443c39a914c80770f841ef821f2472044c1f78591247e107c2139221201e545c01d80dd044648ca11bc587016e0fbc2c886af248a177486c802507c20f7c10f900f2472116c089923f083e0af491086f52a2e00ec9ac83b92465087e2118113247d066610191d0832317fc2ea418987d6276476d8633019e02f4a84418386ca26720c0d507023650b20a0cd330c4207f453882d50c8904b635c884d0f121cac50c80e9183d040e01686b9109a1e243958c1081d3) (ReplayFast.packedGroup 6 0x2c348868f13b2029c7a98e090efa3e840b68dcc806f098401b805f056a3bac790405f80521a4433486650d1e029c76b86f516f9013600586910d263dbc1f889b0806f00a43488693079200dc01486910d1e1a4c373811304c252ec0168381018607ec426878901f612e49bd8b3d0406044201bce9904d23b7a014c037002f022c00b808f00523cd4b2d826b0652005c047802901163cd4b2d86911e4e032406e403781de00dc02682cb0d221a3c00a81d9039635ec113808100be084a01bc04d006e1a3c7df809b002a4da45fc94fb29da271c68c409b802a028a026c09b00060344790815d0099026e01b809b0a223d3204dc6930d361a4438d81af0d7621343c4809b16762f3caac801515b9026e04d83b30d261a6c348871b035e1aec42a87c929e2176421a843102be00b4790409b8d261a6c348871b035e1aec42687eb29e2038c04d8d3d01ca1534282409b8d261a4438d81af0d361aec42687eb01c653c404d40e58d261a4438d86e31a7a534c7c540e38d2653c487d8cec81b30ca406e81c505a503461948f20806f00dc089802d1e4205747bb40378d221a3c01b801503b235ec0e5808101b2017e34880150d1e089c068805e81b31a3c68540d18d2653c43478691002a35ec16586850dc64ee4020833301b21c742768275184d017e347869316e2351c02f8d7481031a4ca78868f0d0a1b8c0ce8a61008229ba01bc03701d603cc348868f002a0a9c108822701460854071403781023efc334866501a253ec01b869105f6113c34786e3002a327c11380a3070a038e742823b1b4102067df80cf01010136026802d1eed0376348868f042206b206dcda1081e3a62061cfbf0d1e0cc434882111d1e055c4b08ec303660d4c78440a38d221a3c19a4081860a11e4153407788123d0a005c00b00ee57b403b8081065a01dc4d3800a810301dc00594e518a232dc005807712aa028c061808116761a343d7875729e1001636a80051506545a061cba10103028c03b8009195e1a24005866709d6020428694f10081028e0618e52801732c459480a30016030c10f8cae814701dc051800b168225542c885eb1ca632ea06ac5bb01c5032e1a98d3e8187002403b400b996e002c59440b18b020d64175869f043617ac3c287ab0f2a1e643a2879f09b21732005c6d900ee002465780b10016205c955877b0db2302460185190c1902c603b8009195e0b9c36c800b040e4c12051c009195d020659486eb0dd21b7403b8081196e02c462880a315620824659931f17fd02c605880c319621bac37486dd00ee17ac04040c3a9ca01da058c077001232bc37486dd041a1574108832f2301028e37580770dba1ba4a304081aada32ba03bccb500ee0204123868712aa164438d81fb109a394c3a34081996a01dc0408caf0e3607ec426881901460b140ff81cd00ad028e65a8081288a32ba043c2e702dd0206000807780ee32bc04080231ef5020665a80810d0e255404380a303f5021e65a802d12aa2e7434e818e810332d403b8caf02ca07ec4268789016e2ffc73d8b2880ef32d438d81fb109a1644016868712aa394c3a394f11ef62ca40078cb102ea2ffa01dc6870e8e1b4c01d406d82be0282035c2530da60aea021c0430e11016e94392930a424562029c6cf0611009e0e194890751002600480010aa500260139545001256cc197806d0d8101063659562804f398c0008009004e071c310804126d2125c64f40418c42071c891802700124de476193690a2a4c947248671269636b42d89643193e1ff409c842b02420654484804100a6134c76c40538b7e1d62020cec709aa0c9a015d1cf082a4722013c0090c42398c0e38027065e5514ad9805b0d81009e0048e6306da188432283550c4e192c00080c30056145499285930e3e392433894f11b5a16c4065802680571884325864508de00040154027a68e0ecc21582d901020522004c223004e18942d980090512398c325864508de00040de802b8b9618e2013c6250b660024144864b0c8a189c15e92c5068a02241d980411a66000417a84291bb253c4333930f07361ab49e6871f0aa6021a004c027001200042a0862501120024731802b04e2219a015d325026a119a013c625004e119c7774027857a0bd406d86251a66022400084c3098e199c98782b90736154c356836d004e1f7c07c842d0be9009e00482f5011200042f9400980020af402994f11cc6189404480411a66154c38f86d51caa01ac33392cf073600241de8141037e00ac013807703d202c40ac84388163189c1d992c50c7e0a6c0c9808786da0b64040c5cf09da078405890371a06410c2908fc280ef04bca8c402b82820af41de866701120db4312802b008234cc665811f25ca04e4a3482fb0502020427685ce8013199c004406b9cc614540e08009857a036c044836d0c4a16cc00081a105aa00240ca815480a755ac96340418002398c029403b80ee434a01cc7890da21cac1d840338d6600960128001011202dc0ff816503f621343c482e910aa1f2442592ab005a00ec01980e52a4e00e47558c1d0082166c12040418082166c51040418a9a159a01cc1fb10ae1ee40964025811200046378c1b1a422d0c1a78041004a346403581ff0072035410e812480d70d3c47940418002021a01dc02d03f602dc42681ff0f120ba401d8b451612)))) (q (q (ReplayFast.packedGroup 6 0x1c6c5528ac9152e07bc05d40d98e36022c53a40d5909a07ec38d40d18b2206e200bc0171f71033617c8609075d032e0fe82d7288a0e1a015c00b0bf217c468c80c70bbe032c201802b0c7e1af2065c00b005e3f841ff815d1fc900ae00584030056002c2fc85f11a32031e1df86210951030e277800a816302c4157876481631b6413981850ec21d8c98487b705ee09b41bf40ab950e2c0c593824516d5029e90f921b0a42450a00ac0151f65027e00a83d2811f0054397408186da04840a481950a8a2422022cb7105ce313a01fc0450ef1009e04086b3011e008c01f9505005a07fc34d8113004e069a01fc0810c42023c359803f0026029c01681ff16de008c000800b23f60b2caad809f029613fc6098129167636c4571875d1ae5029e16f9522811f02043598164810b213c1318ff48103004c04084450016023c0e5805703fe029c27f8085179d029e02b81ff088a029ca448bdc814f015c0ff84451c1e21343c4810a811f074c0408445005a015c0ff937f175902062228b3c80ef0004053402980ee00a463240498732002a014cb39005202ac0478d0309fa028a014c0490a5a00a2024cd03015601244ba808e80931b2c34687ae8053020468180ab06a60be41bb8029068a188c728846706da4c940248440815702047318ba881470b941a98ad881370d3c14b408f99f60024040cd0300ee340404080128117000c2fe40819822340400185fd18ca01de0e5802880bf0d4c3c540299a06022c000802900ee355c783805f0a26199c6a986a704362d4c17280cb011d01de59c80290136296c1038077011602040058d030d96357c3988ebf0b0634a419c86e48103026c01480770bee55e43988cba80ef00a403b808119122fc40518077011600a46448f07171e144c36b8d030cce02c46424081810200a468040818012022c2898f070dae340c0408b0b15fa2d4c33380b116a9020604585130102199c67e40819a06022c78380810da62dec0558c2c8103022c7838ba90d3e0d3c17380808157081c0834081843634fa03cc3b5001500a651f807900062ce4014805703fe03a46754029811600a409f81fb0006213402b81ff16721e2440c937105e2045432f836703ad00a604580ab0116000401481fb109a1e24045805703fe1cac04040ab80022d4a051c0091905026e731809b0f121ec4681808f1e562ea204dc5551751022e045808f80ee3192045ccf918221594681402980ee00a409f8bc4810300046164077967201dc6808d030d2e07d40814077865601e403b8d0080f32ce402b81ff010a2ea203bd5430a2656cc0059545065e01dc03c8b4729e200244d38b5316aa0ed426080cc80f3002403b807901022f140498a56810355140048d2480f35514a78832f2b66002c03c8bb71a061b2c4d38d270bd20b04565834101a901e603b8d032a8a53c419795b30016550c27583b500f2081c51c40798982269c52c4077aa8a53c4ad9800b167629545e1818119d9017e0048bc4809b0814b2740439a2a4e0c68f402985f2004a00bc455072e06da00ac01502b2005a00ac017002a00a4021808f085e3f8a021cf2100521a3c005869300863c3c1ff804c808700a4347800b0d26010c786840b009b145c78c4043802e1a44349883a80531a443478693009a123c0058f2107923c34016859c802f013400b848f08da010a00bc01700ee002c014840d00bd005e03b8029002e0132014c07709d6002c4b58db50052373203bc0771b8a010c00a90d50ae23f8a03bc04d0086031c03b405f80161a4434983c92196010c34780790ae2145a021c6910d26017c021800b011602041e490ca80ef1a4434983c900ee002a040c08b0086002c02f809b00ef020403b409b91fa0132045c15d0115010e045815d009a123c34786930136010c7bb409b809a123c00a868f0d26026c0218efe8137090c02f408f8d263c6434780428117017c00a8ef304863c8202fcdc90116366c02f84d51b89017e6e4808b1b36013402f842309be36e202fc68f0d26145c02f86930d1e1a441e48db50dce002c275847f07aa1a6c016831480bf1a44349848f00160f2402f8dcc8117050c6d740799e763cf41fe8db4809b00547f14037824e2eea014c40b081e371200bc46b001622640404015802a00dc04d40158052005403c84950116005c6e68f53088e03440268fbf066d01e604580290cd2199403c95611b9a00749654079802a00a476d8f530c7e013200ac08b0052002c348868f002a029c6e680eb11d601fc7a1801d07d23d4c1f9897d1eed005604580290d2219a4332868f0bba53b403c8dcd005a005410882271b4101e6075807f003a01e2045c08b002e00a434886690cca023c48b89d908d600c400a863f0bba0adc39694c107020362047c029011618bc038803700161a4434786930792128428b855f011e026e00a85bc811f3d8c7b7813b1e85022e014800b0d221a4c1e4807100be05c201bc69104c2084401b4081882e10347a140779e7e103c7bb405f80be3ebc6dc405f87ea100c6da4037806e098402f8029001602047b78e090efa4f846e6897900ed0206014800b0d221a3c01682271bc23a8c3be95ea80bf00dc130802900161a44347805f010218fc01694ed044e23f405580da810309840148037001638243be8fa11b9a3d0c1fb8f53122e007441e405f8052) (q (ReplayFast.packedGroup 6 0xe140a4813f1cc64b1400480ed0036123c005807f01a6144c02588d715860db40268071192e2f641a98d7880e3002c2fb8433040a4622026c13b24b6494c1f9924a8037004429694f10a1a059c9674011829204fc73192c5001211fc038801b001610bc99294eb0ce6054c266837d025201347498d1b0d961b6c3c8801101422cec56f94cb17a1028627684f8809b08440a580a10a9a0134631815709da463a026c6cb009a2a3c54085032b9901360268e6d0ee102860558aed03e2328200dc385029204fc73192c5001203b423f807107de01fc069801b009608ac050815f0ba20df409485f7029613cc0a081b3231d052e59d8adf03e2323a0a0c4f305a216848c741298012325c5ec8d7906a604a2050c3ef028202820a4ce63258a03b4aa1842f02be002c03f80d3134e006c1c2822b00da05060178ea7046a0fd48bc413f826603c40af9542826b053459d4133826610bc39f41339cc64b14076807f01a61df400d801d0de604cc31f84470e7e177c1b6806d02be04d4257819482771904205860a826b002c036815f0c3e482a099c623032e1912098c05301920c6c065412f8192002459e412d81820024634412997b22b9464b81f916c9049e21881c90015049659d8c1314fa07aa090c1330015047e2f58002822f21240214115911600ea073c5eb020502e63118e1080af076416d86230c96015c16d8623035647ec6e580e71531025608d80b880af4e4431182db0c960d0416d86230926072c04a4025804a0d1402b41138d3e39dc13f886e8007000c689404580060112088c0030e39020e001808280c7000c031410d800658f2085c0030545025e0018096820f000c1ad410380063462080c003044d03ee001873681f3000c39840f3800617b2077c0032af103ae0018d7a81d3000c74440e5800605a2071c00318950376001957281b7000c46740d98006276a06ac00319e903460018bb28197000c56340c980062d0a060c00318dd02fe0018d0a8177000c4c140b98006292205bc00314c102d60018b12813f000c5a7409180062b4a046c00315c1022e0018af28113000c69040878006313a030c0031ae9016e0018d4680a7000c60d40478006309a01dc00316e100e60018a228067000c537402d80062a12013c00313f90066001866c802f000c68e40138172046c4ee40038006009c0238027000600b400b80b703fe00640fd884d0f120ba425580130d6600a42978089010e07f200bc01300060224014802703f6213400b86870a66014c00980030072530a00bc029004e07ec42592ab003200ec04581fb109a1e24a248687002e186c03082e904062cea013c003005a009c00988af0b2500b600180130112000c019801900b62f9c05b811303fe53c40168b411d561d54086405b8d9a00cc00c94f1005a016c5888db1109a503c3aa81172b25016e00c957529e20b3a01dc0130112000a019c0330006004c00c94f1007302240fd884d0f121a1c05b81ff0e56556c3aa87468067004c001808903f6213400c94f10d0e434c7024013800600e401d801303f621343c4803300b5022e4f489ed13c654ec4f3403b80061acc01c801303f621343c4803b010e0d1402b80b7181e07fc3958b36810f168c09195908077000c01c801303f621343c4803b00b702dc3aa8e7b298500ee0018019007200ec35980230db2004c0fd884d10021fac3c48ccb016e00a40ff82e909f6380c14781630e2900ee25586b3005a023404880bf018225b41b885a302c200a41a3815d00b500e600986b30032000c01c803b03f9015e7af8122807753c445681228073004c0fd884d0032000c34380b703fe00e466381fb00762132021c3e5001500660008002802f27a45a095d31441000e001801700ae07fc0168b1100322132007cd7d15d2310c0078c9a802f073400b40038006345200cc8190085005e00b8003019230540018c690006345401685fc802f07fc00b81fb109a1e241748017003200a2021c02d00062cf40219607182900660fd88550f9221340ff8819022639040168042802f072c009400f8eee2da2001c00f002e000c00c81cb005a31c46358b1110964aac63680290a9e159a001c13f0006015c0ff81fb109a20649c18c19005204fc0fd884d1002022c5a289f3038602d2007c087001e3072043c0870d36099a045c13f00ae1dbc0fd4087968a003e0168b1110964aac4268819002e044c043808b270607fc02b800f1916543c7c58c12811734245c98c18810f03440168b11109a1e2440c8017010e18648759383076607fc02b809f02fa003c014867900162fdc6e78115182e50e459f40178e36022c05d81fb109a1fac00b800b00520a74631800319ee17f4607401780ae07341f781fb109a1e242c880290196186400b8b4512be307200bc1fb0176215c3dc88550f92213400180d5181e2c246098bed187214941508151002d035605d8e6b166e2cec58c84fb0375034660c8b411cd6347a05dc0c9011707fc00181fb109a20649c18789058a1cac60c4087871a034406a871b000607ec42580bb01b6021c045861915e20744550408b81b62a5c05d80d501b61a1caad87470e36000c0fd884b010e1e2440c80d9011650e45788ad5096a43aa043d55b0d0e36545578a9514ea2aac63187470d2e021a06cca7301b22a1a05dc0190176036e0e681008177) (ReplayFast.packedGroup 6 0x15c01181010006005c2c180ef02f24a8c02280410192022405d80bf00a6018c063803f0d42574c173835f033204ec0c181490c5a18ac3c687870e26035c1ae87a90946001c7be40238072006402b93450b4e008c07c80ef005a011602b80dc8083015c065403980ae00e2016c02d019100e602080390c4256f42c593d30089010601c80190082011c1e39463008b00e40208001008a00a2023c6210002566401481e7008b052c2a9806323d9010608180190c4207cc086403980ae040c00180eb01ce000c02b8130805b032c05680d0803300b401d80391676027c00c8070805b00e40228203005a015c046808b02021884a788be9003204440204045807253c45f4801903d6021c60980fb0a1500e60ec802d8192030401c8047008a00b45f4801929e21b4442e93f7020a1ec417381eb00ba016c042809080bb53c400c81eb17d21b443a587ad10ba4fdc08287b105ce43ec2768111010a0182023c0390032017402340458072006406a804500bb021c0388c12808b0064060803929e203bc31182e7008a0d1403480d9022a0a5c0ff834901ca017469980232b7a54140f28137036a332a034c34f00d1011606a8083018100e606a80c917d2006401c879100a61b4436d8531005100e6000800312be00b400c808700021b2c00180170052160c29882070dc900b606080d5019200b400c80390c460d140e694f101de022404d8052807300b400c8039008a073400c94f1024901160008096807303bc29a83b30072222c0388044807307fcacc8100805b0ecc5f4801901f200e406a809500ee00b4054806f0142080c35b40a18d96196c01984ed053101be00c806f0d960282054c08b020e23b2050c0f9016201c4019402d8076009c01686cb285e051a04ac0390192000408080f9012a006407786b680ef2cec03086cb016e023400c8f051d7e000c0ff9598807303e45f4801901de00e402d80c5008d00e60778be9019203e400c80770e761fb404180391ccd020e00c80f901923c0c07780c90c4603e400c80a080ef03bc5f480c90c4603e400c808300ee0286037811b069e03a414b408381de03e400c803918261cec00093090006081c17b401f8436146a00cc0dd0052015c029808901aa007c17c80a90031007e00f8083017d007e06485490db21b5c17380d1003e000c05080c0803f007c1a780c0803f127436b8113003e040a058c11b016104eeae9820306c504e691491450a42488a08cc1390232050480441398276403a04ac09501a901be037805a823f0b943518d3e821f055c53e81b30fb62582070c0f31b7d00e601c811b008d031e064805300ba07aa03bc0f91e0501be01d811b006500aeaa285f2801b00343ab806e801b0ecc015800d00ba03e400180ef002e0064087405d8006081c064400d80de017421483c3083a4b1400683bb051a01dc198866a80ef015c1a18fa109110176015810b000500ae000806f268a172cadb9505258a00ac02e80c70bbe18fc03b405d80de00340f688a100ba03841b88e3e80ef161c0cd8604805701bc9a280231cbe0004adb86212a0a0f1c9628057041e36b40f6802b089608e411d813d04de031c2e992bf027218fc7d58ffc80df01bc081810d00de040c1e0811e80df01bc03b8151085205540ae81611bf6550c2f58c6a82c317ac683415d82aa17ac68d415582a210a435f86952a86002403b806f02aa0be464d8d7916d2086c17281a31a7d05560aa8c8d16760bb4758802882ab37ec096415180ee01bc004810d021635e46b295451bf6325a03bc6c300ee00242f58bac80ef1b0c5d7406f891e01dc6a5814f00dd0536086810b17b104ee09d92388297153c2a28060829314bc05f41478f624e6a005c3f1001505061fd800a827f0fdc005413b87fa002a094c409001501ce039800a80eb01d40054123882a002a08cc403001504362f8800a821717dc00540f7880e002a07ac40f001503ce1eb800a81db1a3433140ab8d4e2112054c00902c9019e2768066814b002409140a189da09f2038c535033d019e29a81e080ab13b41d6404d8002021c34685a7021a03cc978810a807b046c4764011809a398c962801b0c7e223c01e8055261e4b3c3398153099a019ca78801080cf0024731813f009a052400d8627007a03b431f888f00aa4c3c9678153258a19cc266848f01a62b0c0388c9717b202a46bc405581da015201ec04d1cc6006c447863f01da00f402ac42f02be034c4e4403d9cc603b49678147009a006c447803d00aa0f5c005848f00ce3f2c4e980a10b8643d426b91be8143496c26b911680cf019c2e187592252135c949405581da00249628e63009a0e140a4801b111e4b3c0a38153261e19cc266803d0c7e0154050800d0156274c328823923790286929927b2236064476e403d80124b14731804d070a223c9678153261e19cc2668055028e18fc0a4813f014a028408c803c80cf476c26f84d321f100f61ec83db00ce19cc2668129240e44948eb90e5216a0a940d2821901ee00f406b80f48253135c88c90bb0966173a050c67303aa133434a8627014204647a8927b21b6446c25984d50bc611ec67b41198bd6068a055c3d1047219d48e640a1a4ca471411c91fc80ab123c00583d70dfa17c40c5926480370134731801b0e7e0e14076842f02be01fc08c8054809b199c0af89a68037))) (q (ReplayFast.packedGroup 6 0xb68b285c7231500ae4ec83eb0c661924311809480470114041801b803618a45a0401b8036171c015858105ca1a3434f86cb00461bdc180802d10861fdc2744023805e21bc01187e0805f00ac34f82e50d961a342c0802e8037006c015858105ca1a340198359010900ce34f86cb060e1e54017c843005b127c014402b8c52086c00d80030111006e1a9811e800f006c0038051099500260488008804b0564004401d82be002200dc14f0011005e237846b005a177a008c077014627ca006c9f3040e290a005c0791a2900260228033004a0124053802b0012000c005817300220844227809b129200a40128003014a0b7400b8d8303c658c40c6800c8023029c004800312b6002e116822b019e172c0188869007d002601280570092000c1e480110012006c03f801d07d201a4005401b801202f49aa83eb0017006c005402b804a015c00180a729e200cc059802f006a011c01284eb00560b949fe8041016100ae01284eb167600dc350803d00f212f43f492ab0fea009427595410a9a00ac031403d9bf6018201bcb6b16d2086c35380f31cce0e8c33f4035a9e200942758047029a00d459d88ed015500d60218bdd008602b401e80b0805f02cc01980a7013e00bc0128035008e00dc0a6807900da4884727895a806b086c09a80350a9a021c6fd8062810f0bb4043409f814e027c11640b380920092058d4d9179d02b650593fd14b902ae0238b0317ba0bfc021400ba412002c90540a1845608b40188290810f020408d8086803702ac0508bb48027004c096400180360002055c0130199003e009800e800b004c00240a980261fe2053ce7f0001029606f80008143004c304409f80263dca04dce510001026600981a2812f57bc000409580264da2049d32500010246a0b8000811f1ff4000408d8a1e0002045c6ab000102260098c98810f004c518408580262fb2041c013171502060098c6280fb004c6364077802628a203ac013163101ce0098c6a80df004c634406980260db2032c0131919018e0098b2080c3004c58f405f8026324202ec0131555016e00080130ffa033c05e847902d501661178000809314540004009800253ac0008e630026016c017806500b2002406780bd01a6402402492250c5e11e4917923b056217fc907805d2a5e01d403991f31b661db4170872901324272024c059001202f4069811880130004004800100b200942868e4f089e4bac0ad804880bb00940d281452211016e0008059134e0004731938e80b300040048001002645ec02d805d201200942898a7d05de08f401791f3056e0b841ce8059036501760ad802480b745ec012805b23e608f40ad900880b7000401289a705aa056c00080250a1a0bbc017822900621e0c00b40598a9a48da02bc50d0001014e289800080a340b40004047808a011c0278ced0026318c6fd856516f1013e000801318c601145e08b5105ca002467782070b9e2b62023c013008a011c5a885cf00022f0402780ab2bda3502027c0010f2a1e242aa800919dd011e0238b36809b57b40004047808e004c631802305d9012e02f8554808f2e9c022ce63000100e65df852715f5004e000832f002500ae07994ac802700040048001052a56cc01981cb007200ac023832b01e2004c022810d029a299469b80931ac9004e0008039052a00ac05980390056004a023c0012b6600e40858207008b03c41089180808701e408e401180220002020c0791e8100fe1f38048807715142a78d0c80730004ad98001001200ac59b8001065e269c020802b052a2ceca78954309d600fc0008295167600aca78832f2a8613ac87d87ef0f0200ec5a2803914f1010601581dd167900fe5b28b690d421534070403b821616aa01cc0012a8613ac3a883491ce100ce4d38000805b0004116808f0cfa5062015d5450001006600c812301ee409a00cd03f01ea49a2006c00d014d005e1f48048801b1c1c09f8138800f000496781590002005c9878673001a00643768009000e4b3c35686ab0dd2448c014853b0a7e00b472f88fd017218fc00085532a86050c040401780024c3c355853f0a761ba4aa18633005617cc00b402d80024c3c35586e90065003600086e92a8600b4006801100fa517c44f400d800200b498786ab0dd200a429d800d0067190c21c847910bd0036000930f0d5a550c96780090422043c2a9800d11fa053c2e8400d886e00348c7919309a6462a016c001261e1ab4aa18009042214ec35586e9224618cc01580170b96530407e402b80021ba400888ff024d009e333800080331324266919d0032000400186ed0dd2550c09980010cce045c227803100a1009696780008033000426692cf261e1aac00c8153087500660a98120800f000400e80070cce0f0c266804b1091001e00c84cd0096001a00cc0011c0214fc29d802b009e005e000930f0d560482003c001003a0164333804280070024000c0010006009400c4001800e030401480dd002e000c00c80870002036401d814b014a127c34682a90065005e0038003003200b400b80b50d42153c346847b1046039407193450099005e1a7898f0b1a1a3400b8026805b000c0008148802f000c00c80db0149000e0448007018200a4029834f0046032417380030d12005c2c186a1093e09ea011c54f0051001e0ec8023000e011407c80c6800f) (q (ReplayFast.packedGroup 5 0xac003801f005a042c6208018800f001c0068027002600ac0298029007a15241768045005d001e009800d011600ac085804b008a025c01b8006801b000468d80450056004c002800d00460b94008d55d264208c4a11400d808a00ac009804b00022eba005c02b0026000400580450036004401a800d000200ac506804b14d5001e0038038807b001c6764037800e53c201ac00700f500ce00383c88063001c5de402f800e2eea016c0071a89007e0038cee8033001c61440118016004c045802b012e007a006c11b0031002e0038047002600ac022800d0046541c008878700164aac002944a804700045ec802317b90046015849b040100360228a0b14d20034008401f800e01e4a78810b055a149c53680450096283a009c013000201640394013800e01bc00f808100f2004c015401f800e030c040401380fa001c0408029040e50fa004c04500110006000802d0025002600482648003000c022802b005a00bc000801f175900be0168d14803f0b941a9801e805b001c0168081005e0004015869f040e2ab4607402f805a001c027402d808a00b45da80010d3e00ac103802d01062ab45bb402d8056126c035402b825e2d140228591000a01d40158af9289621c43ea8325167d00ae04580930116025c00394f102162d040ee881a8037001c02340198216010a00ac01924de4a3c0949048800f015c003400580361a8c313802b0116009c0268093000a13ac02b837d29e200b40178353002a2d0459d861929b900bea78808100f2126c87d87f30f5a1fac3c8802f1682042c40f402f8d9603b4a65858300ba03fc02f402d80560134013805729e20df4275808b0126001400d8627005a02647388064805b009c2758353002a2cec2a682512b5211fca808a7e802b0d4c04586cb05ca1ebc30b86450c860b2c1bc87b30f2e4bf410b85df1d2a0052015c02b0002343a015c00100e6006c000804b167d006e000801b17b2008e5ed804d179e009c02b8bbb03be01c200dc001175e009c026805700362d0459d802315f5006e026802700ae022c049801a80471864038401ba9e21b2c103810b0b4a00e4a46861700f22f4c15080ae8003011400d86290002000c2f58bda8003000c00d86290b76189c0118049000200ac108844f0c46567c047402b804a028402480fd005615ac2a985fb0a9a2f4a015c39f0aae016a000c049000e189c00185bb00560004016847d17b500060248003089e2c04000402b809208ac018812b0003000408b40238006006c2dd8627005601a4011821112c2462c0549186804701a431385bb0056008c00d86290c46448c110834f1705000600e8001024d) (ReplayFast.packedGroup 3 0x25000e01640058003008a00ac0098003001e0014000800d0a9a00241768030801b000c00640098a6a13b4004400b8016001a007c0011a35002e046800a801b35940258bd08017001c013848f0de20082004c0070d42153403380551ce60ecc23f8871086a1f4c08440078006001c0048045001e00ac01182e5002600140084009801a009c0298013001600a40068007004e00ac0198045003a00240118553007600542e595b7002e02740ff95cd1a29005e0458016800f00ac0038079001a009c275802924861fbc3c087f30f22042c1039340800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39232 : (runProg 6 (evenMask 217) (s39232,get4 s39232 0) p39232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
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
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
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
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h64 h76 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39232 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R Z6839 u28 28),(R u1 Z5 1)⟩,⟨Z873,Z4953,Z7715,Z873⟩,⟨Z1827,(R Z5522 u93 93),Z1827,Z1827⟩,⟨Z2726,Z6084,Z2726,Z2726⟩⟩,⟨⟨Z194,Z4071,Z6959,Z194⟩,⟨Z1106,(R Z5203 u90 90),Z7831,Z1106⟩,⟨(R Z2052 u38 38),(R Z5625 u109 109),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2963 121),(R Z6288 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4366 u127 127),Z7241,(R u1 Z405 1)⟩,⟨Z1358,(R (R Z5323 u90 90) u117 117),Z1358,Z1358⟩,⟨(R Z2268 u12 12),(R (R (R Z5730 u38 38) u102 102) u109 109),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3318,Z6520,Z3318,Z3318⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R Z4540 u38 38) u102 102) u117 117),(R (R Z7529 u28 28) u116 116),(R (R Z676 u16 16) u30 30)⟩,⟨Z1634,(R Z5426 u93 93),Z1634,Z1634⟩,⟨(R u57 Z2509 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,(R Z6710 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,Z6856,(R u65 Z25 65)⟩,⟨Z954,(R (R Z4975 u93 93) u117 117),(R (R Z7746 u28 28) u116 116),Z954⟩,⟨Z1848,(R Z5544 u93 93),Z1848,Z1848⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6124,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z294,(R (R Z4211 u38 38) u102 102),(R (R Z6999 u28 28) u116 116),Z294⟩,⟨Z1129,(R (R Z5231 u93 93) u117 117),Z1129,Z1129⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5646 u127 127),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6380,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4402 u93 93),(R Z7285 u116 116),(R u76 Z470 76)⟩,⟨Z1390,(R Z5347 u90 90),Z1390,Z1390⟩,⟨Z2310,(R (R (R Z5752 u38 38) u102 102) u127 127),Z2310,Z2310⟩,⟨Z3351,(R (R Z6562 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4636 u109 109) u117 117),Z7579,(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5447,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2579,Z5974,Z2579,Z2579⟩,⟨Z3593,Z6744,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R Z6876 u116 116),(R u1 Z42 1)⟩,⟨(R u20 Z986 20),(R (R Z5005 u38 38) u102 102),(R (R Z7766 u28 28) u116 116),(R u20 Z986 20)⟩,⟨Z1888,(R Z5575 u93 93),Z1888,Z1888⟩,⟨(R u120 Z2920 120),Z6184,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4272 u38 38) u90 90) u102 102),(R Z7097 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R Z5262 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z5670,Z2171,Z2171⟩,⟨(R (R Z3119 u116 116) u128 128),Z6422,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4432,(R Z7353 u28 28),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5369 u38 38) u90 90) u102 102) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z5782 u127 127),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3413,Z6620,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z787 80),(R Z4694 u117 117),Z7602,(R u80 Z787 80)⟩,⟨Z1752,(R Z5472 u127 127),Z1752,Z1752⟩,⟨Z2620,Z6010,Z2620,Z2620⟩,⟨Z3637,Z6772,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,Z6894,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,Z5040,Z7798,Z1076⟩,⟨(R u7 Z1993 7),(R Z5597 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6238,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4322,(R Z7165 u116 116),(R u71 Z361 71)⟩,⟨(R Z1229 u84 84),Z5296,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u43 Z2208 43),(R Z5698 u117 117),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u126 Z3199 126),Z6464,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4494,(R Z7491 u28 28),(R u76 Z596 76)⟩,⟨Z1577,(R Z5401 u90 90),Z1577,Z1577⟩,⟨Z2455,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2455,Z2455⟩,⟨Z3454,Z6664,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4926 u38 38) u102 102),(R Z7646 u28 28),(R u1 Z817 1)⟩,⟨Z1797,Z5501,Z1797,Z1797⟩,⟨(R Z2663 u116 116),Z6046,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3689,Z6811,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R Z6843 u28 28),(R u1 Z12 1)⟩,⟨Z882,Z4959,(R Z7733 u28 28),Z882⟩,⟨Z1831,(R (R Z5528 u93 93) u117 117),Z1831,Z1831⟩,⟨Z2735,(R Z6094 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4107 u117 117),(R Z6969 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,Z5210,(R Z7840 u116 116),Z1113⟩,⟨Z2061,(R Z5630 u109 109),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6354,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4374 u93 93),(R Z7252 u28 28),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,(R (R (R Z5734 u38 38) u102 102) u117 117),Z2282,Z2282⟩,⟨Z3322,(R Z6534 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4548 u38 38) u102 102),(R Z7544 u116 116),(R u80 Z680 80)⟩,⟨(R u80 Z1640 80),Z5431,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2541 121),Z5906,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z6718,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R Z6861 u116 116),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z4980 u38 38) u102 102),(R Z7751 u28 28),(R Z966 u84 84)⟩,⟨Z1855,(R (R Z5550 u93 93) u127 127),Z1855,Z1855⟩,⟨Z2836,Z6134,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z304 7),Z4231,Z7023,(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5242,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5653 u38 38) u102 102),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6390,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z484,(R (R Z4408 u93 93) u117 117),(R Z7290 u116 116),Z484⟩,⟨(R u76 Z1426 76),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2319,(R Z5766 u109 109),Z2319,Z2319⟩,⟨Z3372,Z6572,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),Z4651,(R Z7586 u116 116),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5456 u38 38) u102 102) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z5982,Z2585,Z2585⟩,⟨Z3610,Z6752,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z6881 u116 116),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5010 u38 38) u102 102),Z7772,Z1023⟩,⟨Z1897,(R (R Z5580 u93 93) u127 127),Z1897,Z1897⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6196 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4296 u90 90),(R Z7128 u28 28),(R u71 Z329 71)⟩,⟨Z1177,(R (R (R Z5267 u38 38) u102 102) u127 127),Z1177,Z1177⟩,⟨Z2183,(R Z5682 u109 109),Z2183,Z2183⟩,⟨Z3124,Z6434,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z581 76),Z4452,(R Z7358 u28 28),(R u76 Z581 76)⟩,⟨Z1553,(R Z5375 u90 90),Z1553,Z1553⟩,⟨Z2404,(R Z5817 u109 109),Z2404,Z2404⟩,⟨Z3424,Z6634,Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4706 u127 127),Z7613,(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1759 u102 102),(R (R Z5484 u109 109) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2634,Z6018,Z2634,Z2634⟩,⟨Z3645,Z6793,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,Z6898,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5046 u127 127),Z7809,Z1082⟩,⟨(R u71 Z2007 71),(R (R Z5602 u38 38) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),Z6252,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4330,Z7175,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1245 57),(R Z5302 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2215 43),(R Z5707 u127 127),(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R u126 Z3207 126),Z6478,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z621,(R Z4511 u127 127),(R Z7502 u28 28),Z621⟩,⟨Z1585,(R (R Z5407 u90 90) u127 127),Z1585,Z1585⟩,⟨(R (R Z2478 u16 16) u64 64),Z5841,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3500,Z6674,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z828 1),(R Z4933 u117 117),(R Z7676 u116 116),(R u1 Z828 1)⟩,⟨(R Z1815 u107 107),(R Z5508 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2669,Z6056,Z2669,Z2669⟩,⟨Z3707,(R Z6816 u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R Z6847 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4965 u127 127),(R Z7737 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨Z1835,(R (R (R (R Z5534 u38 38) u93 93) u102 102) u109 109),Z1835,Z1835⟩,⟨Z2743,Z6102,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4119 u127 127),Z6976,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z5218 u117 117),Z7847,Z1119⟩,⟨Z2074,(R Z5634 u117 117),Z2074,Z2074⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6363 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4379 u38 38) u93 93) u102 102),Z7258,(R u65 Z431 65)⟩,⟨Z1373,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1373,Z1373⟩,⟨(R u76 Z2286 76),(R (R (R Z5739 u38 38) u102 102) u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3326,(R Z6544 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z686,Z4567,Z7563,Z686⟩,⟨(R Z1654 u128 128),Z5436,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2560,Z5942,Z2560,Z2560⟩,⟨Z3570,(R Z6729 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,Z6866,(R u65 Z33 65)⟩,⟨(R u20 Z971 20),Z4986,(R Z7756 u28 28),(R u20 Z971 20)⟩,⟨(R Z1865 u116 116),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2848 u56 56),Z6150,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4251 u127 127),(R Z7029 u116 116),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R (R Z5247 u38 38) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,(R (R Z5658 u38 38) u102 102),Z2145,Z2145⟩,⟨(R (R Z3069 u107 107) u127 127),Z6398,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4419 u93 93) u127 127),Z7320,(R u76 Z520 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5358 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R Z5770 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z6586,Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4670 u127 127),(R Z7591 u28 28),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1706,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1706,Z1706⟩,⟨(R Z2607 u116 116),(R Z5992 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3615,Z6758,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z6885,(R u65 Z66 65)⟩,⟨Z1044,Z5019,Z7779,Z1044⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5587 u38 38) u102 102),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),Z6212,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4309 u90 90) u127 127),Z7145,(R u71 Z333 71)⟩,⟨(R Z1206 u56 56),Z5272,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2188,Z5687,Z2188,Z2188⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6444 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4466 u127 127),Z7367,(R u80 (R u76 Z585 76) 80)⟩,⟨Z1558,(R (R Z5381 u90 90) u127 127),Z1558,Z1558⟩,⟨Z2425,(R (R Z5822 u109 109) u127 127),Z2425,Z2425⟩,⟨Z3430,(R Z6645 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z799 80),(R Z4716 u117 117),Z7619,(R u80 Z799 80)⟩,⟨(R Z1763 u102 102),Z5489,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2652,Z6026,Z2652,Z2652⟩,⟨Z3656,Z6797,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z6911,Z141⟩,⟨Z1092,(R Z5193 u90 90),Z7816,Z1092⟩,⟨(R u71 Z2016 71),(R (R (R Z5607 u38 38) u102 102) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6264,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4350,(R Z7186 u116 116),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5309 u117 117) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u43 Z2245 43),(R (R Z5712 u38 38) u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3228,Z6492,Z3228,Z3228⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4524 u38 38) u102 102) u109 109),Z7518,(R Z646 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5417 u90 90) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2485,(R Z5848 u117 117),Z2485,Z2485⟩,⟨Z3509,(R Z6684 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z845 65),(R Z4939 u90 90),(R Z7688 u28 28),(R u65 Z845 65)⟩,⟨Z1819,(R (R Z5513 u93 93) u109 109),Z1819,Z1819⟩,⟨(R u20 Z2676 20),Z6066,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3713,Z6822,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,Z6852,(R u65 Z21 65)⟩,⟨(R u20 Z921 20),(R (R Z4971 u93 93) u109 109),(R Z7741 u28 28),(R u20 Z921 20)⟩,⟨Z1842,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z1842,Z1842⟩,⟨(R u62 Z2777 62),Z6114,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4197 u93 93),(R Z6992 u28 28),(R Z270 u38 38)⟩,⟨Z1125,(R (R Z5227 u93 93) u109 109),Z1125,Z1125⟩,⟨Z2083,(R Z5639 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z6370,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z457,(R (R Z4391 u93 93) u109 109),(R Z7270 u116 116),Z457⟩,⟨Z1381,(R (R (R Z5341 u38 38) u90 90) u102 102),Z1381,Z1381⟩,⟨Z2297,(R (R Z5745 u38 38) u102 102),Z2297,Z2297⟩,⟨Z3333,(R Z6554 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z693 80),(R Z4623 u109 109),Z7572,(R u80 Z693 80)⟩,⟨(R u1 Z1668 1),Z5441,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2570,Z5960,Z2570,Z2570⟩,⟨Z3577,(R Z6738 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z6871,(R u1 Z38 1)⟩,⟨(R u20 Z977 20),Z4996,(R (R Z7761 u28 28) u116 116),(R u20 Z977 20)⟩,⟨(R Z1869 u116 116),(R Z5567 u93 93),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6168,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4263 u90 90),Z7050,(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5256,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,Z5665,Z2159,Z2159⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6410 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4426 u38 38) u102 102),(R Z7333 u28 28),(R Z545 u107 107)⟩,⟨(R Z1469 u30 30),(R (R (R (R Z5365 u38 38) u90 90) u102 102) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2367 62),(R Z5775 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3385,Z6600,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),Z4687,(R (R Z7595 u28 28) u116 116),(R u71 Z748 71)⟩,⟨(R Z1735 u38 38),Z5466,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2612 u116 116),Z6002,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3619,Z6765,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z6890,(R u65 Z70 65)⟩,⟨(R Z1072 u117 117),(R Z5031 u109 109),Z7791,(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),Z5592,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z6224,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4315 u93 93),Z7155,(R u7 Z338 7)⟩,⟨Z1222,(R (R Z5288 u109 109) u117 117),Z1222,Z1222⟩,⟨(R u43 Z2200 43),(R Z5692 u127 127),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u62 Z3191 62),(R Z6454 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z4474,(R Z7393 u116 116),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1566,(R (R Z5395 u90 90) u109 109),Z1566,Z1566⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5827 u109 109) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3446,Z6652,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z4730 u127 127),(R Z7630 u116 116),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u43 Z1779 43),Z5494,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2659,Z6034,Z2659,Z2659⟩,⟨Z3665,Z6806,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3915,Z6923,(R u76 Z178 76)⟩,⟨(R Z1101 u30 30),(R (R (R Z5197 u38 38) u90 90) u102 102),Z7827,(R Z1101 u30 30)⟩,⟨(R u71 Z2022 71),Z5612,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),Z6276,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4355 u117 117),Z7223,(R u1 Z392 1)⟩,⟨Z1341,(R (R (R Z5316 u38 38) u90 90) u102 102),Z1341,Z1341⟩,⟨Z2253,(R (R (R Z5725 u38 38) u102 102) u109 109),Z2253,Z2253⟩,⟨(R Z3232 u64 64),Z6508,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z652,(R (R Z4532 u38 38) u102 102),(R Z7524 u28 28),Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5421 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2495 80),(R Z5856 u127 127),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3522,(R Z6696 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z853 65),(R Z4946 u90 90),Z7701,(R u65 Z853 65)⟩,⟨Z1823,(R (R Z5517 u93 93) u117 117),Z1823,Z1823⟩,⟨(R u20 Z2686 20),Z6076,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3719,Z6832,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R Z6840 u28 28),(R u1 Z6 1)⟩,⟨(R u20 Z875 20),Z4954,(R Z7716 u116 116),(R u20 Z875 20)⟩,⟨Z1828,(R (R Z5524 u93 93) u109 109),Z1828,Z1828⟩,⟨Z2729,Z6086,Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4079 u38 38) u102 102),Z6960,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,(R (R Z5204 u90 90) u117 117),(R Z7835 u116 116),Z1107⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5626 u109 109),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2964 121),Z6292,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4367 u127 127),Z7245,(R u65 Z415 65)⟩,⟨Z1359,(R (R Z5326 u90 90) u127 127),Z1359,Z1359⟩,⟨Z2279,(R (R (R (R Z5731 u38 38) u102 102) u109 109) u127 127),Z2279,Z2279⟩,⟨Z3319,Z6524,Z3319,Z3319⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4545 u38 38) u102 102),(R Z7530 u28 28),(R Z677 u30 30)⟩,⟨(R u80 Z1635 80),(R (R Z5427 u93 93) u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2512 57),Z5878,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R Z6712 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,Z6858,(R u65 Z26 65)⟩,⟨Z958,(R Z4977 u93 93),(R Z7748 u28 28),Z958⟩,⟨Z1849,(R Z5545 u93 93),Z1849,Z1849⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6128,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4212 u38 38) u102 102),Z7003,(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5233 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z5648 u117 117),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 Z3031 57),Z6382,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z473,(R Z4404 u93 93),Z7287,Z473⟩,⟨Z1391,(R (R Z5348 u90 90) u117 117),Z1391,Z1391⟩,⟨Z2313,(R Z5761 u109 109),Z2313,Z2313⟩,⟨Z3352,(R (R Z6564 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4646 u109 109) u127 127),Z7581,(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5449,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z5976,Z2581,Z2581⟩,⟨Z3594,Z6745,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,Z6878,(R u1 Z43 1)⟩,⟨(R u20 Z989 20),(R (R Z5006 u38 38) u102 102),(R Z7767 u28 28),(R u20 Z989 20)⟩,⟨(R Z1893 u38 38),(R (R Z5576 u93 93) u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6188,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4274 u90 90),(R Z7105 u116 116),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5263 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2173,(R Z5671 u127 127),Z2173,Z2173⟩,⟨(R Z3120 u128 128),Z6424,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4440 u109 109),(R Z7354 u28 28),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u126 Z1542 126),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2401,(R Z5784 u117 117),Z2401,Z2401⟩,⟨Z3415,(R Z6622 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z788 80),(R Z4696 u117 117),(R Z7603 u116 116),(R u80 Z788 80)⟩,⟨Z1753,(R Z5481 u109 109),Z1753,Z1753⟩,⟨Z2623,Z6012,Z2623,Z2623⟩,⟨Z3641,Z6775,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,Z6895,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z5041 u127 127),Z7799,Z1077⟩,⟨(R u7 Z1995 7),(R (R Z5598 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2948 57),Z6240,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4325 u38 38) u102 102),Z7167,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,(R Z5297 u127 127),Z1235,Z1235⟩,⟨(R u43 Z2210 43),Z5700,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3204 126),Z6468,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z599,(R Z4498 u117 117),Z7497,Z599⟩,⟨Z1578,(R (R Z5402 u90 90) u127 127),Z1578,Z1578⟩,⟨Z2459,(R (R Z5837 u109 109) u127 127),Z2459,Z2459⟩,⟨Z3456,(R Z6666 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),Z4930,(R Z7649 u28 28),(R u1 Z823 1)⟩,⟨Z1803,(R Z5502 u127 127),Z1803,Z1803⟩,⟨(R Z2664 u116 116),Z6048,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3690,Z6812,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R Z6844 u28 28),(R u1 Z13 1)⟩,⟨Z897,Z4960,(R Z7734 u28 28),Z897⟩,⟨Z1832,(R Z5530 u93 93),Z1832,Z1832⟩,⟨Z2738,(R Z6096 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4108 u117 117),(R Z6972 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R Z5211 u38 38) u102 102),Z7841,Z1114⟩,⟨(R u120 Z2062 120),(R (R Z5631 u109 109) u127 127),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6356,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4375 u93 93),(R Z7253 u28 28),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5332 u90 90) u93 93) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2283 76),(R (R Z5736 u38 38) u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3323,(R Z6536 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R Z4551 u38 38) u102 102) u127 127),(R Z7550 u116 116),(R u80 Z681 80)⟩,⟨(R u80 Z1644 80),(R (R Z5432 u38 38) u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2542 121),Z5910,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z6720,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3792,Z6863,(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z4981,(R (R Z7752 u28 28) u116 116),(R Z967 u84 84)⟩,⟨Z1857,(R (R Z5559 u93 93) u109 109),Z1857,Z1857⟩,⟨Z2839,Z6136,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z305 7),Z4232,Z7024,(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5243 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R (R (R Z5655 u38 38) u102 102) u109 109),Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z6392,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4415 u93 93),Z7291,(R Z491 u90 90)⟩,⟨Z1427,(R Z5353 u90 90),Z1427,Z1427⟩,⟨Z2320,(R (R Z5767 u109 109) u127 127),Z2320,Z2320⟩,⟨Z3373,Z6576,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4659 u117 117),(R Z7588 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1701 65),(R (R Z5457 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2586,Z5984,Z2586,Z2586⟩,⟨Z3611,Z6753,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,Z6882,(R u65 Z63 65)⟩,⟨Z1032,(R (R (R Z5011 u38 38) u102 102) u127 127),(R Z7774 u116 116),Z1032⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5582 u93 93) u117 117),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6200,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4306 u90 90),(R Z7132 u28 28),(R u71 Z330 71)⟩,⟨Z1182,(R Z5269 u109 109),Z1182,Z1182⟩,⟨Z2185,(R (R Z5683 u109 109) u117 117),Z2185,Z2185⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6436,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4455 u117 117),(R Z7359 u28 28),(R u76 Z582 76)⟩,⟨Z1554,(R Z5376 u90 90),Z1554,Z1554⟩,⟨Z2405,(R Z5818 u109 109),Z2405,Z2405⟩,⟨Z3425,Z6636,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4707 u127 127),Z7614,(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1760 u102 102),(R Z5486 u109 109),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2635,Z6020,Z2635,Z2635⟩,⟨Z3647,Z6794,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R Z6899 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1086,(R Z5050 u127 127),(R Z7810 u116 116),Z1086⟩,⟨(R u71 Z2010 71),(R (R Z5603 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2952 121),(R Z6254 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4340 u109 109),(R Z7178 u28 28),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z5305,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R (R (R Z5709 u38 38) u102 102) u109 109),Z2242,Z2242⟩,⟨(R u126 Z3208 126),Z6480,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z623,(R Z4512 u127 127),Z7508,Z623⟩,⟨(R Z1600 u93 93),(R (R Z5411 u90 90) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5842 u127 127),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3501,Z6678,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z830 1),Z4935,(R Z7683 u116 116),(R u1 Z830 1)⟩,⟨(R Z1816 u107 107),(R Z5509 u93 93),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u20 Z2670 20),Z6060,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3708,Z6817,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z6849,(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4966 u93 93),(R Z7738 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨Z1836,(R (R (R Z5535 u38 38) u93 93) u102 102),Z1836,Z1836⟩,⟨Z2744,Z6104,Z2744,Z2744⟩⟩,⟨⟨Z261,(R Z4120 u127 127),Z6978,Z261⟩,⟨Z1121,(R Z5221 u127 127),(R Z7849 u116 116),Z1121⟩,⟨(R u120 Z2075 120),Z5636,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,(R (R (R Z4380 u38 38) u93 93) u102 102),Z7261,Z436⟩,⟨Z1375,(R (R Z5338 u90 90) u93 93),Z1375,Z1375⟩,⟨(R u76 Z2287 76),(R (R Z5741 u38 38) u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3327,(R Z6548 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z687,Z4582,(R Z7564 u116 116),Z687⟩,⟨Z1659,Z5437,Z1659,Z1659⟩,⟨Z2561,Z5950,Z2561,Z2561⟩,⟨Z3572,Z6731,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R Z6867 u116 116),(R u65 Z34 65)⟩,⟨(R u20 Z973 20),Z4989,(R (R Z7757 u28 28) u116 116),(R u20 Z973 20)⟩,⟨Z1866,(R (R Z5564 u93 93) u109 109),Z1866,Z1866⟩,⟨(R Z2850 u56 56),Z6154,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4252 u127 127),Z7031,(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),Z5248,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2151,Z2151⟩,⟨Z3071,Z6400,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4420 u93 93) u127 127),(R Z7322 u28 28),(R u76 Z522 76)⟩,⟨Z1459,(R Z5361 u90 90),Z1459,Z1459⟩,⟨(R u62 Z2358 62),Z5772,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3380,Z6588,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),(R Z4671 u127 127),(R Z7592 u28 28),(R u71 Z742 71)⟩,⟨Z1712,(R (R Z5462 u38 38) u102 102),Z1712,Z1712⟩,⟨(R Z2608 u116 116),Z5996,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3616,Z6760,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,Z6887,(R u65 Z67 65)⟩,⟨Z1046,(R Z5020 u127 127),(R Z7780 u116 116),Z1046⟩,⟨Z1977,Z5588,Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6214,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,(R (R Z4310 u90 90) u127 127),(R Z7150 u116 116),Z334⟩,⟨Z1210,Z5275,Z1210,Z1210⟩,⟨(R u43 Z2194 43),Z5688,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u62 Z3181 62),Z6446,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4467 u127 127),Z7385,(R u76 Z586 76)⟩,⟨Z1560,(R (R Z5391 u90 90) u109 109),Z1560,Z1560⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z5823 u109 109),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3441,(R Z6646 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4718 u117 117) u127 127),Z7622,(R u80 Z800 80)⟩,⟨(R Z1764 u102 102),(R Z5490 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2655,Z6028,Z2655,Z2655⟩,⟨Z3658,Z6799,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3884,(R Z6915 u116 116),(R u20 Z157 20)⟩,⟨Z1095,(R (R Z5194 u90 90) u93 93),Z7822,Z1095⟩,⟨(R u71 Z2018 71),(R Z5609 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6268,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4352,(R Z7217 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5312 u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u43 Z2247 43),(R (R (R Z5713 u38 38) u102 102) u117 117),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3229,(R Z6494 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4526 u38 38) u102 102),(R Z7520 u116 116),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1604 u127 127),(R Z5418 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2487 80),(R (R Z5849 u117 117) u127 127),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3515,Z6688,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4941 u38 38) u90 90) u102 102),(R Z7692 u28 28),(R u65 Z847 65)⟩,⟨Z1820,(R Z5514 u93 93),Z1820,Z1820⟩,⟨Z2680,Z6068,Z2680,Z2680⟩,⟨Z3715,Z6826,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z6853,(R u65 Z22 65)⟩,⟨(R u20 Z926 20),(R Z4972 u93 93),(R Z7742 u28 28),(R u20 Z926 20)⟩,⟨Z1843,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1843,Z1843⟩,⟨(R u62 Z2781 62),Z6118,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4199 u93 93),(R Z6995 u28 28),(R Z271 u38 38)⟩,⟨Z1126,(R Z5228 u93 93),Z1126,Z1126⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5642 u127 127),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6374,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z459,(R (R Z4392 u93 93) u109 109),(R Z7276 u116 116),Z459⟩,⟨Z1384,(R Z5342 u90 90),Z1384,Z1384⟩,⟨Z2299,(R (R (R Z5746 u38 38) u102 102) u127 127),Z2299,Z2299⟩,⟨Z3337,(R Z6558 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z703,(R Z4624 u109 109),Z7575,Z703⟩,⟨(R u1 Z1672 1),(R Z5442 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2572,Z5962,Z2572,Z2572⟩,⟨Z3579,Z6740,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R Z6872 u116 116),(R u1 Z39 1)⟩,⟨(R u20 Z980 20),Z5000,(R Z7762 u28 28),(R u20 Z980 20)⟩,⟨(R Z1870 u116 116),(R (R Z5568 u93 93) u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2907 120),Z6172,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4266 u90 90),(R Z7051 u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z5258 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2161,Z5666,Z2161,Z2161⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6412 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4427 u38 38) u102 102),Z7334,(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1470 u30 30),(R (R (R Z5366 u38 38) u90 90) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2386 126),Z5777,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,Z6602,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),Z4688,(R Z7596 u28 28),(R u71 Z749 71)⟩,⟨Z1740,Z5467,Z1740,Z1740⟩,⟨Z2613,Z6004,Z2613,Z2613⟩,⟨Z3620,Z6766,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R Z6891 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5034 u109 109),(R Z7792 u116 116),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),Z5593,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),(R Z6226 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4316 u93 93),(R Z7156 u116 116),(R u7 Z340 7)⟩,⟨(R u120 Z1223 120),(R Z5290 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2202 43),Z5693,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6456 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4482 u109 109),Z7396,(R u80 (R u76 Z590 76) 80)⟩,⟨Z1568,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1568,Z1568⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5828 u109 109) u117 117),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3447,Z6656,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z808 80),(R Z4732 u127 127),Z7631,(R u80 Z808 80)⟩,⟨(R u43 Z1782 43),(R Z5495 u117 117),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R Z2660 u116 116),Z6036,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3666,Z6807,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3967,Z6926,(R u76 Z182 76)⟩,⟨Z1103,(R (R Z5200 u90 90) u109 109),(R Z7828 u116 116),Z1103⟩,⟨(R u71 Z2023 71),(R Z5613 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2960 121),Z6278,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4356 u117 117),Z7224,(R u1 Z396 1)⟩,⟨Z1352,(R Z5317 u90 90),Z1352,Z1352⟩,⟨Z2254,(R (R (R Z5726 u38 38) u102 102) u109 109),Z2254,Z2254⟩,⟨(R Z3233 u64 64),Z6512,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z657,(R (R Z4535 u38 38) u102 102),(R Z7526 u28 28),Z657⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5423 u93 93) u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2498 80),(R Z5858 u117 117),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3524,Z6700,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z854 65),(R Z4947 u90 90),(R Z7703 u116 116),(R u65 Z854 65)⟩,⟨Z1824,(R Z5519 u93 93),Z1824,Z1824⟩,⟨Z2720,Z6078,Z2720,Z2720⟩,⟨Z3722,Z6835,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R Z6841 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z877 20),(R (R Z4955 u38 38) u102 102),Z7719,(R u20 Z877 20)⟩,⟨Z1829,(R Z5525 u93 93),Z1829,Z1829⟩,⟨Z2731,Z6090,Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4080 u38 38) u102 102),(R Z6961 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5206 u90 90),Z7837,Z1108⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5627 u109 109),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2965,Z6350,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u93 93),(R Z7246 u116 116),(R u65 Z418 65)⟩,⟨Z1360,(R (R Z5327 u90 90) u93 93),Z1360,Z1360⟩,⟨Z2280,(R (R Z5732 u38 38) u102 102),Z2280,Z2280⟩,⟨Z3320,(R Z6528 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4546 u38 38) u102 102),Z7535,(R (R Z678 u16 16) u30 30)⟩,⟨Z1637,(R Z5429 u93 93),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z5890,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z6713,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,Z6859,(R u65 Z27 65)⟩,⟨Z961,(R (R Z4978 u93 93) u127 127),(R Z7749 u28 28),Z961⟩,⟨Z1851,(R (R Z5547 u93 93) u117 117),Z1851,Z1851⟩,⟨(R u126 Z2816 126),(R Z6130 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4215,Z7016,(R Z296 u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5236 u38 38) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R (R Z5649 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6384,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4406 u93 93) u117 117),(R Z7288 u116 116),(R u76 Z479 76)⟩,⟨Z1392,(R Z5350 u90 90),Z1392,Z1392⟩,⟨Z2316,(R Z5762 u109 109),Z2316,Z2316⟩,⟨Z3353,(R Z6566 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4647 u109 109) u127 127),Z7584,(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5453 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2582,Z5978,Z2582,Z2582⟩,⟨Z3595,(R Z6746 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R Z6879 u116 116),(R u1 Z44 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z5007 u38 38) u102 102),(R (R Z7768 u28 28) u116 116),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1894 u38 38),(R (R Z5577 u93 93) u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6192,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4275 u90 90),Z7115,(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5264 u38 38) u102 102) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R Z5680 u109 109),Z2177,Z2177⟩,⟨(R Z3121 u116 116),Z6428,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4443,(R Z7355 u28 28),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5372 u38 38) u90 90) u102 102) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u43 Z2402 43),(R (R Z5785 u117 117) u127 127),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3417,Z6628,Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4702,Z7605,(R u80 (R u76 Z790 76) 80)⟩,⟨Z1754,(R Z5482 u109 109),Z1754,Z1754⟩,⟨Z2629,Z6014,Z2629,Z2629⟩,⟨Z3642,Z6776,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,Z6896,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5042,(R Z7801 u116 116),Z1079⟩,⟨(R u7 Z1996 7),(R (R (R Z5600 u38 38) u102 102) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),Z6244,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4327 u38 38) u102 102),(R Z7168 u116 116),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5298,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2212 43),(R Z5701 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3205 126),Z6472,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z609,Z4506,(R Z7499 u116 116),Z609⟩,⟨Z1579,(R Z5403 u90 90),Z1579,Z1579⟩,⟨(R Z2475 u64 64),Z5838,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3458,(R Z6668 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z825 1),Z4931,(R (R Z7650 u28 28) u116 116),(R u1 Z825 1)⟩,⟨(R Z1813 u107 107),(R Z5504 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2665,Z6052,Z2665,Z2665⟩,⟨Z3691,Z6814,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R Z6845 u28 28),(R u1 Z15 1)⟩,⟨Z909,Z4961,(R Z7735 u28 28),Z909⟩,⟨Z1833,(R (R Z5531 u93 93) u127 127),Z1833,Z1833⟩,⟨Z2740,Z6098,Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4114,Z6973,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,Z5216,(R Z7844 u116 116),Z1116⟩,⟨(R u120 Z2064 120),Z5632,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6360,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4376 u93 93),(R Z7254 u28 28),(R u65 Z428 65)⟩,⟨Z1369,(R (R Z5334 u90 90) u93 93),Z1369,Z1369⟩,⟨(R u76 Z2284 76),(R (R (R Z5737 u38 38) u102 102) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3324,(R Z6538 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4552 u38 38) u102 102) u127 127),Z7561,(R u80 Z682 80)⟩,⟨(R u80 Z1646 80),Z5433,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2547 121),Z5918,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z6722,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,Z6864,(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z4984,(R Z7753 u28 28),(R Z968 u84 84)⟩,⟨Z1859,(R (R Z5560 u93 93) u109 109),Z1859,Z1859⟩,⟨Z2840,Z6144,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z306 7),Z4236,(R Z7025 u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5245,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2140,(R (R Z5656 u38 38) u102 102),Z2140,Z2140⟩,⟨(R u121 Z3048 121),(R Z6394 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R Z4416 u93 93),Z7314,Z493⟩,⟨(R u76 Z1430 76),(R Z5356 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2348,Z5768,Z2348,Z2348⟩,⟨Z3375,Z6580,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4666,(R Z7589 u28 28),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5458 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z5988,Z2596,Z2596⟩,⟨Z3613,Z6755,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R Z6883 u116 116),(R u65 Z64 65)⟩,⟨Z1038,Z5014,Z7777,Z1038⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2933 57),Z6204,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4307 u90 90),(R Z7133 u28 28),(R u71 Z331 71)⟩,⟨(R u20 Z1193 20),Z5270,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2186,(R Z5685 u109 109),Z2186,Z2186⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6440,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4462,(R (R Z7360 u28 28) u116 116),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1555,(R Z5377 u90 90),Z1555,Z1555⟩,⟨(R u43 Z2407 43),(R (R Z5819 u109 109) u117 117),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3427,Z6638,Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4708 u127 127),Z7615,(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1761 u102 102),(R (R Z5487 u109 109) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2637,(R Z6022 u116 116),Z2637,Z2637⟩,⟨Z3649,Z6795,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,Z6900,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R (R Z5053 u117 117) u127 127),(R Z7813 u116 116),Z1088⟩,⟨(R u71 Z2012 71),(R (R (R Z5604 u38 38) u102 102) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),(R Z6256 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4342,Z7179,(R u71 Z367 71)⟩,⟨(R u121 Z1276 121),(R Z5306 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2243 43),(R (R Z5710 u38 38) u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3209 126),Z6484,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z625,(R (R Z4516 u38 38) u102 102),(R Z7510 u116 116),Z625⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5413 u90 90) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2480 u16 16) u64 64),Z5845,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3503,Z6680,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R Z4936 u127 127),(R Z7685 u116 116),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R (R (R Z5510 u38 38) u93 93) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2674,(R Z6062 u28 28),Z2674,Z2674⟩,⟨Z3710,Z6818,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z6850,(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4968 u38 38) u93 93) u102 102),(R (R Z7739 u28 28) u116 116),(R (R Z916 u84 84) u90 90)⟩,⟨Z1837,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1837,Z1837⟩,⟨Z2745,Z6106,Z2745,Z2745⟩⟩,⟨⟨Z268,(R Z4191 u90 90),Z6979,Z268⟩,⟨Z1123,(R Z5222 u93 93),(R Z7851 u116 116),Z1123⟩,⟨(R u120 Z2076 120),(R Z5637 u127 127),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3018,Z6366,Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4383 u93 93),Z7262,Z440⟩,⟨Z1376,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1376,Z1376⟩,⟨(R u76 Z2288 76),(R (R (R Z5742 u38 38) u102 102) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3328,(R Z6550 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z689 80),(R Z4586 u127 127),(R Z7568 u28 28),(R u80 Z689 80)⟩,⟨(R u1 Z1663 1),Z5438,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2563,Z5954,Z2563,Z2563⟩,⟨Z3574,Z6735,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,Z6868,(R u1 Z36 1)⟩,⟨(R u20 Z974 20),(R Z4990 u127 127),(R Z7759 u28 28),(R u20 Z974 20)⟩,⟨(R Z1867 u116 116),(R (R (R Z5565 u93 93) u109 109) u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2857 120),Z6160,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4255 u90 90),(R Z7032 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z5251,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2154,(R (R Z5661 u38 38) u102 102),Z2154,Z2154⟩,⟨Z3079,Z6404,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z525 76),Z4422,Z7325,(R u76 Z525 76)⟩,⟨Z1461,(R (R Z5362 u90 90) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2360 62),(R Z5773 u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3382,Z6592,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R Z4672 u127 127),(R Z7593 u28 28),(R u71 Z745 71)⟩,⟨Z1726,(R (R (R Z5463 u38 38) u102 102) u127 127),Z1726,Z1726⟩,⟨(R Z2610 u116 116),Z5998,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3617,Z6761,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,Z6888,(R u65 Z68 65)⟩,⟨Z1047,(R Z5029 u109 109),Z7781,Z1047⟩,⟨(R u7 Z1981 7),(R Z5590 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6216,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4311 u90 90) u127 127),Z7153,(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),(R Z5276 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2196 43),(R Z5689 u117 117),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u62 Z3182 62),Z6448,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4470 u38 38) u102 102),(R Z7390 u116 116),(R u76 Z587 76)⟩,⟨Z1563,(R (R Z5392 u90 90) u109 109),Z1563,Z1563⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z5824 u109 109) u117 117),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3443,(R Z6648 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z4719 u117 117) u127 127),Z7627,(R u80 (R u76 Z801 76) 80)⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨Z2657,Z6030,Z2657,Z2657⟩,⟨Z3661,Z6802,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3885,Z6920,(R u20 Z160 20)⟩,⟨(R Z1098 u30 30),(R Z5195 u90 90),Z7823,(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),Z5610,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6272,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4353 u117 117),Z7218,Z387⟩,⟨(R Z1312 u28 28),(R Z5314 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2248 43),(R (R Z5715 u38 38) u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3230,(R Z6496 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4528 u38 38) u102 102),(R Z7522 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5419 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u80 Z2489 80),(R Z5852 u127 127),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3519,Z6692,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),(R Z4942 u90 90),(R (R Z7695 u28 28) u116 116),(R u65 Z849 65)⟩,⟨Z1821,(R Z5515 u93 93),Z1821,Z1821⟩,⟨(R u20 Z2681 20),Z6070,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3716,(R Z6829 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R Z6854 u116 116),(R u65 Z23 65)⟩,⟨Z935,(R Z4973 u93 93),(R Z7743 u28 28),Z935⟩,⟨Z1845,(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),Z1845,Z1845⟩,⟨(R u62 Z2790 62),Z6120,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z287,Z4203,(R Z6996 u28 28),Z287⟩,⟨Z1127,(R Z5229 u93 93),Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R Z5643 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z6376,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4399 u93 93),Z7277,(R Z462 u12 12)⟩,⟨Z1388,(R (R Z5344 u90 90) u109 109),Z1388,Z1388⟩,⟨Z2304,(R (R (R Z5748 u38 38) u102 102) u117 117),Z2304,Z2304⟩,⟨Z3339,(R Z6559 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z705,(R Z4630 u109 109),(R Z7576 u116 116),Z705⟩,⟨(R u1 Z1678 1),(R (R Z5443 u38 38) u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2573,Z5964,Z2573,Z2573⟩,⟨Z3589,Z6741,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,Z6874,(R u1 Z40 1)⟩,⟨(R u20 Z982 20),(R (R Z5002 u38 38) u102 102),(R Z7763 u28 28),(R u20 Z982 20)⟩,⟨Z1871,(R Z5570 u93 93),Z1871,Z1871⟩,⟨(R u120 Z2908 120),Z6178,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4267 u90 90),Z7091,(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5260 u38 38) u102 102) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2162,Z5667,Z2162,Z2162⟩,⟨(R (R Z3097 u28 28) u64 64),Z6416,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4428 u38 38) u102 102),Z7337,(R u76 Z575 76)⟩,⟨(R Z1471 u30 30),(R (R (R Z5367 u38 38) u90 90) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u126 Z2390 126),(R Z5778 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z6610,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),(R Z4691 u127 127),Z7598,(R u71 Z751 71)⟩,⟨Z1741,Z5468,Z1741,Z1741⟩,⟨Z2614,Z6006,Z2614,Z2614⟩,⟨Z3633,(R Z6769 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z3873,Z6892,Z87⟩,⟨(R (R Z1074 u93 93) u117 117),Z5036,(R Z7794 u116 116),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5594 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2945 57),(R Z6228 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4318,Z7160,(R u7 Z341 7)⟩,⟨(R u120 Z1224 120),Z5292,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 Z2204 43),Z5696,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u126 Z3197 126),Z6460,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z4486,Z7489,(R u80 (R u76 Z591 76) 80)⟩,⟨Z1569,(R Z5397 u90 90),Z1569,Z1569⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R Z5831 u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3451,Z6658,Z3451,Z3451⟩⟩,⟨⟨Z811,(R Z4921 u90 90),(R Z7632 u116 116),Z811⟩,⟨Z1788,(R Z5498 u127 127),Z1788,Z1788⟩,⟨(R Z2661 u116 116),Z6038,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3668,(R Z6808 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4059 u90 90),Z6929,(R u76 Z185 76)⟩,⟨Z1104,(R Z5201 u90 90),Z7829,Z1104⟩,⟨Z2024,Z5615,Z2024,Z2024⟩,⟨(R u121 Z2961 121),Z6280,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4362,(R Z7236 u116 116),(R u1 Z398 1)⟩,⟨Z1353,(R (R Z5319 u90 90) u109 109),Z1353,Z1353⟩,⟨Z2256,(R (R (R Z5727 u38 38) u102 102) u109 109),Z2256,Z2256⟩,⟨(R Z3234 u64 64),Z6516,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z661,(R (R Z4536 u38 38) u102 102),(R Z7527 u28 28),Z661⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5424 u93 93),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2501 u128 128),(R (R Z5859 u117 117) u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3525,(R Z6704 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z856 65),(R Z4950 u90 90),Z7705,(R u65 Z856 65)⟩,⟨Z1825,(R (R Z5520 u93 93) u127 127),Z1825,Z1825⟩,⟨Z2722,Z6080,Z2722,Z2722⟩,⟨Z3729,Z6836,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R Z6842 u28 28),(R u1 Z11 1)⟩,⟨(R u20 Z879 20),Z4956,(R Z7728 u116 116),(R u20 Z879 20)⟩,⟨Z1830,(R Z5527 u93 93),Z1830,Z1830⟩,⟨Z2732,Z6092,Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4099,Z6965,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R (R Z5207 u90 90) u127 127),(R Z7838 u116 116),Z1112⟩,⟨(R Z2055 u56 56),(R (R Z5628 u109 109) u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6352,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4372 u93 93),(R Z7248 u28 28),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R (R Z5328 u90 90) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2281 76),(R (R Z5733 u38 38) u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3321,Z6532,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4547 u38 38) u102 102),(R Z7537 u116 116),(R u80 Z679 80)⟩,⟨(R u80 Z1638 80),(R (R Z5430 u93 93) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2535 121),Z5902,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z6714,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z6860,(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z4979,(R Z7750 u28 28),(R Z964 u84 84)⟩,⟨Z1853,(R Z5549 u93 93),Z1853,Z1853⟩,⟨Z2825,(R Z6132 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R Z297 u102 102),Z4227,(R Z7020 u116 116),(R Z297 u102 102)⟩,⟨(R u7 Z1139 7),Z5241,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z5652 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6386,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4407 u93 93) u117 117),Z7289,(R u76 Z481 76)⟩,⟨Z1393,(R (R Z5351 u90 90) u127 127),Z1393,Z1393⟩,⟨Z2318,(R Z5763 u109 109),Z2318,Z2318⟩,⟨Z3359,(R Z6568 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4648 u109 109) u127 127),Z7585,(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R (R Z5454 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2584,Z5980,Z2584,Z2584⟩,⟨Z3596,Z6748,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,Z6880,(R u1 Z45 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z5008 u38 38) u102 102) u117 117),Z7769,(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1895 u38 38),(R Z5579 u93 93),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6194 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4291 u90 90),(R Z7126 u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z5266 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,(R Z5681 u109 109),Z2180,Z2180⟩,⟨(R (R Z3123 u116 116) u128 128),Z6432,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),Z4448,(R Z7356 u28 28),(R u76 Z580 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5374 u90 90) u109 109),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2403,(R Z5788 u127 127),Z2403,Z2403⟩,⟨Z3422,Z6632,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4704,Z7612,(R u80 (R u76 Z791 76) 80)⟩,⟨Z1758,(R Z5483 u109 109),Z1758,Z1758⟩,⟨Z2632,Z6016,Z2632,Z2632⟩,⟨Z3644,(R Z6777 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,Z6897,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,Z5045,Z7808,Z1080⟩,⟨(R u7 Z1997 7),(R (R Z5601 u38 38) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),Z6248,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4328 u38 38) u102 102),(R Z7170 u116 116),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),Z5301,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2213 43),(R Z5703 u117 117),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3206 126),Z6476,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z620,(R Z4510 u127 127),Z7501,Z620⟩,⟨Z1584,(R Z5406 u90 90),Z1584,Z1584⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5839 u117 117),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3498,Z6672,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z827 1),Z4932,Z7657,(R u1 Z827 1)⟩,⟨Z1814,(R (R Z5505 u117 117) u127 127),Z1814,Z1814⟩,⟨Z2668,Z6054,Z2668,Z2668⟩,⟨Z3696,Z6815,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R (R Z6846 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4962 u117 117),(R Z7736 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨Z1834,(R (R (R Z5532 u38 38) u93 93) u102 102),Z1834,Z1834⟩,⟨Z2741,Z6100,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4118 u127 127),Z6975,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z5217,(R Z7846 u116 116),Z1118⟩,⟨(R u120 Z2073 120),Z5633,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6362 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4378 u38 38) u93 93) u102 102),(R (R Z7255 u28 28) u116 116),(R u65 Z430 65)⟩,⟨Z1372,(R (R Z5335 u90 90) u93 93),Z1372,Z1372⟩,⟨Z2285,(R (R Z5738 u38 38) u102 102),Z2285,Z2285⟩,⟨Z3325,(R Z6542 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z683,Z4562,(R Z7562 u116 116),Z683⟩,⟨(R u80 Z1649 80),(R Z5435 u109 109),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2548 121),Z5930,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z6728,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,Z6865,(R u65 Z32 65)⟩,⟨Z969,Z4985,(R Z7754 u28 28),Z969⟩,⟨Z1862,(R (R Z5561 u93 93) u109 109),Z1862,Z1862⟩,⟨Z2842,Z6148,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z308 7),(R Z4240 u117 117),Z7026,(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5246 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2141,(R (R Z5657 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u121 Z3059 121),(R Z6396 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4418 u93 93) u127 127),Z7316,(R Z514 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5357 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2351 62),Z5769,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,Z6584,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4667,(R Z7590 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5459 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R Z5990 u28 28),Z2605,Z2605⟩,⟨Z3614,Z6757,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,Z6884,(R u65 Z65 65)⟩,⟨Z1041,Z5015,Z7778,Z1041⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5586 u93 93) u127 127),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2938 57),Z6208,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4308 u90 90),(R (R Z7135 u28 28) u116 116),(R u71 Z332 71)⟩,⟨(R u20 Z1199 20),Z5271,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2187,(R (R Z5686 u109 109) u127 127),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6442 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4464,Z7364,(R u80 (R u76 Z584 76) 80)⟩,⟨Z1557,(R Z5380 u90 90),Z1557,Z1557⟩,⟨(R u43 Z2413 43),(R Z5821 u109 109),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3428,Z6644,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z798 80),(R Z4715 u117 117),(R Z7616 u116 116),(R u80 Z798 80)⟩,⟨Z1762,Z5488,Z1762,Z1762⟩,⟨Z2638,(R Z6024 u116 116),Z2638,Z2638⟩,⟨Z3651,(R Z6796 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,Z6905,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1089,(R Z5056 u127 127),(R Z7815 u116 116),Z1089⟩,⟨(R u71 Z2013 71),(R (R Z5606 u38 38) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2954 121),Z6260,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4347,Z7185,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1277 121),(R Z5308 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2244 43),(R (R Z5711 u38 38) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6488 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z626,(R (R (R Z4523 u38 38) u102 102) u109 109),(R Z7512 u28 28),Z626⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u80 Z2484 80),(R Z5846 u127 127),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3505,(R Z6682 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4938 u90 90) u93 93),Z7686,(R u65 Z843 65)⟩,⟨Z1818,(R Z5511 u93 93),Z1818,Z1818⟩,⟨(R u20 Z2675 20),(R Z6064 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3712,Z6820,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,Z6851,(R u65 Z20 65)⟩,⟨Z917,(R Z4969 u93 93),(R Z7740 u28 28),Z917⟩,⟨Z1838,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1838,Z1838⟩,⟨Z2772,Z6108,Z2772,Z2772⟩⟩,⟨⟨(R Z269 u38 38),Z4195,(R Z6990 u116 116),(R Z269 u38 38)⟩,⟨Z1124,(R (R (R Z5224 u38 38) u93 93) u102 102),(R Z7852 u116 116),Z1124⟩,⟨(R Z2078 u102 102),Z5638,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3019 57),Z6368,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z446,(R (R Z4390 u93 93) u109 109),(R Z7263 u116 116),Z446⟩,⟨Z1378,(R Z5340 u90 90),Z1378,Z1378⟩,⟨(R Z2289 u107 107),(R (R (R Z5743 u38 38) u102 102) u117 117),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3331,(R Z6552 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z692 80),(R Z4587 u127 127),Z7569,(R u80 Z692 80)⟩,⟨(R u1 Z1666 1),(R Z5439 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2566,Z5956,Z2566,Z2566⟩,⟨Z3575,Z6737,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,Z6870,(R u1 Z37 1)⟩,⟨(R u20 Z976 20),(R (R Z4991 u38 38) u102 102),(R Z7760 u28 28),(R u20 Z976 20)⟩,⟨(R Z1868 u116 116),(R Z5566 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2858 120),(R Z6162 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4259 u90 90) u93 93),(R Z7036 u116 116),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z5253,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,(R (R (R Z5662 u38 38) u102 102) u127 127),Z2157,Z2157⟩,⟨(R Z3092 u64 64),Z6408,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z531,Z4424,Z7329,Z531⟩,⟨Z1464,(R (R (R Z5363 u38 38) u90 90) u102 102),Z1464,Z1464⟩,⟨(R u62 Z2364 62),Z5774,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3384,(R Z6596 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),(R Z4679 u117 117),(R Z7594 u28 28),(R u71 Z746 71)⟩,⟨(R Z1734 u38 38),(R Z5465 u109 109),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2611,Z6000,Z2611,Z2611⟩,⟨Z3618,(R Z6762 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,Z6889,(R u65 Z69 65)⟩,⟨Z1049,(R Z5030 u109 109),(R Z7789 u116 116),Z1049⟩,⟨(R u7 Z1984 7),Z5591,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),Z6218,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4314 u93 93),Z7154,(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),(R Z5287 u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2198 43),Z5691,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u62 Z3188 62),Z6452,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4472 u38 38) u102 102),Z7392,(R u76 Z588 76)⟩,⟨Z1564,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1564,Z1564⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z5826 u109 109),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3445,Z6650,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z4720 u117 117) u127 127),(R Z7628 u116 116),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u43 Z1773 43),(R Z5493 u127 127),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2658,Z6032,Z2658,Z2658⟩,⟨Z3663,(R Z6804 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3886,(R Z6922 u28 28),(R Z163 u12 12)⟩,⟨(R Z1100 u30 30),(R Z5196 u90 90),(R Z7825 u116 116),(R Z1100 u30 30)⟩,⟨(R u71 Z2021 71),Z5611,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2958 121),Z6274,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4354 u117 117),Z7220,(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5315 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u43 Z2250 43),(R (R (R Z5716 u38 38) u102 102) u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3231,Z6500,Z3231,Z3231⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4531 u38 38) u102 102),(R Z7523 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨Z1606,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1606,Z1606⟩,⟨(R u80 Z2493 80),Z5855,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3521,(R Z6694 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),(R Z4945 u90 90),Z7698,(R u65 Z851 65)⟩,⟨Z1822,(R Z5516 u93 93),Z1822,Z1822⟩,⟨(R u20 Z2682 20),Z6074,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3718,Z6830,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,Z6855,(R u65 Z24 65)⟩,⟨Z943,(R Z4974 u93 93),(R Z7745 u28 28),Z943⟩,⟨Z1846,(R (R Z5543 u93 93) u109 109),Z1846,Z1846⟩,⟨(R (R Z2795 u38 38) u56 56),Z6122,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨Z290,Z4206,(R Z6997 u28 28),Z290⟩,⟨Z1128,(R Z5230 u93 93),Z1128,Z1128⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5645,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z3029 57),Z6378,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4400 u93 93),(R Z7281 u116 116),(R u76 Z467 76)⟩,⟨Z1389,(R Z5346 u90 90),Z1389,Z1389⟩,⟨Z2308,(R (R (R (R Z5749 u38 38) u102 102) u117 117) u127 127),Z2308,Z2308⟩,⟨Z3341,(R Z6560 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),(R Z4632 u109 109),(R Z7578 u28 28),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5444,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z5968,Z2576,Z2576⟩,⟨Z3591,Z6743,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z6875,(R u1 Z41 1)⟩,⟨(R u20 Z983 20),(R (R (R Z5004 u38 38) u102 102) u109 109),(R (R Z7764 u28 28) u116 116),(R u20 Z983 20)⟩,⟨Z1885,(R (R Z5571 u93 93) u127 127),Z1885,Z1885⟩,⟨(R u120 Z2914 120),Z6180,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4271 u38 38) u90 90) u102 102),Z7096,(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R Z5261 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,(R Z5668 u117 117),Z2164,Z2164⟩,⟨(R (R Z3118 u116 116) u128 128),Z6418,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4430,Z7340,(R u76 Z576 76)⟩,⟨(R Z1472 u30 30),(R (R (R Z5368 u38 38) u90 90) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2393 126),Z5781,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,Z6614,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4692 u127 127),Z7601,(R u80 (R u76 Z785 76) 80)⟩,⟨Z1746,(R Z5469 u117 117),Z1746,Z1746⟩,⟨Z2619,Z6008,Z2619,Z2619⟩,⟨Z3635,Z6770,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z6893,Z88⟩,⟨(R (R Z1075 u93 93) u117 117),Z5037,(R Z7796 u116 116),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z5596,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6232,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4319,(R Z7161 u116 116),(R u7 Z344 7)⟩,⟨(R u120 Z1228 120),Z5293,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u43 Z2207 43),(R Z5697 u127 127),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3198 126),Z6462,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4490,Z7490,(R u76 Z592 76)⟩,⟨Z1574,(R Z5398 u90 90),Z1574,Z1574⟩,⟨Z2454,(R (R Z5833 u109 109) u117 117),Z2454,Z2454⟩,⟨Z3452,Z6660,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z814 1),(R Z4923 u93 93),(R Z7643 u28 28),(R u1 Z814 1)⟩,⟨Z1794,(R Z5499 u117 117),Z1794,Z1794⟩,⟨(R Z2662 u116 116),Z6040,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3670,Z6809,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4067 u93 93),Z6931,(R Z190 u84 84)⟩,⟨Z1105,(R Z5202 u90 90),(R Z7830 u116 116),Z1105⟩,⟨Z2030,(R Z5616 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6284,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4364,Z7239,(R u1 Z404 1)⟩,⟨Z1355,(R Z5321 u90 90),Z1355,Z1355⟩,⟨Z2259,(R (R (R (R Z5728 u38 38) u102 102) u109 109) u117 117),Z2259,Z2259⟩,⟨(R Z3235 u64 64),Z6518,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4539 u38 38) u102 102) u117 117),(R Z7528 u28 28),(R (R Z675 u16 16) u30 30)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5425 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z5868 u127 127),Z2507,Z2507⟩,⟨Z3527,Z6708,Z3527,Z3527⟩⟩,⟨⟨Z864,(R (R Z4951 u90 90) u127 127),Z7714,Z864⟩,⟨Z1826,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1826,Z1826⟩,⟨Z2723,Z6082,Z2723,Z2723⟩,⟨Z3733,(R Z6837 u116 116),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39232 ok39232)
