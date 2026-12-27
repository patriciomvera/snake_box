import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12482723847) (lf 57349) (lf 57349)) (node (lf 1026915284114751620) (lf 1035937872303685684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263389532354) (lf 1103463281693196296) (lf 113263389532354) (lf 113263389532354)) (node (lf 1007699) (lf 630578720528236552) (lf 1007699) (lf 1007699))) (node (node (lf 900803497552822404) (lf 8043699234030272217112) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 119858981978166) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 1103472078591655956) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 8191020978444014092300) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 1116994970222805032) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 1026932871938015296) (lf 135802102669463) (lf 135802102669463)) (node (lf 761933) (lf 16845635654) (lf 761933) (lf 761933)) (node (lf 3162411) (lf 90170691616804) (lf 3162411) (lf 3162411))) (node (node (lf 102815008776339) (lf 7822257251347178405932) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235326147) (lf 1008918473831350348) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 138001058758704) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490145) (lf 104465953390654) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335431) (lf 1026943869403299936) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 14227767348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 1130511267736879112) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 693629116385280008) (lf 2056403) (lf 2056403))) (node (node (lf 112161729912964) (lf 8486529178191163850776) (lf 112161729912964) (lf 112161729912964)) (node (lf 12819243183) (lf 954865381221597242) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 137999447932950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 720658413683654676) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 1035940071326973992) (lf 1237015) (lf 1237015)) (node (lf 16644513944) (lf 15033172032) (lf 16644513944) (lf 16644513944)) (node (lf 15101321423) (lf 134702523777060) (lf 15101321423) (lf 15101321423)) (node (lf 3359031) (lf 12349341800) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 8412634126500250615852) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 9150566961834990714964) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 134703731900490) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162479) (lf 999903577189843006) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630814725) (lf 1116976278524985368) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 7379535399074901999670) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 1130488178260787212) (lf 1958095) (lf 1958095)) (node (lf 8121147447) (lf 747672311913824264) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 1008900880973791272) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 8412634134196832010298) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 137998776467478) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 855765298966937620) (lf 3195149) (lf 3195149))) (node (node (lf 12282224791) (lf 1026943867054456872) (lf 12282224791) (lf 12282224791)) (node (lf 9224218816401005428890) (lf 8486457146985404858440) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248821409) (lf 1103478676869480486) (lf 17248821409) (lf 17248821409)) (node (lf 3547567) (lf 855785095276511268) (lf 3547567) (lf 3547567))) (node (node (lf 88521290481808) (lf 123156845821996) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412670172896167501956) (lf 136353669906516) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 109412288167125515646877738) (lf 138001863196740) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375485))) (node (node (node (lf 1122439) (lf 100065759117336) (lf 1122439) (lf 1122439)) (node (lf 59926672416805) (lf 9150485880549023481910) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646737) (lf 137998105100300) (lf 1646737) (lf 1646737)) (node (lf 136905708437688) (lf 909801897425715208) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1204243) (lf 7113965608) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 125356808634426) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 1130525562596212762) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 101165136805910) (lf 3490073) (lf 3490073))) (node (node (lf 101715094446217) (lf 918828887084269612) (lf 101715094446217) (lf 101715094446217)) (node (lf 860289795624386718) (lf 126457259802696) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731139018789) (lf 1103512761730449446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 91266445000742) (lf 3473749) (lf 3473749))) (node (node (lf 15235080355) (lf 954865381221548084) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 136354475212896) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648378493358686254) (lf 1130525565817438282) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 9060122664)))) (node (node (node (node (lf 155659) (lf 13422878792) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1008918473160097844) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 134700912934920) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 666607516339306504) (lf 679987) (lf 679987))) (node (node (lf 352267) (lf 8265096191712208519192) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 9150593966940080570422) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076821) (lf 134702523645972) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007277) (lf 101165808320524) (lf 2007277) (lf 2007277))) (node (node (lf 46732801155093) (lf 126450682822696) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 981901273039798336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 138003608764510) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 91270203375654) (lf 3309867) (lf 3309867))) (node (node (lf 119857371898002) (lf 900814488306450476) (lf 119857371898002) (lf 119857371898002)) (node (lf 1613893) (lf 1026932872340865100) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 1130514568956166192) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391845) (lf 107764488405060) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 126452897759334) (lf 1597603) (lf 1597603)) (node (lf 22542605918217) (lf 1026943867054456884) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906480269) (lf 134699301928968) (lf 15906480269) (lf 15906480269)) (node (lf 1728691) (lf 882793497022201864) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 126454038577176) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 102261695447098) (lf 16040452267) (lf 16040452267)) (node (lf 16510599378) (lf 1130496975025029142) (lf 16510599378) (lf 16510599378)) (node (lf 3326211) (lf 693635712381304852) (lf 3326211) (lf 3326211))) (node (node (lf 10256524826167014998022) (lf 1008922871206674472) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957909034) (lf 15435874368) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008928926708908190) (lf 1103489671851704356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391803) (lf 107762877661252) (lf 3391803) (lf 3391803))) (node (node (lf 10805829787) (lf 112161729380396) (lf 10805829787) (lf 10805829787)) (node (lf 125908377215173) (lf 1008922871877861460) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738601) (lf 138003608961118) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359091) (lf 107759119564868) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 7527046284777389129752) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431523) (lf 8486340043499488362550) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101190349) (lf 738667312957390860) (lf 15101190349) (lf 15101190349)) (node (lf 16712130743) (lf 792708308187611144) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 1116987273641295912) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 112162668904506) (lf 3557187619) (lf 3557187619)) (node (lf 12691792317210304249880) (lf 1130494776270176282) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3244303) (lf 909808494495481876) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346069) (lf 1035953265466703912) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 8265123239698251857992) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 101166210834470) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 828755801064947750) (lf 3211591) (lf 3211591))) (node (node (lf 1008894837821472912) (lf 126455380754476) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736546106405347334) (lf 1026940568922259546) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315742765) (lf 138001863475268) (lf 7315742765) (lf 7315742765)) (lf 3473789))) (node (node (node (lf 40133852209157) (lf 7822257240352062128152) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 8265060179407863906358) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1130525561656688652) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 5682263784414951669772) (lf 1007707) (lf 1007707))) (node (node (lf 3422740499) (lf 954863182198259752) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 12483117114) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 137999716450340) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391773) (lf 909809594007109654) (lf 3391773) (lf 3391773))) (node (node (lf 828750302635278484) (lf 94565113954348) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 175926223028272) (lf 8265096220299510841420) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678058756990325784612) (lf 138001058709546) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342681) (lf 101166479114282) (lf 3342681) (lf 3342681))) (node (node (lf 1351717) (lf 12482723892) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1117018059967381604) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105583) (lf 1130534361910591562) (lf 2105583) (lf 2105583)) (lf 837764092583575559)))) (node (node (node (node (lf 548883) (lf 1008922873824018516) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1117004865827602484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 1130494775062216712) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007267) (lf 720658412878348296) (lf 2007267) (lf 2007267))) (node (node (lf 5167751181) (lf 9150539907251877609496) (lf 5167751181) (lf 5167751181)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632852) (lf 137998641971220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1941693) (lf 738667310608580620) (lf 1941693) (lf 1941693))) (node (node (lf 117108257235091) (lf 1026930672914726952) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 1117009263874179136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034767) (lf 134706147623022) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 96767761236016) (lf 3244337) (lf 3244337))) (node (node (lf 1812111373) (lf 11543248940) (lf 1812111373) (lf 1812111373)) (node (lf 55531042086981) (lf 126457528238156) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 138000521297968) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 130854232637510) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 774702701744554008) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 125351439925300) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 137997836943368) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 6125057697579801018376) (lf 958565) (lf 958565))) (node (node (lf 1302673) (lf 94561490010152) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 8043681238323460374586) (lf 1450033) (lf 1450033)) (node (lf 16510599318) (lf 1130507970141470742) (lf 16510599318) (lf 16510599318)) (node (lf 3383707) (lf 87970863054868) (lf 3383707) (lf 3383707))) (node (node (lf 87421443301523) (lf 1117009263874179112) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916399648923) (lf 8043699260418551283784) (lf 103916399648923) (lf 103916399648923)) (node (lf 193520556818524) (lf 1130514568150859812) (lf 193520556818524) (lf 193520556818524)) (node (lf 3277119) (lf 111061412544586) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 116559775957036) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 1026937270387376212) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757233557544) (lf 1130511271360757822) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408249) (lf 6980042822) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 837753097467363352) (lf 11074183301) (lf 11074183301)) (node (lf 102266125508770) (lf 1116992771199598646) (lf 102266125508770) (lf 102266125508770)) (node (lf 1843407) (lf 1130496974353940492) (lf 1843407) (lf 1843407)) (node (lf 2039929) (lf 1071957875511640072) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 4295393320) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 116560715481146) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 138001058578458) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 101165808402454) (lf 3195157) (lf 3195157))) (node (node (lf 88520954929301) (lf 1117019159478976552) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732417495893667069982) (lf 1008916274808094792) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789603) (lf 134701315047462) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 882806693175001126) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 918834384642424884) (lf 2885984291) (lf 2885984291)) (node (lf 57729259987013) (lf 126458467762266) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941733) (lf 16442392646) (lf 1941733) (lf 1941733)) (lf 123154362793995))) (node (node (node (lf 79791760605864921497911300) (lf 954846689523925016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460059277) (lf 8265096208204882935862) (lf 103915460059277) (lf 103915460059277)) (node (lf 1745107) (lf 1130534357749841932) (lf 1745107) (lf 1745107)) (node (lf 1007725) (lf 6272559594774731063308) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 12214255656) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 981894675969933376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 138000521756720) (lf 6241869909) (lf 6241869909)) (node (lf 3227941) (lf 87971265708058) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 7527091331768779194412) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 9150539935839179931724) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 138000118366250) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490139) (lf 855785096081817648) (lf 3490139) (lf 3490139))) (node (node (lf 55528357437477) (lf 125351036977204) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 136354877866086) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753462198448) (lf 138004682096728) (lf 140753462198448) (lf 140753462198448)) (lf 1105972)))) (node (node (node (node (lf 1204357) (lf 14228185172) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 1026937269984591924) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124504285601103884) (lf 134702523547656) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2023651) (lf 675614716802023432) (lf 2023651) (lf 2023651))) (node (node (lf 94567664820356) (lf 8412724187497681911832) (lf 94567664820356) (lf 94567664820356)) (node (lf 7449468967) (lf 12214681654) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 134700107366420) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018081) (lf 855785093665898508) (lf 17249018081) (lf 17249018081))) (node (node (lf 116558434312338) (lf 13422362664) (lf 116558434312338) (lf 116558434312338)) (node (lf 16644513974) (lf 1117012562409111616) (lf 16644513974) (lf 16644513974)) (node (lf 12913153249393756454942) (lf 1103475378200330276) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424565) (lf 107764488863812) (lf 3424565) (lf 3424565))) (node (node (lf 156136825323532) (lf 900814490588217388) (lf 156136825323532) (lf 156136825323532)) (node (lf 112713432342723) (lf 8265123246295321624660) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846502) (lf 138001461477438) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359083) (lf 12348883032) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483134469) (lf 1008889885857480728) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 15435874356) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 666609718919331852) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 738665112659066888) (lf 2007269) (lf 2007269))) (node (node (lf 1433735) (lf 900814488306286632) (lf 1433735) (lf 1433735)) (node (lf 11215841098488869093392) (lf 109963645616186) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287332377) (lf 1130514567211335702) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260681) (lf 828753600833699860) (lf 3260681) (lf 3260681))) (node (node (lf 10671562903) (lf 1035947767908483112) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 9150503904843137646664) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821471) (lf 134701181108260) (lf 17248821471) (lf 17248821471)) (node (lf 3408193) (lf 747687705076613156) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 119858310889516) (lf 14966579351) (lf 14966579351)) (node (lf 7822338331541218279556) (lf 9150621005030519259220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 1130525565012131902) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 130849266532440) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 1026904284635496472) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 8043681236124437119030) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101173905) (lf 138001058463756) (lf 15101173905) (lf 15101173905)) (node (lf 1693419988264583256) (lf 882780299661443080) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187977) (lf 119852807651368) (lf 1187977) (lf 1187977)) (node (lf 837769598262853778) (lf 9150566947541339553850) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610379350171) (lf 137999044624410) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 828753600967917590) (lf 3277079) (lf 3277079))) (node (node (lf 101715631349911) (lf 16643981352) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015844192430) (lf 1026930673317609544) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876069) (lf 137999850078246) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 999900283486847014) (lf 3490125) (lf 3490125))) (node (node (lf 12013838499) (lf 1035927976698888244) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 1026943867457142880) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676909) (lf 134706147213382) (lf 15906676909) (lf 15906676909)) (lf 954846692946640920))) (node (node (node (lf 110511187435657) (lf 8486403077401597247512) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460010125) (lf 116560447045686) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794259) (lf 1130488178797658132) (lf 1794259) (lf 1794259)) (node (lf 2105595) (lf 7231790286609372577804) (lf 2105595) (lf 2105595))) (node (node (lf 14161207443) (lf 1008908577555300392) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 1117002666804314176) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 104464343064638) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 855768597501820954) (lf 3260711) (lf 3260711))) (node (node (lf 6107127827) (lf 9150404810258172526636) (lf 6107127827) (lf 6107127827)) (node (lf 5570650179) (lf 9150566957436944203852) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820014244) (lf 138000118513706) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3318163) (lf 96764003139632) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 918844280247222324) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 138001460928574) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 138004682096744) (lf 974947) (lf 974947)) (lf 102263641604154))))) (node (node (node (node (node (lf 155653) (lf 12483354682) (lf 155653) (lf 155653)) (node (lf 125355399856260) (lf 1117002666804314164) (lf 125355399856260) (lf 125355399856260)) (node (lf 119860593524939) (lf 1103464381204840456) (lf 119860593524939) (lf 119860593524939)) (node (lf 1007667) (lf 720657313366704136) (lf 1007667) (lf 1007667))) (node (node (lf 900803498022609030) (lf 8412634115505134338072) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709974640019669132) (lf 8412724203990356328502) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 1103473178103300116) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 666609717644263436) (lf 2105581) (lf 2105581))) (node (node (lf 3556941843) (lf 12482723880) (lf 3556941843) (lf 3556941843)) (node (lf 105015642841255) (lf 112157300195392) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 134703731703882) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 792724804620124198) (lf 3195179) (lf 3195179))) (node (node (lf 120409073901723) (lf 8043618180232095678508) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 9150593979034708475980) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 1130507971886301232) (lf 56631493189671) (lf 56631493189671)) (node (lf 3514795) (lf 104465953521726) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 1035951068658057312) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 1008926169741606964) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832738501) (lf 134699301781512) (lf 14832738501) (lf 14832738501)) (node (lf 2056371) (lf 747685508200841224) (lf 2056371) (lf 2056371))) (node (node (lf 253969) (lf 9150611964845915668504) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 981886979388473402) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653250196) (lf 1103472078725873686) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 828744804740546580) (lf 3260675) (lf 3260675))) (node (node (lf 30238247673875) (lf 112157300195368) (lf 30238247673875) (lf 30238247673875)) (node (lf 1531963) (lf 1035953265466703936) (lf 1531963) (lf 1531963)) (node (lf 15101321375) (lf 101166076616740) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 104464342630462) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 8486421102795223040044) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 119860995244116) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500754985) (lf 138002266783818) (lf 66527500754985) (lf 66527500754985)) (node (lf 3285391) (lf 107758045675588) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 10200875032) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 8043618185729653817398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 134700912967692) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 828755799051681800) (lf 7986798647) (lf 7986798647))) (node (node (lf 927837191354318982) (lf 1026915279751708712) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1466419) (lf 8486421110491804434490) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 1130534358420930582) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 882786896731209748) (lf 3244301) (lf 3244301))) (node (node (lf 6715326495144419672198) (lf 1035951066443415592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227823600260169882) (lf 954873079279550536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 1130500274633703462) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178821) (lf 101166076461092) (lf 3178821) (lf 3178821))) (node (node (lf 1008894837821472912) (lf 1026915280154820652) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027628456416746422278) (lf 8486511200076538052698) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1941613) (lf 134703328460868) (lf 1941613) (lf 1941613)) (lf 3391869))) (node (node (node (lf 1237127) (lf 837753097870065688) (lf 1237127) (lf 1237127)) (node (lf 59926672416781) (lf 109963377180726) (lf 59926672416781) (lf 59926672416781)) (node (lf 1843345) (lf 1103492968776024076) (lf 1843345) (lf 1843345)) (node (lf 140754200461496) (lf 909801898499457032) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1543675923) (lf 136347495333928) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1035930175990972474) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 137999044902938) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 855766398478565398) (lf 3195163) (lf 3195163))) (node (node (lf 101715631349897) (lf 954857684640104492) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 13422641224) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162274341) (lf 1130534359494672422) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490133) (lf 91266445148198) (lf 3490133) (lf 3490133))) (node (node (lf 12013887651) (lf 981886979388424244) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 1035953265735155812) (lf 13490495625) (lf 13490495625)) (node (lf 16040911055) (lf 134703731245130) (lf 16040911055) (lf 16040911055)) (lf 102263641554984)))) (node (node (node (node (lf 286731) (lf 954875276826345483) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 1026932871938015284) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710789) (lf 137999447818248) (lf 59928551710789) (lf 59928551710789)) (node (lf 111830139851395718072385586) (lf 666607517547266056) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 614411) (lf 8412670144302153367576) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 1103486372243030036) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 87970326036492) (lf 2007261) (lf 2007261))) (node (node (lf 3556941829) (lf 524328) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651925158) (lf 1008922871206674496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 16442982504) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 93469226352682) (lf 3457325) (lf 3457325))) (node (node (lf 119859250970779) (lf 1026915279751872556) (lf 119859250970779) (lf 119859250970779)) (node (lf 46734412161093) (lf 9150611993433217990732) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 134701986283568) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 12348751942) (lf 3424613) (lf 3424613)))) (node (node (node (lf 873787397950718084) (lf 15436144742) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727112241189) (lf 1117015860944044084) (lf 57727112241189) (lf 57727112241189)) (node (lf 121509793800333) (lf 137997836812296) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056518695862450) (lf 87970057601032) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647199) (lf 1116976278525526040) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 1116994970222854202) (lf 12819226791) (lf 12819226791)) (node (lf 14899888278) (lf 1130500273559961622) (lf 14899888278) (lf 14899888278)) (node (lf 3350935) (lf 101165808386068) (lf 3350935) (lf 3350935))) (node (node (lf 10256632912558071889926) (lf 1026937269984591912) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11585104751532957909018) (lf 136347495776320) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 134701180829732) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 107762877792324) (lf 3506491) (lf 3506491))) (node (node (lf 10805829783) (lf 8265096202707324796972) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853765) (lf 9150593983432754987092) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139051561) (lf 16443179112) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391859) (lf 111056580591686) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 7822194189957278826520) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649251) (lf 837769593363054646) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695949) (lf 1130493675819008012) (lf 1695949) (lf 1695949)) (node (lf 2023655) (lf 855785093397463048) (lf 2023655) (lf 2023655))) (node (node (lf 3288473609) (lf 11543085096) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 8043735281518988918842) (lf 3557187603) (lf 3557187603)) (node (lf 12691900403601361141784) (lf 1130496975293464602) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260687) (lf 999880487445659668) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346057) (lf 125351439925288) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 9150566955237920948296) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 138001058676774) (lf 7181492323) (lf 7181492323)) (node (lf 3227975) (lf 828759099599880230) (lf 3227975) (lf 3227975))) (node (node (lf 123156108083344) (lf 1116987273641803820) (lf 123156108083344) (lf 123156108083344)) (node (lf 12027736546106338197510) (lf 9150612001129799385178) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693645) (lf 1103512763743715396) (lf 7315693645) (lf 7315693645)) (lf 3506557))) (node (node (node (lf 40134926082057) (lf 8412553050711841521688) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292621) (lf 8412634131997808754742) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933395) (lf 134699570495500) (lf 5704933395) (lf 5704933395)) (node (lf 1007675) (lf 720657313635139596) (lf 1007675) (lf 1007675))) (node (node (lf 5570224147) (lf 1008906378532012072) (lf 5570224147) (lf 5570224147)) (node (lf 65425170161703) (lf 136351925076026) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224362949183415074970) (lf 137999850668070) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440925) (lf 82470352125974) (lf 3440925) (lf 3440925))) (node (node (lf 828746454143238280) (lf 1116987273641361452) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 21475369008) (lf 8412670172889455689804) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076771388835266596) (lf 1130507971483648042) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359067) (lf 855777393594843178) (lf 3359067) (lf 3359067))) (node (node (lf 29139809902627) (lf 109955995140148) (lf 29139809902627) (lf 29139809902627)) (node (lf 58829174317131) (lf 15301689444) (lf 58829174317131) (lf 58829174317131)) (node (lf 1958065) (lf 16442523736) (lf 1958065) (lf 1958065)) (lf 116557292929076)))) (node (node (node (node (lf 548899) (lf 1026937272333533268) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 13690830900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124504285601153092) (lf 1130496974085505032) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007251) (lf 828744803935240200) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017446539126980612) (lf 116558433779736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1035927976967716918) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726246480931749908) (lf 1103492969312894996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1810621) (lf 828753600296828940) (lf 1810621) (lf 1810621))) (node (node (lf 117108257235077) (lf 1035937872303685672) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 14227767360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034719) (lf 138004682506350) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309873) (lf 96767761383472) (lf 3309873) (lf 3309873))) (node (node (lf 156136825372692) (lf 7527172396562072010796) (lf 156136825372692) (lf 156136825372692)) (node (lf 97926090784102505085681668) (lf 1117004865827848268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130857387704486) (lf 1130534360165761072) (lf 130857387704486) (lf 130857387704486)) (node (lf 3457383) (lf 111063023157322) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483101701) (lf 83566373699608) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 1117018059967332404) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 1130534357481406472) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 6493992579054663139336) (lf 958549) (lf 958549))) (node (node (lf 1433745) (lf 819749693805658152) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 8412616119798322495546) (lf 35737416605737) (lf 35737416605737)) (node (lf 135254830104726) (lf 1103489670912180246) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178761) (lf 999887088139354132) (lf 3178761) (lf 3178761))) (node (node (lf 100615582834835) (lf 14227767336) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916399583387) (lf 8265060189303468556360) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556818520) (lf 134701180977188) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309887) (lf 10738270296) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 8265123224305089069100) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 9150611997831264501844) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030211084331) (lf 138001460543550) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424633) (lf 122052770775110) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 83567179104280) (lf 13221666949) (lf 13221666949)) (node (lf 102266259726498) (lf 12214337590) (lf 102266259726498) (lf 102266259726498)) (node (lf 15101173961) (lf 1103478675124649996) (lf 15101173961) (lf 15101173961)) (node (lf 66528440295513) (lf 855758700689211400) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1187981) (lf 109955995041832) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 8265123232001670463546) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 1130507970409906202) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 87970997125142) (lf 3162391) (lf 3162391))) (node (node (lf 84122774184073) (lf 15435874344) (lf 84122774184073) (lf 84122774184073)) (node (lf 11732412989545260630046) (lf 9150593976835685220424) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007363) (lf 137999849930790) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 101166210400294) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 954863182198259764) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 14630600794) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941709) (lf 138003608223814) (lf 1941709) (lf 1941709)) (lf 83571943735320))) (node (node (node (lf 79791760605869319544422404) (lf 10201071640) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915728511141) (lf 8412670160794827784246) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698586323) (lf 1103464382010146836) (lf 14698586323) (lf 14698586323)) (node (lf 1007709) (lf 6493920523659648335884) (lf 1007709) (lf 1007709))) (node (node (lf 14161191059) (lf 102258876825640) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 1008916274136809536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869901) (lf 16443179168) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 828753601236353050) (lf 3162407) (lf 3162407))) (node (node (lf 3959676955) (lf 8264961094718503436332) (lf 3959676955) (lf 3959676955)) (node (lf 5570601027) (lf 116561923440716) (lf 5570601027) (lf 5570601027)) (node (lf 1099008066820260004) (lf 1103492970789290026) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244383) (lf 101166881636400) (lf 3244383) (lf 3244383))) (node (node (lf 55528894308389) (lf 7114063924) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979607107) (lf 16643981418) (lf 58829979607107) (lf 58829979607107)) (node (lf 958563) (lf 138003608305758) (lf 958563) (lf 958563)) (lf 837769590141796359)))) (node (node (node (node (lf 1335429) (lf 1035947770123173978) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 1035944469373550644) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980293) (lf 138001058430984) (lf 13758980293) (lf 13758980293)) (node (lf 2023635) (lf 720660611901636616) (lf 2023635) (lf 2023635))) (node (node (lf 112159850864772) (lf 8486511163792654336024) (lf 112159850864772) (lf 112159850864772)) (node (lf 7449600047) (lf 136351656640566) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653364932) (lf 137998642249748) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105569) (lf 101164465569804) (lf 2105569) (lf 2105569))) (node (node (lf 954846693886673028) (lf 954875276826345512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136351858475160) (lf 14630469696) (lf 136351858475160) (lf 136351858475160)) (node (lf 1576312102422429726) (lf 1130496975964553252) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3473717) (lf 12349341766) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 8412697198885266473044) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755045) (lf 134703329247300) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391851) (lf 130854232637528) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630618117) (lf 1026904284635398168) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 868404) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449862223) (lf 1130484879725854732) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 6494001586253917896712) (lf 2007253) (lf 2007253))) (node (node (lf 1695879) (lf 918828887084204072) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681310224) (lf 7822338323837052616762) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426865737) (lf 134700241453078) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 765693306419363860) (lf 3293449) (lf 3293449))) (node (node (lf 12282175639) (lf 119853881704488) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150620029098) (lf 112163608428616) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101321377) (lf 1103512761596231716) (lf 15101321377) (lf 15101321377)) (node (lf 3440961) (lf 828755800930730020) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 8412724198492798189612) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 126458065109076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 109412288176133265261609034) (lf 138001460822078) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539321))) (node (node (node (lf 188423) (lf 1116976278525083672) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 8265042165009354391606) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679505) (lf 1130507969470382092) (lf 1679505) (lf 1679505)) (node (lf 1693419988130267224) (lf 882780300735184904) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11879587985) (lf 123151745187880) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461703204) (lf 119859250413626) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510733373595) (lf 1130514567479771162) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293463) (lf 765694405930991638) (lf 3293463) (lf 3293463))) (node (node (lf 101715094462601) (lf 819749693805723692) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015844192414) (lf 9150611991234194735176) (lf 105015844192414) (lf 105015844192414)) (node (lf 59930430972003) (lf 1130525563401519142) (lf 59930430972003) (lf 59930430972003)) (node (lf 3342675) (lf 101166210678822) (lf 3342675) (lf 3342675))) (node (node (lf 15235063971) (lf 1116992771199516724) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745221) (lf 125359358771296) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906480301) (lf 138004682096710) (lf 15906480301) (lf 15906480301)) (lf 1008889888475185176))) (node (node (node (lf 684626317392527492) (lf 9150485864056349065240) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6936768500368374268044) (lf 8265123229802647207990) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728707) (lf 134700913033236) (lf 1728707) (lf 1728707)) (node (lf 2056429) (lf 666609715362562060) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 1026922976333217832) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 13422362688) (lf 105015777091735) (lf 105015777091735)) (node (lf 794717) (lf 138001461280830) (lf 794717) (lf 794717)) (node (lf 3309863) (lf 84669375381530) (lf 3309863) (lf 3309863))) (node (node (lf 6107389979) (lf 100067101294636) (lf 6107389979) (lf 6107389979)) (node (lf 6644392003) (lf 119860458373196) (lf 6644392003) (lf 6644392003)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 96764003287088) (lf 3342687) (lf 3342687))) (node (node (lf 125905692565637) (lf 954873077803057204) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 138002266234954) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 5460866824533992112136) (lf 974931) (lf 974931)) (lf 954865384644313146))))) (node (node (node (node (node (lf 286725) (lf 123154362794048) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 13422362676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860459299010) (lf 1130485978969063432) (lf 119860459299010) (lf 119860459299010)) (node (lf 811091) (lf 6124985639985762959368) (lf 811091) (lf 811091))) (node (node (lf 106507) (lf 9150503878454858579992) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 8486511180285328752694) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972369429) (lf 1103475377126588436) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105565) (lf 8781316788803793485836) (lf 2105565) (lf 2105565))) (node (node (lf 3556974613) (lf 109955995140136) (lf 3556974613) (lf 3556974613)) (node (lf 100617327796375) (lf 1117004865827602496) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 138002266587210) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 101166211137574) (lf 3244331) (lf 3244331))) (node (node (lf 120409073868947) (lf 837764095804915756) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 123158993305676) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1130511270421233712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539297) (lf 1071961177267748926) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335443) (lf 1117015861950873696) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 119853881704500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758931085) (lf 137997836664840) (lf 13758931085) (lf 13758931085)) (node (lf 1859795) (lf 792721504474628104) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 125354526933016) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 1026922976333267002) (lf 11745452199) (lf 11745452199)) (node (lf 14967005335) (lf 1130493676490096662) (lf 14967005335) (lf 14967005335)) (node (lf 3293443) (lf 675621313871790100) (lf 3293443) (lf 3293443))) (node (node (lf 30238650343447) (lf 1117004865827602472) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576050203) (lf 125351439925312) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070927) (lf 1103486373316771876) (lf 14967070927) (lf 14967070927)) (node (lf 3424567) (lf 104464342777918) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 918828889097732140) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 8412724220483030745172) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273269289) (lf 16443179096) (lf 57731273269289) (lf 57731273269289)) (node (lf 3309935) (lf 999906875724578884) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000343173) (lf 774702702281457688) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 8264979114614571089974) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 137999447851020) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 765686709349597192) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 1035922479140667432) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 918836585679126586) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769369) (lf 137999447965722) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 81369766608916) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 1117015860944044072) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 9150539933640156676168) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 101166210785318) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 909817290588504100) (lf 3195205) (lf 3195205))) (node (node (lf 123156108132504) (lf 9150611975841031946284) (lf 123156108132504) (lf 123156108132504)) (node (lf 98531217785703672605851654) (lf 9150593986731289870426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742821) (lf 1130525565414785092) (lf 7315742821) (lf 7315742821)) (lf 3416479))) (node (node (node (lf 1368199) (lf 7379535382582227583000) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 7822338321638029361206) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008919579920498832) (lf 1130514566540247052) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2056315) (lf 999873891047030792) (lf 2056315) (lf 2056315))) (node (node (lf 1812111379) (lf 426024) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 126456320278586) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675210) (lf 1130534358689366042) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 82469278236694) (lf 3277083) (lf 3277083))) (node (node (lf 6789122479188201341064) (lf 1008900880973856812) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 175926223028272) (lf 136352864600136) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280644) (lf 1103478677137915946) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3539285) (lf 828759099868315690) (lf 3539285) (lf 3539285))) (node (node (lf 15235113123) (lf 102261695397940) (lf 15235113123) (lf 15235113123)) (node (lf 13490487432) (lf 9150621013826612281444) (lf 13490487432) (lf 13490487432)) (node (lf 16040911023) (lf 138002266128458) (lf 16040911023) (lf 16040911023)) (lf 116557292929064)))) (node (node (node (node (lf 548875) (lf 1008918473160097803) (lf 548875) (lf 548875)) (node (lf 56628540137507) (lf 1035940071326974004) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 1103472077786349576) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 8191020976244990836744) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 8486457120597125791768) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 1026920777712959542) (lf 4228259887) (lf 4228259887)) (node (lf 51132995510293) (lf 1130507970007253012) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007229) (lf 87970326183948) (lf 2007229) (lf 2007229))) (node (node (lf 5704687637) (lf 918844280247222312) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 1026937269984591936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 10738425960) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 93469226500138) (lf 3178801) (lf 3178801))) (node (node (lf 119859250946194) (lf 94565114052652) (lf 119859250946194) (lf 119859250946194)) (node (lf 55530505183301) (lf 125358016593996) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 138000521166896) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457381) (lf 122058139484230) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 15435874315) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 15033172020) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 1130525561388253192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 87970057748488) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723245044590002182) (lf 10201415704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 12482773050) (lf 16040452263) (lf 16040452263)) (node (lf 135254830104726) (lf 134702523662358) (lf 135254830104726) (lf 135254830104726)) (node (lf 3449251) (lf 87970862907412) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856673923078) (lf 1035944469373550632) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11585104749883086422042) (lf 868416) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457348696) (lf 137999715713060) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211583) (lf 10738139206) (lf 3211583) (lf 3211583))) (node (node (lf 12819112095) (lf 954857686116761644) (lf 12819112095) (lf 12819112095)) (node (lf 125907571875973) (lf 123159530176596) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500509225) (lf 16845832296) (lf 66527500509225) (lf 66527500509225)) (node (lf 3252619) (lf 111057654333510) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 8264916047727113371672) (lf 11074117765) (lf 11074117765)) (node (lf 95669055742114) (lf 102266795671606) (lf 95669055742114) (lf 95669055742114)) (node (lf 15101190345) (lf 1130494775330652172) (lf 15101190345) (lf 15101190345)) (node (lf 16577781943) (lf 101164197281800) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 100059182432296) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 954865382698156090) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987383320) (lf 1130500273828397082) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293455) (lf 81370840498196) (lf 3293455) (lf 3293455))) (node (node (lf 48929945329673) (lf 1117018059967332392) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356244527) (lf 119860189937736) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504023779) (lf 1130507971215212582) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 792724800862027814) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 11543593004) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 125358956118106) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 1130534361507938372) (lf 7315693613) (lf 7315693613)) (lf 3539325))) (node (node (node (lf 79790579942186610048679940) (lf 8486340027006813945880) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915460059301) (lf 918834386655871030) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107586627) (lf 137998105378828) (lf 6107586627) (lf 6107586627)) (node (lf 2056411) (lf 6051198665889813790732) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 1026920777309929512) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 918844280247222336) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 134701584220202) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 101165808435226) (lf 3490077) (lf 3490077))) (node (node (lf 828750302635278472) (lf 11543150636) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1597507) (lf 8486457149184428113996) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304034852) (lf 1103489672254357546) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391835) (lf 909820589123387434) (lf 3391835) (lf 3391835))) (node (node (lf 55528894275619) (lf 116553870213172) (lf 55528894275619) (lf 55528894275619)) (node (lf 50032947060803) (lf 136354743648356) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941681) (lf 8255242328) (lf 1941681) (lf 1941681)) (lf 136348502523956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557293109332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 981901273039798324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285601153036) (lf 1103478674856214536) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2007219) (lf 7231799291609604079624) (lf 2007219) (lf 2007219))) (node (node (lf 112711552868493) (lf 9150566928849641881624) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400518164) (lf 134700107235348) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445858999802391134396) (lf 828755799320117260) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 83572884127876) (lf 109958276907048) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614297241) (lf 1008926169741606976) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913153249393756454942) (lf 1103473179177041956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 96767761514544) (lf 3375413) (lf 3375413))) (node (node (lf 156136825372684) (lf 7822320301741961707564) (lf 156136825372684) (lf 156136825372684)) (node (lf 97926681079912863791333380) (lf 13691076684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135255434215590) (lf 134702926594110) (lf 135255434215590) (lf 135255434215590)) (node (lf 3309929) (lf 111063023288394) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 837753097467265048) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 15301640244) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731147) (lf 666609718516678668) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 828752500516749320) (lf 958517) (lf 958517))) (node (node (lf 1695889) (lf 837764092583575592) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 8486403096093294919738) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332425) (lf 1130511268676403222) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 738671707447132180) (lf 3211529) (lf 3211529))) (node (node (lf 10268893331) (lf 1008926169741606952) (lf 10268893331) (lf 10268893331)) (node (lf 105015911276715) (lf 8412634141893413404744) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556802136) (lf 1103503965503078436) (lf 193520556802136) (lf 193520556802136)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 8486484153190006341676) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 125358553464916) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930565173291) (lf 1130514569895690302) (lf 59930565173291) (lf 59930565173291)) (node (lf 3449251) (lf 111057654448202) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 918817891967991832) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 7527172402059630149686) (lf 1417261) (lf 1417261)) (node (lf 1679561) (lf 1130500272888872972) (lf 1679561) (lf 1679561)) (node (lf 13872496543863466164312) (lf 855758701897170952) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805715081) (lf 112155286732840) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 8486484160886587736122) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961242) (lf 1103489671180615706) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 87970997272598) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462613) (lf 136347495776296) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309487) (lf 123158724870216) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 1130514568285077542) (lf 15504007331) (lf 15504007331)) (node (lf 3391821) (lf 909828290939273254) (lf 3391821) (lf 3391821))) (node (node (lf 11208532131) (lf 1008906378532012084) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 136354072559706) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941677) (lf 16442523718) (lf 1941677) (lf 1941677)) (lf 83571943833624))) (node (node (node (lf 79791760605869320014209030) (lf 7822320290746845429784) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390243469) (lf 954863183674900534) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1130485979774369812) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 828743704692031500) (lf 893021) (lf 893021))) (node (node (lf 10403111059) (lf 900822184887795752) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 1026930672914726976) (lf 101717107957927) (lf 101717107957927)) (node (lf 761947) (lf 12349341819) (lf 761947) (lf 761947)) (node (lf 3211559) (lf 101165405241370) (lf 3211559) (lf 3211559))) (node (node (lf 6107160603) (lf 8412535047308448284716) (lf 6107160603) (lf 6107160603)) (node (lf 5033746499) (lf 8265123241897275113548) (lf 5033746499) (lf 5033746499)) (node (lf 1099004218327990436) (lf 1130514568553513002) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277151) (lf 101166881767472) (lf 3277151) (lf 3277151))) (node (node (lf 55528894341157) (lf 136347495432244) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 137999045009434) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958547) (lf 1130534363252768862) (lf 958547) (lf 958547)) (lf 1116992772206690358)))) (node (node (node (node (lf 1597573) (lf 14630469639) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 116555346772020) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832738507) (lf 1130507969201946632) (lf 14832738507) (lf 14832738507)) (node (lf 2023603) (lf 693629114103578632) (lf 2023603) (lf 2023603))) (node (node (lf 918828891648401540) (lf 9150593950447406153752) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702699) (lf 900822184887844922) (lf 11879702699) (lf 11879702699)) (node (lf 1098999269653364884) (lf 1103512760522489876) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 101164465717260) (lf 3187075) (lf 3187075))) (node (node (lf 116558232961156) (lf 1008918473160097832) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475160) (lf 123152416636992) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321435) (lf 1103478676735262756) (lf 15101321435) (lf 15101321435)) (node (lf 3506485) (lf 111063023747146) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 7822338316140471222316) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 8486484175180238897236) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498697) (lf 16443179078) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457387) (lf 130854232637544) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 1035911484024356888) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 16643981364) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 1130485979237498892) (lf 1695947) (lf 1695947)) (node (lf 2023543) (lf 828753600028393480) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 954857684640038952) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 8043699252721969889338) (lf 11879702701) (lf 11879702701)) (node (lf 48933972287513) (lf 1130525562327777302) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 855785094202769428) (lf 3326217) (lf 3326217))) (node (node (lf 10671546515) (lf 1117012562409111592) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 8265096218100487585864) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490593) (lf 1130534359360454692) (lf 141302345490593) (lf 141302345490593)) (node (lf 3506497) (lf 828759099465662500) (lf 3506497) (lf 3506497))) (node (node (lf 8191210140627843104918) (lf 1008900881645305900) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670170696942895236) (lf 1117009263874359380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176133265261609002) (lf 1130534361105285182) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3187075))) (node (node (node (lf 319495) (lf 10200973336) (lf 319495) (lf 319495)) (node (lf 59926403964965) (lf 8412616117599299239990) (lf 59926403964965) (lf 59926403964965)) (node (lf 1843401) (lf 1103489670241091596) (lf 1843401) (lf 1843401)) (node (lf 140754200477940) (lf 74772696842248) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1319057) (lf 125351036878888) (lf 1319057) (lf 1319057)) (node (lf 1387172460461703188) (lf 123157785346106) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 134700509888538) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 855785094336987158) (lf 3326231) (lf 3326231))) (node (node (lf 88520954912905) (lf 837764092583641132) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015844126878) (lf 125357748158536) (lf 105015844126878) (lf 105015844126878)) (node (lf 59930430971973) (lf 134701315325990) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391829) (lf 1071957877524906022) (lf 3391829) (lf 3391829))) (node (node (lf 11476983971) (lf 12214255668) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 126458870415456) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 138002265997386) (lf 1957999) (lf 1957999)) (lf 1116976279532273688))) (node (node (node (lf 7379382255801213173892) (lf 109961363914776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 8412697182392592056374) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728659) (lf 87970863341588) (lf 1728659) (lf 1728659)) (node (lf 2056413) (lf 7453151215494289850380) (lf 2056413) (lf 2056413))) (node (node (lf 14161240211) (lf 1035930175722176552) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 954875276826345536) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 134703329050692) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 101166076919844) (lf 3326247) (lf 3326247))) (node (node (lf 50031738740763) (lf 7379535393577343860780) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 8412724216084984234060) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 138000118644778) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408225) (lf 104465953243198) (lf 3408225) (lf 3408225))) (node (node (lf 94569074278532) (lf 1008916274136809524) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 1103458883646619656) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 720652915320127496) (lf 974899) (lf 974899)) (lf 981886982408585274))))) (node (node (node (node (node (lf 548869) (lf 1035937874518523976) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 954875276826345524) (lf 125355869642884) (lf 125355869642884)) (node (lf 119860593516738) (lf 1130488177992351752) (lf 119860593516738) (lf 119860593516738)) (node (lf 811059) (lf 828743704423596040) (lf 811059) (lf 811059))) (node (node (lf 221195) (lf 8043735262827291246616) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1008906379203444790) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 1130500273425743892) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105533) (lf 6051225687487578062860) (lf 2105533) (lf 2105533))) (node (node (lf 5704458261) (lf 125351036977192) (lf 5704458261) (lf 5704458261)) (node (lf 105015642742935) (lf 13690830912) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 16442982488) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 91270203097126) (lf 3260715) (lf 3260715))) (node (node (lf 102265185853586) (lf 102266124582956) (lf 102265185853586) (lf 102265185853586)) (node (lf 1017928978064244931) (lf 8486529206778466173004) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 65427854647335) (lf 138000521019440) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375461) (lf 107764488273988) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 14630469684) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738445) (lf 1130514566271811592) (lf 14832738445) (lf 14832738445)) (node (lf 1859763) (lf 101165808287752) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 9150620972045170425880) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 1035930175722225722) (lf 12819226795) (lf 12819226795)) (node (lf 16577716375) (lf 1130494776001740822) (lf 16577716375) (lf 16577716375)) (node (lf 3318163) (lf 720660612706942996) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 981901273039798312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 15301640256) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070879) (lf 1130507971080994852) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 107762877513796) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 9150503889449974857772) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 8486511196778003169364) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738633) (lf 16845832280) (lf 66527500738633) (lf 66527500738633)) (node (lf 3482023) (lf 107759119417412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 7379472332187444281368) (lf 11074084997) (lf 11074084997)) (node (lf 102816082665643) (lf 8412553067204515938358) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 1103472078054785036) (lf 16040845519) (lf 16040845519)) (node (lf 2040055) (lf 828759097586614280) (lf 2040055) (lf 2040055))) (node (node (lf 1140957193) (lf 94565113888808) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 9150503897146556252218) (lf 3959857203) (lf 3959857203)) (node (lf 66526426767385) (lf 1130493676758532122) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211535) (lf 81370840350740) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 15033172008) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685099180) (lf 116561655005256) (lf 12685099180) (lf 12685099180)) (node (lf 6913040483) (lf 134702523793446) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 999889283538681892) (lf 3162439) (lf 3162439))) (node (node (lf 123156108132496) (lf 125355869110316) (lf 123156108132496) (lf 123156108132496)) (node (lf 12027736542807803314182) (lf 123159932829786) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315742797) (lf 134703328591940) (lf 7315742797) (lf 7315742797)) (lf 3441021))) (node (node (node (lf 1122313) (lf 7527109335172172431384) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786243596) (lf 8043699250522946633782) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 1103503963892465676) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 5534689831825006821388) (lf 1007723) (lf 1007723))) (node (node (lf 1812127763) (lf 918834384642424872) (lf 1812127763) (lf 1812127763)) (node (lf 30239992635415) (lf 1116994970223198266) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 134701181567012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375389) (lf 82470351978518) (lf 3375389) (lf 3375389))) (node (node (lf 720660063086346376) (lf 1026915279751774252) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 21475369022) (lf 8043735291414593568844) (lf 21475369022) (lf 21475369022)) (node (lf 107598678076773038304280612) (lf 1130500274902138922) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277145) (lf 855785095679164458) (lf 3277145) (lf 3277145))) (node (node (lf 8338730055520019054755) (lf 1116994970222805044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 126459138850916) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 1103512764146368586) (lf 131407076245678) (lf 131407076245678)) (lf 126452897726504)))) (node (node (node (node (lf 286739) (lf 981901276059746388) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 112157300195380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710733) (lf 1103473177297993736) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056437) (lf 666607518621007880) (lf 2056437) (lf 2056437))) (node (node (lf 24740152582149) (lf 954846691000483864) (lf 24740152582149) (lf 24740152582149)) (node (lf 7449485359) (lf 9150611981338590085174) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632900) (lf 134700107087892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1941725) (lf 828752500785184780) (lf 1941725) (lf 1941725))) (node (node (lf 83418980840614172431630340) (lf 954873077803057192) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 116555346772032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 16845635688) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 101166882226224) (lf 3211569) (lf 3211569))) (node (node (lf 981886983952621714) (lf 1116987273641459756) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55531042054213) (lf 1035940071595622476) (lf 55531042054213) (lf 55531042054213)) (node (lf 135255904018658) (lf 1130525564072607792) (lf 135255904018658) (lf 135255904018658)) (node (lf 3506533) (lf 12348883014) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 16644104312) (lf 872488965) (lf 872488965)) (node (lf 57727649128487) (lf 1035953265466703924) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 134699302060040) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 87970057879560) (lf 991349) (lf 991349))) (node (node (lf 1187975) (lf 136349643374616) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 7527172404258653405242) (lf 16040583343) (lf 16040583343)) (node (lf 16510501014) (lf 138001058545686) (lf 16510501014) (lf 16510501014)) (node (lf 3514795) (lf 909815095591780372) (lf 3514795) (lf 3514795))) (node (node (lf 10256632915856606773254) (lf 116555346772008) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105016045559963) (lf 16643981376) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401457348696) (lf 1103492970386636836) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244351) (lf 10738270278) (lf 3244351) (lf 3244351))) (node (node (lf 14966595743) (lf 9150539918246993887276) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 8486529211176512684116) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 138004682702958) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375481) (lf 122052099637318) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 9150359763266782461976) (lf 13221601413) (lf 13221601413)) (node (lf 102266259734699) (lf 900819985864589366) (lf 102266259734699) (lf 102266259734699)) (node (lf 1695945) (lf 1103475376589717516) (lf 1695945) (lf 1695945)) (node (lf 2023607) (lf 101164197412872) (lf 2023607) (lf 2023607))) (node (node (lf 10805715085) (lf 102258474123304) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 9150539925943575281722) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 134702523695130) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 693636811892932630) (lf 3326223) (lf 3326223))) (node (node (lf 1261056275853246472) (lf 15301640232) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 96111964126363120197550110) (lf 8412724213885960978504) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 855785095410728998) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 136350985551916) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 1035947768177016922) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315497005) (lf 138002265882694) (lf 7315497005) (lf 7315497005)) (lf 3383707))) (node (node (node (lf 79791760533807327459983364) (lf 102264782405656) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 112162400469046) (lf 95119232770189) (lf 95119232770189)) (node (lf 12470404363979179180050) (lf 1103512759985618956) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056379) (lf 6124985642184786214924) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 1116992771199516712) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 954873077803057216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 138000119103530) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 87971265560602) (lf 3522845) (lf 3522845))) (node (node (lf 828750302635262088) (lf 7379517379178834346028) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4765294659) (lf 954875278302806092) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 1130511270018580522) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 999892582073565226) (lf 3473755) (lf 3473755))) (node (node (lf 29140078370853) (lf 119852807749684) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 15435907174) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105521) (lf 16845176920) (lf 2105521) (lf 2105521)) (lf 425991)))) (node (node (node (node (lf 1106053) (lf 1117009264881107028) (lf 1106053) (lf 1106053)) (node (lf 100617059360931) (lf 1008922871206674484) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344827939107644646129676) (lf 1130500272620437512) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056439) (lf 675614715594063880) (lf 2056439) (lf 2056439))) (node (node (lf 112711552835717) (lf 119856968712216) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 1116992771199942710) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1103503964429336596) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105593) (lf 828759097855049740) (lf 2105593) (lf 2105593))) (node (node (lf 954846693886673028) (lf 1117002666804314152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416630936) (lf 119853881704512) (lf 12416630936) (lf 12416630936)) (node (lf 1576312652513886238) (lf 1130494776941264932) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3391797) (lf 104465953980478) (lf 3391797) (lf 3391797))) (node (node (lf 1279072873453092876) (lf 8265042159511796252716) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 97926681115941660810297348) (lf 136353133035596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135255904018598) (lf 104465953677374) (lf 135255904018598) (lf 135255904018598)) (node (lf 3342697) (lf 122058139484248) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409392645) (lf 954846689523728408) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 1117019159478976564) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 1103463281961631756) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 738665111585325064) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 94562295316520) (lf 1302663) (lf 1302663)) (node (lf 35737416572945) (lf 900822187169611834) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769429) (lf 137998776188950) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 738671708655091732) (lf 3227913) (lf 3227913))) (node (node (lf 100615985504407) (lf 1026940568519524392) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911211163) (lf 918844282260521032) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321437) (lf 1130525563267301412) (lf 15101321437) (lf 15101321437)) (node (lf 3375425) (lf 828753601907441700) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 981879283881033772) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167502018) (lf 1035944469642133588) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930564976683) (lf 134702925807678) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473785) (lf 122052770775128) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1105927) (lf 981868287690702872) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 7822320307239519846454) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843405) (lf 134702523580428) (lf 1843405) (lf 1843405)) (node (lf 1693419988264583272) (lf 882780298453483528) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456905) (lf 116553870114856) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 981886980462428218) (lf 12550824083) (lf 12550824083)) (node (lf 104576584816600607743361050) (lf 1130511268944838682) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227927) (lf 738672808166719510) (lf 3227927) (lf 3227927))) (node (node (lf 88520954929289) (lf 868392) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911309471) (lf 8486529204579442917448) (lf 105015911309471) (lf 105015911309471)) (node (lf 1035953273856082082) (lf 134701315194918) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457357) (lf 101166210547750) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 1026920777309929524) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 8486529217773582450784) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676941) (lf 16845176902) (lf 15906676941) (lf 15906676941)) (lf 837753102634795032))) (node (node (node (lf 110511187370117) (lf 8265042148516679974936) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511117) (lf 9150539923744552026166) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 1103466581033435156) (lf 14295916691) (lf 14295916691)) (node (lf 1711434936395595868) (lf 7010429357724455305228) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013723795) (lf 981886979388424232) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 109958276907072) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 16845832352) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 101165405372442) (lf 3227943) (lf 3227943))) (node (node (lf 3959644179) (lf 819749697295401004) (lf 3959644179) (lf 3959644179)) (node (lf 5570617411) (lf 8412697194487219961932) (lf 5570617411) (lf 5570617411)) (node (lf 9003074083391570215076) (lf 134701583630378) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293535) (lf 96762929397808) (lf 3293535) (lf 3293535))) (node (node (lf 88255274378863047984037892) (lf 524340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 16442982523) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1007735) (lf 134706147213416) (lf 1007735) (lf 1007735)) (lf 12214919222)))) (node (node (node (node (lf 1204359) (lf 14630838362) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 1117009263874179124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980237) (lf 1103489669972656136) (lf 13758980237) (lf 13758980237)) (node (lf 2056419) (lf 693629115311538184) (lf 2056419) (lf 2056419))) (node (node (lf 112161729937549) (lf 123155503644696) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879702695) (lf 918836583665762362) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 1130488178931875862) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 101164465848332) (lf 3195139) (lf 3195139))) (node (node (lf 116558434312324) (lf 1026932871938015272) (lf 116558434312324) (lf 116558434312324)) (node (lf 136351858475160) (lf 1117015860944044096) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025195727) (lf 1130500274499485732) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 12349341784) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 8265060173910305767468) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 981901274113589332) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498665) (lf 16845832262) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506539) (lf 909831584239665214) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630683653) (lf 83569997578264) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 837769590544482358) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 1103466580496564236) (lf 1827023) (lf 1827023)) (node (lf 8121147495) (lf 747672309632122888) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 981879282806915112) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 8265060181606887161914) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865689) (lf 134700241584150) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 101165002588180) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 14630469672) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 8412670170690432434248) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101304993) (lf 1130496976098770982) (lf 15101304993) (lf 15101304993)) (node (lf 3522881) (lf 792723701350400036) (lf 3522881) (lf 3522881))) (node (node (lf 123705863954585) (lf 9150593961442522431532) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172895966150788) (lf 14227947604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133265261412394) (lf 134703328313412) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3219847))) (node (node (node (lf 581639) (lf 819738702179123224) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 900819988146356278) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101141137) (lf 134699570216972) (lf 15101141137) (lf 15101141137)) (node (lf 1153058410315284664) (lf 74773770584072) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1450129) (lf 126450682724392) (lf 1450129) (lf 1450129)) (node (lf 11363716796102272647188) (lf 8486529196882861523002) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 137999044771866) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 909828289865531414) (lf 3424537) (lf 3424537))) (node (node (lf 101715631349909) (lf 900814488306352172) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015575691422) (lf 9150620998433449492552) (lf 105015575691422) (lf 105015575691422)) (node (lf 59930430971941) (lf 137999850209318) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424597) (lf 91265371258918) (lf 3424597) (lf 3424597))) (node (node (lf 12013854883) (lf 102258876825652) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 15033253984) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493627121710) (lf 1103503968053215306) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 10201653272))) (node (node (node (lf 900799099506311300) (lf 7822338305145354944536) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 8486484158687564480566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 137999447916564) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 666609716570521612) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 102261695397928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1008918473160097856) (lf 135802102669479) (lf 135802102669479)) (node (lf 761941) (lf 138001863934020) (lf 761941) (lf 761941)) (node (lf 3457321) (lf 90170691469348) (lf 3457321) (lf 3457321))) (node (node (lf 85232590957989897410068490) (lf 7527109346167288709164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 8486511192379956658252) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 1130534359763107882) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440993) (lf 909831590682116158) (lf 3440993) (lf 3440993))) (node (node (lf 125355869642914) (lf 1026930672914726964) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300482) (lf 1130480481410842632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1007715) (lf 630578719320277000) (lf 1007715) (lf 1007715)) (lf 1116994971229945914))))))
set_option maxRecDepth 524288 in
private def p32493 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x437e33780870112332469f81b321bd420e06280cb19d630440309082a12f081c65390971b5e4434147866f06b2444617190d6a21f016c094510d8872354a86bc05b21ad420e06580c91822420c626509781c2039c84b504385b6410c195510b8f9e1c9a884c57f0b0a375a84bd0971991441e05f8360a20b19b4201841f18c1440e31a82db20a2195a387c45303911b0638786c0a203067466250ff8e061c3e38782b8a1fb19ec33c85f0a1f7095c625500d808a403287cc03100d943de6aa85851b9d433e8678092a1eb1efc3605077a0ee0ae2879ccc92113161466c4fcf8c1619dc7e787a88f0f159c30590890f0d43c60699094a1df1efc38150d580ba4392843c6c50f7a1afa367c43d210d1aae21a84391b9d1a9e3a880ad0d561b3a34ec6f30df61a7435386b30e9e4352876c6c901591a8605686c50d921a7435086b30e96435686a8070a1d71eb43a550e980ba017c6a950e7839a094a872c1d30421438e2c290e0a10f19b484350e186ea0f2a86fd05f054e42c601282529b0310e46c34207a16242b410390bf1b0235a286dc66d08763f846bd4d81a17e33dc6c08daf216242fc155866f035a0d84171830721b6316286ec06d0006049a86dccaf00ca436c0ce80e700b6032414a808901ba030c21790d6a1b741f466850cf8d821c3e3df870e9b0342fc6c050c3887a030a858c2ab00ca430c0ea90cf216206b467b50d98f5a1b5a858c2ab2161435e05686c90d421b5c09747138d4e1c4a86ac0070789434e04380891995433602681fca1870aac33790c306b9432e3de86d2a18706b48618ce8a18f010c04c50c3835a33c46d782ab2186431c86681ad036606ec05f867f0cf609f412b866d2196421c68250d185560194867c2f9043943361558065043a0be46b450c78036431a372c7a30dc9432e33685b9136e3314864c4d11a11431e33f867b0556430c13e80990cde02c41ae50c58cde08fc48150c38cde077412950c18af60f2a85fc66f05f20d6285ec2a706b942ee155835ca117422c37950b9833a049a85bc2ab061d42d63de86f2a167018403d50b18cde0d72857c7bf0dc542b633f867b0cde0a0414282a7215142ae14290a983ae094a853c7bd0e8d42963df86c6a14706b4850c66f213f0a841ae50718c46185c0318065061e41c284ec66f213706b41ae5099815a1b2435086d70251425e0d9905ea12b013404c509381da050a848c6d90f461be2847c12700da4236369908b8f7a1aca368c7bf0da142263e787a8840f19bc1035087883e100a842c6a70df5420e0b1804300f51e6e3e2879aa1031bec05686a70d9941e6337866d20f1081e153824e83ff07fc00d8206a0ff19bc17d8358a0fb19bc336818aa0f7074c107507981ea063a83bc0ad0e1a1ef4362507580960262839c4371bb541c633780b701720d826d7cdaf06b541be3108fe6a0db02c40598360a0d7075410e506780c2419a040c061010141a603282ab03aa087a833c66f00fe419605880b306b9418e00e802903f941860248fe28f831f0433b4daf9b5e417282fc66f0cda063a6d7c2fb1b5d41763108617095d0d6e337835986b602f41ac505b817e0d7282cc63b074a143424d5043a0861c9a82bc63b0cbd07860ef81e10c551abe35787b88a5f13ec297505582760c3a829c17b032541463d887178f8a1c5a356c7b30d5a1cec1b2504f81ba071a822c6770a6241143e1504d938a412e32790498c6e1a5c32e5047a00200aa358c6b10e6e0d9a178c36705e21cdc390c7cf0e4141163e2877c8e331c641b386ad0e75410e3e78714a0830b74801c67720061c6232cc62f0cb140fe375875f8f6a1d7a370c6af0dc11dc602882008e571dc43c1872a8ed71f3c3b5503d81b60b0281dc6370cb940e6337833d067e0b5412650378dd640d63da8718a06700940138556a0630794154824ca05f0a94126502d8f661ed43bf502b8c7215c4347849aa053006401383b8a04f07640eb9014a04b0cf480a902383ae4086153824ca03f018406b807aa03b03c408a501b81da045280cc115004a080a000c00500020a2c108901785721bcc3de870c868319bc1a28340a02b19bc1a05013816202d429450118c8e1982807c0b5017e070a806c06101aa057403e500b8e9a40263d186d8a00f02ec01550058cee1e2c801c7b50f8d40060ec81db0c553ffe22184069ffb191c32e4ffb81aa06ac0ab81c09ff3111c0614ff78c3218942564ff581aa06ac0ab81c29fe70354030816300f53fc60a880ed022d3fbe05781cb816e071a0e2c1cb016207124c7c98f068a2aaa331c6370cc53fb605e81c69fd719bc5744fe980c2035c03f4fe78c2e12b2258c4b10c3612aa2a0c5410a7e1a5229cc5390a6e1a527f2cc2709a230b27edc37d1fb53f8e03080d907c601fa7f0c1af0a763f7e21f85289fbb018406c83e300f93f6e20d8fd9887a0ffa7ebc67706ca1f0c3e287389fab190426286589fa712940b44fd189e619a41f785c709a7134c33b876b1f9f1f3c3e04fcd8c5e195c2b38fcb8f621e263e287888e1719dc38587a70f913f26285869488bf19a427983ef09ad1136226845f01853f1e07e81889f8b189430d85950b1e0ab410e4fc38c5e16b4260865a9f8318bc32086589f7f11d423b802a9f7b18bc32c85fd05b50ca633582cd06960ca27ddc1dd054a089232ac62f0ca9) (ReplayFast.packedGroup 6 0x30f46554c758afe3302397c2e72326327c1bc8cbd017e19bc05e837b1952094c65381d7194a08a48bd8351010e066c02c85e70af632d4366829718e91b36840821086f70b9c1bc8cbd22f6329c1a89193193e021c0cd80bf017a0164148872f1986179c2bd837b04221bec3bc86cd015a32d606585eb19551cbe1738ca706f232f48bd9193193e19b43978cb9195f13442dc8bd298eb32c484e8ca08e5f0d448c98c9f010e02fc02c866d0806101c65b8409004e00741b6837d0b0a32d401a83d3078a1d1c3a487bd0f7e1d0c34f8393002a120c0728c75194232bc0af811686f708c4660437985ce06e40d78ca086a302f433781cd03a6094c65442e78c46185c09091a505ce0de41a4831305d20dec3978350a1cf10e4680472f8cde469c0bd8a3e86a30a5c8c9819b017a450437b87ad0e5e0d421bdc2311a1e06bc8d191b086f346941bd918123260dec66991a5017a0bb48d982e7236a0de46de8db1817e02f4352c5e70c3e185c2ca4379a326334c04391430242066c05e80590cda0a6421d8bf922f20de410886fb0ef21b343a780ad0d4a031c6da8c5b09a245bc58b85b91ad52fe614c8059019645fa1bdc0bd234a464c84e8cc52356439a1b1c25319dd0b9e8c980bd235a0bb41738cd3213a3312176c1af037633ea173d1ad234a02f417382311b76427468742e7817a04848d691b3234a439c8da82e705160a648c5917885cf46d417682e72286039c02c837b04221bec3bc874f0d4a36d421983628d4b02fc33684071b660db421b83ca86f702fc05e857b0bce36f41bcc57f1b750d8e5fc80870336016433286cd0d4a02b40658db106c6005439c837906f61eae3e287ab0c1546d68a180e7033601648db91b5041d46de14582991b06462e2f58dbca1cf469405e866f213a0d6417190e705160a648c58cf0a1cf0164073819b21ce46d637d87790db604ba8d9cdb9213a34228d6d1a50242464c311861706920ba418991a3235246b447891b1846237ca8d6c2e9052e46b28d7c255048146b60d780e70336016409786d90f461be487391ab8462343a8d4cce1035e33128d1c50f2345460e336866f23060d2c56d51a78cda2c6a8d2cceb035e468e090906ea34308c46c8519f80b208a4019806c869f0c941a7519d8d6e1c426d8c0b1005a00bc01a8c5b233636c28a1c0bd0cde07340e99142a337109404d51998af6179a8cbcd7f22ce34f28cac5e71b25464e0da907920dd464621b8d00a31f0a4c1448d82a31b0a6c6bf518b8bd6344a860c0bf017a02dc3368db5080e36cc014836d21820892835c0bd016e41aa8c4c3d30789461e2bd821ea1cf02f4337907b041e43768738ceea11f016486e87790df6083c0078005211d437602c86bb0db643728c2c43b20e5460e3368a80a30308c46dd517f815a1b143de870d057545f612a82c0987b45bc61e517b886e32da8bccd8305d232aa852c015015a429434f47098d9a09043bc8708a15319bc68f90a91acd45de8bb8ce4a2cf075c8b35177864a35fa8bac4071b1145ce0eb8280a2e30a7469f47518e6a1d428b7c66f04d6093a843d087015909be026826f22db075c0fe516b8d8e02b28b4cd67064a360a8b3c66f04d20942868c1d521a145960c88c5aa2c71adc361516181ce049a8afc32504814576337915ca28f01948a3515d8366427a8abc089048144fe30f86170b1d44de159836a99bf1b4c89b8cdea26b19fc33d866f224b0a14141911d853a094a7f3c66f22b1337e369806719be41e489a81668e531f143944cdf8da622b483c8ca1028e44d463f4c79835e071a447c0d104ea0b02369c6d318f2183c30b86790cba3344190815f19891b4e7f382e312ae0404447814519a233140ac8163193e301c66f805b0062455c669913f0346447436987bd0d66449466680db053e0b048ae806f018e310413a8cc7046e338a8aec3e119c5455e17c90a322ad425606882752129456e3d9873a911f28ec080867d0c1e188424e888ea2b307741528252a2af33241168ccc911f0414086888ea2ab0f4c66b51538e1200543bc86a4a2a30a7c10e514f8cae453633b87b10f8a1f0a37fc7a70dfd452e30b862109513f9e89e8fe68d5f1abc3b15147853e41aa7f3c35b228e334c336866f0316048431081b51fcd420e8418d428edb1f143b647278c82195c177822f06c91ac635887268f671ed43d951498d9a02b28a3ccd320f232c23aec7c50eb9451631a82c705b9450e1298d6aa27b44f47f5514180ba19bc83d820f21ce332a89fccc919a6188c30b866f193e0c4c1748a4b227b2a641a58b2ca2770b1c16d513983660d8289bc1a920f941e60d89078a26b19b433780ef031941d60679074a267332c2dc8cdaa26303540ab807a9fcb3f94603512f8cda3f82896c441018544ae2238528a25310dc6a9512783aa07f2892c23919c5448e0589074a08718d4821512180c2036403d50fba1f60abc337835d037606dc837511f80c606dc17d8142a0870b1c8215101a202328288ec12701ce038c63c50fd815a429438147018f7a1c0287dc2b121f9346e68d90fb18a1446e066807aa233074c2c28214a22f1eb437b511581ce435a889c0cb01922ffa68dc25f04b2346a87ccc4518fe064466250df82b601ea35bc7ad0d6d425e02e822d21f1420e83f820721be420c3368ca7212e06946758fe11ab5)) (q (ReplayFast.packedGroup 6 0x46146e94d0f8252340263fcd6b052a36f2094c6170c4232d409482e712fb42fc67b412999f60b9c4be91931fce434c687819b00b236440568c7f0d4e04a263fcd0f12fa0b9c8c980bf017a02dc3369073080e35bc1be8cd68daf102420141298252464c1738fe721a6343c0cd805912fa364405686c70f7e1c0c37186d7064a05fc00790888daf0b9c7f38cee82530b9c7f3919321a625f46c88d0f0336016405686c70f7e1c0c0bd86c90f5a430488881790dae42040dc9115194231fc0a38128a22b464c1738fe721a631146778ce9224607448d7511199de33a40e8825b048142060bd9080a1bb03b408e508185ce3f9c4be8d910692343c176919321a6066c05f80b1017a02dc3368d1319de3424840835119fe436e1be8406a1830b9c05e80b70c3e185c0ea90c0a113090412a9088a183163c10f508985da02c405e82c0a103016405686c90f5a1d2c36387bf0e060f4c1b783c50af6087c0e6917d048141ce1738fe7232641ae66f8df3a26633926ebc5b907f13646149918c9adf1b243d6874b06da00a402c83d3230e0f12687c97d087210dc6fa81af1a2525f62f582ed85da25f46c181ad19e125f6176897d1b0e10dc6c781af19e125f6176897d1b0d33062dc8ae8994b0a4c1928011002605fc1f9824492fb464c1738fe721a60bb46b382930336016405686c90f5a1d2c05f866d1b220f644be83c506da0dd48ba497d817e02f42bd857d23291aae014821c8d4f185c3108cb485db464c1738fe721a6066c05f80bd00b219b435585e70af60bb41468ca5035606bc35380ad0d921eb43a5897d195643846f283cb06da101a655c23907b21a824bed19305ce3f9c869828d0336016405686c70f7e1b8c05f8cd91ba635c465b8dd7064a039c11c817f20ee134412c91051b9d1a9e33d82e71fce464c05f867f0cda19bc3538cd91ba635c46eb8433064a373c20191050d9e3f6c22a8259050237041ef897c8d4f19ec1738fe7232602fc33f866d0cde10dc21891a91af637cc6f0832507b2100c367845518d20a043534ca585da0a3405f80bd0d5619ec17385e70af6464c7f390d3033619fc336866f198a33bc6878d01064a08e41ec86a10862341420186cf08aa0a0462286a784b225f2350c0590d410bb635582e7017e02f42f3857b23263f9c869819b00b20bb46528cef1a1e340468482890d4d329617686ab05ce02fc05e85e70af6464c7f390d3033601640d683631b7636cc6dc86a787b210dc35383c88d570b9c7f3820706c6464c869819b017e016433686ab194a33946899177035606bc6618df501ce41cc05686c70d921efc3d686e30e9605fc2688de9080e376c1b6837d07860f4c6e64ca580b2464c17382071fce0d8c35590d3033602fc3368cab198216e465280ad0d921eb43a58d6f19b6101c66c8feb86da0df48aa83c2994b439c21d8ca49adf0c948c982e71fce434c0cd80590c2e188405686cb0f461cc41a982e3196a3f9c33f867b0cde41ac674827d1a6f095c4c34cc18c2e18846778cb5835606bc2594caba1a6066c369913d05c632ac67790db035632be88a8ca899570c947f54ca5887206bc6e946ab9fce434c33682ed19f6334c6de8d6b1b7206ac65880e7195e1aaa5fcc4d117a51aae0cd8c3d015a1b243d6874b222243021bdc6ab1bb610c46f443798d8a02b21b1d18f051a35aa173c2e7035633ac17381ab06f2342417381ab232633146528bf9017e02f41bd85e70af60b9c0d5819b00b2021c1b18ca723221b32653c0cb0bd633c21b1c0bd0cde07340e98362994b0b9c0d591aa987b10dc6d94bf985ce06ac0db8bf9052e33ea5fcc2e7035633aa1bdc2e7036e0dec397c72f05320a6c6a6472f9ac60a5c6de437b85ce06ac689837b05ce06dc1bc91930e5e356c6dc8ce117f235ec1928c3d0872374a61ecbf91af6074c8c98ce1010e066c05f80590cda02b436386c90f7e1eb4381874b048a16e46f084071ba60db41be8585231237125fcd19319c2021c0cd80bf017a0164336866f04a600a40e681d7080e34dc6f08229086a1b342c28dd28e5f0dec17381ab0336016421d8ca5187a329c04380ad0d921eb43a5872f19d602f46558bf9045a08a48544cab835602f433790dc97f310ec0cd8059010e02b436487ad0dee1b143de870d036e06ac10782e319562fe468284d1230532ae05e866f1ad6360c127825505712fe6043843b0cda2c6c5fc84d11b11329e17381ab2326331261ec2e70356464c61e8cc4994b10ec1bd9193033602fc02c866d194a337c6648ca721a644cc05684070d9243cc66c836d06fa1eb466b874b2311329e8c9819b017a0164337825322de459c0e68c41198e021411490890d99329621d837b05ce06ac0cd8059010e02b436486cb0f5a1e8c3a58775187a1cbc68284d10a3531d63368d7509a22f42397c0bf017a0164336866f080e00a41b6837d04a635bc69f872f1ae130f621d837b0336016404380ad0d921eb43a582e7035606dc05f866d06a2101c1b6837d00b233ac6808cff0e5f16148c443518cda19bc1a88cfa86f70b9c0d581b706f2464c05e866d0cde032c0638cc519f634246898cf1188a45bc3678cef06a3341419285b909a22b5a173c37905ce464c0cd80bd00b219bc64f8ca7197a021c1a8917b06f632a412981d7194a08a43978cc3053231d436680cb018e) (ReplayFast.packedGroup 6 0xd448a58bfba25e3402269c19f010e45ea1a8c1790526021c0cf8059015a1b243d6874b0d8e1efc192914b0a1e19941a890c117f616cc26983c28b670f5c6ee44d38e06021c0098377048a13d42d984d286a305e41928d9106a237a415687e286a305e41498087033e016405686c90f5a1d2c36387bf0e061b8c6528dcd055a0d426c8cd9102f20c943378def1aaa362411689029bdf05e41498087033e016405686c90f5a1d2c36387bf0e061b8c65283c307b20f5c6f74d9182f20c946c8829f1b9a1f8c6f44dcd82f20a4c043819f00b202b436487ad0e961b1c3df87030dc6452c65282ec9b23452c30f86171b2237a42238dc1854625f26c8c1790526021c0cf8059015a1b243d6874b0d8e1efc38186e32296329417682a306a3462c1e142ed80b210fc1e183cb07ae15ec2f38df082f3067c8a580870cda19bc0bc84430806101c204802906fa0bb46a78fe719d2094c128829d04aa0d446ed8d531b0e37041168035220a433c8cc4351887237341a89153006a458c0494d4f8cda3f8467742ed8cda110c203837d06da008c014834900b219bc1768fe719d2094c397829d015a1b1436487bd0f5a1acc3a591531a9e468c6a94d4f80b20f0c1e583d30b0a353a176c66d0252110c203836d00b235c48c4874b0f5a1b2405682871ade36420bcd14b0cda0bb40bc8435234b3f84682417985da0a6c0cf808700b202b436487ad0e9605e47f38d751ae2465e7f38375231301641e1908387ae35e20bcc2ed0536067c8c481792106067c0438d530536016405691970172468e36487ad0dee1b143de870d0d660a6c09480590cde361c116919904aa094401281cd03ae083c69682e305d2467c65b81450285466614d82b8a32f19bc12782550d8a1ef4386829b1b0e08b415c50838536021c0cf8059015a1b243d686f70e96420c6aa90f71b1208b410880130795420e0438059015a1b243d6874b06ea0fb484183c2a32b1b143de86b300b219bc12981d71a2e00cc119807121070f5c6ac43ed86ea016405686c90f5a1d2c8414179810e0164056866f053a459c8b7824f04a609540e6817907da373a625c0df01850fb636387bf0d3e1b143de86bf010e01646968c6100660fb20bcc08700b202b436387bf0d3e312c01991931aaa0dd40bc519380b2161411486cc98971b1c3df869f010e01646988c4b06ea00bc0bc51898536021c0cf8059015a1b243d6874b1aea34fc6b8805921c50bb68a582ed1bd20dec6bf8fe706921cbc0cf808700b202b436487ad0e96376c1ba918923170f5c6f8518980b20f0a8c3c6c90f5a1bdc36287bd0d6635fc7f38d6306921cbc09480590cde465c14e8229039e467c129820f028a008401282e305d2050c66142ed833e021c02c918b1fce35c48c391890e961eb436482ed0159462e2f5918d230e462a8c8c2e9211d461e8c38ca71ae1461e2189186a31b0a3414b8d42a31717ac223819f010e016405686c90f5a1d2c37b91891ae2462c154919899ff0aa467f518b80b219bc6a98d711b0e0aa4129822d039a08428c4c44700b2461c1ba83cb078615ec1eb85e7055235e28c3cca71ae945ee0738dc585d2435a355c6ab010e067c6e246ab818e1aaa6e2cdf5052a19b46e9843900b202b436287bd0d7e37146c786cf087a1b5c6344dc59b8a37d46e98439052a016405686c90f5a1d2c8bd812922ff0a7c840517b9bea374c21c80591ab616141e44dc58cda374c1e98fdb1b8945e66ad8df50c3e185c3378dd30b3245d62c28ae2a2df0a748b750a182524282841c58507950fb63d283ed02f11b5e12c86d70f49357e6a9857d1abd352e8418d4aa10319b421e80df2102101a8aac35d0e5d36f66d78dbca2a701646b18ddb1b263734116803507a601c23d2c02f012517863bc87a50bc145066f4861f0c2e19bc2cc90f715c935be2228d6ea247032c2188caaa22319bc094835c82f305e400a4dc987b20f4c6e44de5819610dc2c08caa9adf19b420380231add1f8e09484410bd619bc6c491111bca08e43f180c299ff19bc129802119fd444606e8d049adf19b46b7840299ff19fc33d866f049e094c06181d719fd433600883c2a103008c06150738882187c30b866f055e0d842f383070b2935be22d80c299ff034c1424ce98cde0aa412980290cda111420342ed851a0bb2653c4410c3e185c7f382a912fb16542f342e78552094a094d1930252032c06382e7199a310436785eb20e50b9e35382e68d571b3c63443518d9e31c2176c5eb1acd0b9e173897d0252031c62286cf1a0a0b9c7f38cef05da344c2dc866d0cde33ec1a8832506e22b5c67f83ed084a2b121a8c129018e31143678d0505ce3f9c67782ed1a2616e40658cf1014a464c8698cfb06a20c9468481b91942039c3558ce903aa09d486646ab80b200cc0e8915304890bb66538129a32604a466c812905da464c1738fe721a6066c02c86ab222206ac0d681af210235bc05686c70f7e1b8c65b8d711b66039c88ac32502fd444617386ab1fce25f46778cfb1a1f19b43378731864a2b6a355c12905da464c1738fe721a6066c05f80bd016e016468781ad035e36cc8408d6f015a1b2c3d187310d554306192866f1981422665e84d119711aae7f38d71064a19b46e984d11b9e0d4c20382e30d55420684082931b6542067f38d7098ff364463f4d6f8bd6))) (q (q (ReplayFast.packedGroup 6 0x1f8c2bd80d318da448c630470d855a3f9c22085e70af635c46558d7c85770aec6a989b502f21bde336822d127d0aee63f808700b2312c39780ad0d921eb437b89b505761c341928d4d1b7a08b42c290e48e1b05e4336866f15b50aee625872f18fe26d404380590cde0aec6a68d6b1b7a08b42c286cd039a094412a90768577312c63f808700b21cbc05686c90f5a1d2c4da82bb1ac634fc6ac80c123290aee0bc8c4b0c2e187c2cc8c7f010e016439780ad0d921eb437b86c50f7a1c344da866f045a313483b82bb04aa460c12882e3039a083a626c66d237235fa625cc7f189a312c6d98ca782f2343a625c44105da04a46258cff1ad5312e63f8441136a0bb41469101189635f41f08d7898ff067c8d58d9e989b31fc176918f136a05e40438059015a1b1c3df86e30e06329c6a6832502fe003c120825504b2095c62690f11a2d329e36487ad0dee1b143de870d00b208b483d90e505c6160415d91831b7531fe4da8441194e46b46b5819f2106312a4dac2ed02f231fc86689399b0e081c6a18d930cfe19b430f86170cf619bc2c28599179e2b5449c8229215208f42dc823f1b1226d43678280a153359c15390a8a19b41cc63fc2ed1b0e0bb46c1819f222a05e48668fe718fd4456176844102f204a4336866f19fe45a456d4c7f9ace31fc1eb8d8c9a9708b46a55101825233fa866c6170c3e16643368d432372364a63fc08700b20bb48c780ad0d921eb43a586c70f7e1b8c11e817922d24332625c08700b202b436487ad0dee1b1c3df86e30d8a1ef438686b302f234fc6b5822d00e2000c002817f041e0d2c15d4ab19a1e360a355c0710d661ef43a383c285db04a45588065053e0bb42178c4a85db2ac414f812905da067c88090a3225e367a176c2ed0d56428c68046ab85da2ac47f381791ae216ce6878db2860f11046ed42ed95620a7c04381290cde0bb41a4836105c617ac6d7830701ce468c14a90d6860f0bb45588129053e19bc1b083071fce05e404380591952420414a8cb9015a375c8d986c685db2ac414f8fe702f2021c09480590bd631fc05686c70d921efc3d687530e96461c8aa91150d5645fc8b885b306ea375c1765155810e01645588fe70bd631fc8aa51879ad636f48408dd71b6945568aa80aca22b1b243d6874b0d8e1efc3718ab102f2021c094805922fe0f0c8b8801122291aae0bc80871bea35ec3558de11baf0dd46eb51718d921eb43a58fe7232e35d28aac6cb0f461dd48c34d9f833e06846dc4ab1825219bc84f8ab09a5b0a4483d4ab182f204a455880df1a5a10bc6cf4d2d956234b483fd1ab1b7134b655880df02f204a40d08d2d1b3f17ac6d9881b9b7a3534336861f0c2e19bc2c2859910362f3c56a80c3053a35ac15e823f136934b65588d4d010e016421e84411b6a36cc3978dbd06ea161405686c90f5a1d2c1e283d91b752ac60bc81291a5a10bc6cf8dc117f619b421781290a5205e40b8866f08720dec20190811fb6114c14e8dc922ee2ac26cfc42f0bd646146fa843922a934b6696843f033e021c02c8dc10e5e02b436487ad0e96367c6ac8bfa9b3f01646ed918b1b3d34b60bc81290cda19bc696907f01be2b6c40f80c3064a45c283fc19f010e016469685eb0e5e41fc05651b781be46c28c3c1790a3541fe0bc81290cda187c30b859922aa46e48c34d2d88821cbc696819f010e016405686cb0f461dd40bc861f0c2e166483f81790cda46dc8dcc58517a146de0cf808700b202b48c3c1790cda19bc3989186a36b1d248d9c7bf0ea546c614e80c2a19b43340bf51af81b607028aac66d0cde2b6c40f83251ae20a748aa517b80b202b436287bd0d6601c400286cca2ab19bc1279111857e030a882c0db038541fe28d8d5a9a5b05e4336866f1aa62b6c1928d7122ce34b4114893e9b3f0f0c1e4836d06ea466487b8de88d4b316c8b78d6a82f304a4337914b02f21a9406591ab213e4412352c6a52222185c31084af20fe367a888c6a502f236ca839c2af22211a968a590c102f245543529073040e46aa839d14b025205e404386170c420ab42f391a30af644bc6b79101095e41cc6c1918f1b76448c6da46a5a2aa43040bc914b010e0164336861f0c2e19bc3528dbd0b3210e46ac917b0e961eb436480ad02fa44147f08ceb0b0a08b447e51ab8cda46aa8d6c61f0c2e0a1c4be46a5a18205e48a5866d0d4a0abc8d5cfe119f5455686091ab22a944060b8866f220233ec1838360a35704a48d2c0df2311468e7f386170cde18846b58361060e12ba8aac179218237046de8439010e04a48aa80591ab21d2c3d686c902ea02b26acc43900b235641b68375233243dc2d983c8a33319b420351558cde0a1c8aa4d59887201641e183cb07ae16146ac517b851e0a646a14179a29619b40bc8d90a2a70ba42dc8a4a82f3452c0bc80c722f6032c88290cf064a031409490c123121b3c8a9518980ca0a7c061517b8cda3f8462251538cda187c30b866f1b8216647f08d051a2633ac2dc9174a20b19b47f08cf0a19f19b47f08cef22de31126e0c61f0c2e3702860c43f229505e68a58ddd02f137be1568d6e9bbb19b422181290a52373622b840287d33f846894179a29619b40bc91a486a30ba45264179a29605e41a8866d025210bc29483250cde0fa41f88457158936467f08d00994b19b421891a486a3) (ReplayFast.packedGroup 6 0x1c362f585b30e5e1bcc38685211fe91cbe68286170bd6187c2d985990cde1cbc6a68db31b7a16142dc874387d61cc60bd8ae28e5f0c9430b861f0b3219bc68985b915c633ac2c28d008e1b1c346da832522811c363868db91bea0c942dc91788e1b134468783eb0b7236f2379c1290c3e185c3378c11183a309c61983250b7216648ba8c248daf050c00c91308d9f134468746bf89a204a4336866f0e623072355c0d7018519960948c0a8b6719b42f58cef1fc2332c1f6c3ed1af50bae6ba8d7f086a34fc02e86c90f5a1d2c17543ed8c3e185c6b885990dee31d21b6c15300f50bae6b883750dee0f2a172c2e505260a446a642e58dae35aa15dcda309a236a20bcc241001e074c0bf8d5509a2356a094c93905760bac49c82bb02f204a433782e5217a332a172c2e502f23334664822d06da0aec66f861f0c2e0fb46d7859921e6431446286cf21590fb683982ba86db24e415d81290cde42f415d81290cde16cc3fe4363888e3702175c1290cde0aac1b082f902f23342172d0a1057705e415d893919a50aee15d8179025219b417583631fce0b946f7836d040e110c294905d20f214ec662436d8cda05e409486170cde18841b686bf19b10db633681290c2e19bc310866507da05e402c836c8ccb05e402c907906db33348698ce5019610e405686c90f5a1d2c21e8feb23310d8e17582bb02f201641b180a30156081c221919920ba0db41be907919ae333466c8cc91b9200d411686aa86c70aec8c6866d02f204a433783631b0e33646a980cb20f2063c11680ef0cc90d8e15d82eb0cda04a430b866f0c420d8c35fd07907db063c0138407088612ca1b1d18d06c605e402c8ce5199a33248798439019608b421e919906fa335c1e9917b0d3a002c108436382f204a402c844519d24664013837d20be335c6668cd91992332c01a83d3019608b403886b30f7a1bcc35f90e485d70bac1b183ed1fce24e43fe446b8e1a330a1f6c2bb06c61cbc49c837b02f219b46728cdb199211ac0458179199a032c1f6436386c60baa332ccb70cca32421b1c12920fa0d8a332c2e9028e423a1b1c441057605e43368ccd19b60a340458363055a179c2bd8ce3224611ae235820686c70aec0bc8ccd06c619b40bc846b9fc233121b1c1791992022c146820719c2379467142e5a31e0d8c6b342bb82f2337c094866d0cde17ac1728cd31b7a063c01382bb0b7236d4183c43d080d0aee17282bb053a35aa172c5eb02520b947f3829f20fa1d4a172c2e505d704a483e817919b10b962f5872f060e05e409480590cda19bc47b8403080e1024014802706da0df482f8cd719ca3324879803507a610e41e587470e921d3c3de87bf0ef21d0c34f86fb072a0e4c88e817919be17142a48bf500b219948698ccb03a6439488c8015046208a417582e508d61e1a47bc1290bd61cbc83e88f6927304a483e48f786f605e402c8ce51992336c3fe858506ea459c1e58cc70e9e073c11487790df608423fec17920d50c1e18380c1017617ac7f387530cda19bc094818f004a44fc10f47e38112435a3a9c17919be04a4672908122650c1e0bc843f0182337c094866d0cde1d4c1838cd9031e00941298d710b7242046e74753818204a48408179040e17ac397812920fa10bc060817919be19bc6728cc919b644cc045916722de094c6638c41039a031c8c9470d8b7232a237bcd7f0b0a34fa36bc2971a7d1afe2c08ce285db429c35942bb82f204a4336866f19a635ac858818e840f068c0d38cbd20f233820bcc179040e032c15d82ed19e224e41f4c2af21390bb685082bb840e032c0bc82bb156204a410380c505da43048c442ed857605e410380c705da19b41f48c5b1b7a35343678db50b72460449d43eb9a9a36f4336861f0c2e16646d98585179d0fa665382bb82f2081c065866d07d2359c7f38d43057624fa1f4c207018e433c8a542ed840e032c0628179025219b433784410bd61afc6c183250ffa030c1568d4311ee0aee10380cb2341081e0bc82ed05760fa41f58daf040e1b5c37b910c87d741cc1f4c1790cda19bc1f4873105760fac8c28dbd1b7210e45fd43eb87d20aec094870d00ca0ab46b783eb1b6610c46da43eb885e04a46b781790cda19bc19287e315ae0fac061845b15791c3615d870d187a41fa386c70d0cda36443a9866f0cda05e41f48325222a356c11688f68ea70aec88a9129045a0fa4192866f02f219b447b470da22a0fa415d843720fe0aec21b843105da05e4192870d1bba3292386c23d0cfe19b433d866f1bc21b3c1408c690d8b09644c143e9857619b4362918507d210e46e98fe121cd0fa633683e91be91b5e6c08d928d8b0aec17681290d8a35c421b8d4f1af51b162178cfe8d7f33fc6b342bb85da05e44da82bb0d7e081c6a5866d127d1afe83982ba8b670abc1ae42bb82f2312c15d85b2813f034c04f42bb98961c3463f808700b226d417682bb1fce0d8c05686c70f7e1d4c36287bd0d7e05e43368c611b7a375c6da86cf087a1b5c62d4c61994e312e15d8fe71ad20aec7f38d6b18fe26d4176836302f2312c626d183234d312e7f3808705c60bf4657470d98fe021c02c89b505da0aec7f38363015a1b1c3df87030dc60ab43868c4b0882179c2bd8db3195636ea625c2ad00ca05e40438129064a05fc007824104b211046b785e70186)) (q (ReplayFast.packedGroup 6 0x36e426883f11b310fce0248fdc87e3360c0948c1d08d6349c113837b1b06349c33f866d0cf635ac13e8257117d0b960bc8cfa856b0aa42f3420780c2081a127c1b9095d081e023807e82f319b41278fe1049e023c0948179184e081c1bd8da2840f04a461384d308d6368a0bcc24f040e023c09485b3056a05e41728c2d1b520dee06a80610cde058c23583f300f50b9621a918d033e188c30b84d106f6313418981ab02b23fec04382e5019e0702172c66d103a090488980b305c90bae3d187750a3105e60478207049e0ad42d9866d0c46185c33783ed05d635ec19285b907e22b5c89e86a502f10bae12786230c2e1344687837b189a34fc17586a583560c4a1f6c12918263f9468742b59b1e0ad426883ed06f516ce8c6819f0252188c30b8c331b26358c6fa80d500ba4614268837b189a058c23582e3062634f40d581cf044e0724107852b0df61de43bb851489a734c46c4867f0cf619bc6ba827d064a34da1f6c1290cde305c06a816308d60fb41f9c01b008644d412843ed825242cc60b434f84fa431a175c08f040e093c15a834f049e10d41758207011e19b433783ed0de60c942dc817915ad0bae02e808f049e0ad4103918d033e021c1f88c5101920bac056434f825219fc336867b0cde30cc6bf91771bea11ac268827d1a7a095c4c142b58dee359a127cd05011e081c678824f19ee04a4605804300c2185c31086d9095d093e8c6819f010e33ac68990e7188a017406480ad0d921eb43a590e31a01090633f867b0cde42ac1274207840e1a9c12042078cf619fc0478207055219bc127825303ae0a1412080cf004244b2120c08f040e0aa430f8617048202fc4be42418cf619fc154866f049e094c0eb828500421994066912c840f36c40478129040e309c6ba83251a0a09040218ff31b4509066ba8d890cfe19ec337828118ca09644c34207811e19b41208fe10d4a1bdc1f884d3008616cc0bcc0430dee0c9406e866d1fc246340cf80870cfe19ec33784d11ab601740bc87bf0d8e1cb410380ad069e0ad46d4846b04fa261a1a7c061064a03743368fe1033e19bc554834f07de0fcc54f81570e1e01f2103c66d1fc210c46e94179810e1b8c381820702f1134e3368fe102521afc61643f1864a023c8c6819f010e19fc336867b0cde0a0436284d304b203244c187e9130a13441f88d5b015a074c38446c5825219b43378fe50d8a2ffa37bc32501ba19b47f081290cfe19ec3378621182e363c03084d106f6058c235827d1a3e260c12d8c550086027483a807d1fba41646438d851b1a122c56546a58cda3f848c6819f0252304c6b38d3f1af6017421984d106f61a940218ff28d4b04a460981630cda3f846bd80dd010e314406482e5815a1b2c3d18775038614ac28a424199d6023c220918d0cda19bc38385290482034c67783250e5e199437b873105ca1a9415b89028e6310c4680472f811e33c2352c66f15520fbc22b8a9e85cb074c192805d033e021c172424180ba067c043867f0cf619bc1408cef064a074c67886a5188a0964064898504820fc487e470d8d9602b2383c08f0cca1b3c86486f780860184311861706f6313418986d982b6446a367c67f0cf60a04677832519e24324352c66d0cde260c12c8c448b673fcc1bd42e585ca02b2269c67f0cf60a04336866f18aa31a426889831a360dec235c0471fe50dee311861706163132172c6c70f7e1c0c120820784aa431a047c6170c42023c10391a9198a143c0d584ac840f021c04780bf21d237041bd82071b6a35346de8db322860dd42c282e51962039c26985b91ad61a948b38d27007211aa269c6171a9a02fc6e08dbd1b66161430f85990cde1d0a172c1ab19f5081e0478207017e37046f490f70c2e187c2cc866d228205ec5e84207811e02fc6e086170c3e1664311820706260b940d785b309a633ac1748ca089a7134c6af910909a719b433784d28b67185c30f85990cda19bc6b18cc31bb60ba46fc858109a729240bd8a7e85cb41bc103c08f017e370405e86230c2e19bc0d581b905ca1b3c1f68253040e0c2c8648c4c88d7005434f87bf0e924382103c0d7040d023e337808f053a094c010914b07d7037c1b1c43f01850b9630b861f0b3204a43368c11186630947f291b8840f008400d90de82fb421c049408f8c3e185c337808f040e1b4c0cf8db51a9a35ac6de85b90b3236cc1f5858502fa2b8a103c2e519a60d8c10342e586c6367a047d0d3025216cc38686d30dee023c60e8d9905ca33ea1a8c045008643e2172c0d702c60702047c6230c2e0c4c3378325011e35541a88cb8811f188c30b831305ca0c9439780d7011e1cc4174846b22790fce268908905d2356a047c3250cda19bc3f98a4314960fc423585b907e6039c6b181d309a604bc36c87a30d461c1c00a8241005a023c12a809918e11cc66b185b922791cbe094866f182230148a98c328def1c3431186170b660c4c6b58d3f19520ba430f86171ae2166437b8a948e1b16cc30b862106c612ca2d9c5b30bd61b4c38686170c3e166437980d70cde1cbc6da8d4d1b6636f440d85850b721cc2397c32522820c9430b861f0b3219b433786cf0a521cbc2dc8ae32212357a397c6170c3e1664336866f1ac6376c6f88df907aa160456a8ae3156a0fbc2298ac28d9f0c943378cc10d9e37d2369cdf30da5) (q (ReplayFast.packedGroup 6 0xbae03182ea8bdb17bc2f6869497ff03042324bfb81b611942f6854097eb14ec0e34bcf86be0b3c80a4ae3854206ec1f54abd83762af23d6c1d104861eb40fb4ad788e2416256ac36f07852b0e1718212957b0abc7fc4ab58a1a1272558d00104052aa68878a7fa0121a8a525c0d3084e026a521c2e306bd26d6102898380520eea4bed017042124e610886fd0ea20f1a47bc1612165231601081fc864f0c9c7e748bfa002081240ed08b0df5206e30587148ffb011c85947f384aa0262214c09b0852071a3f4c0ed028509fe0ce80e7221d09ee13f869104f51f3e02680cf04f202623e6d0050ad50276069842501391f2e06e81c28f930a240e890ff04851f1e33b873f06cd1f1628581c68f870e041bf862a8f7f01b43ded08d0ded1ed6157835e8f5b1bc438247a981aa05743d3c045216514b638487630a591e9637c9009025d1e8e07687a182aa04523cec0d301311e6632783128623193c185430986121874188479781ce04ba0bec08502f91b3602e86cc8f2b022c89147938516379234ec05f0d391e36044915e8f17022c6eb451b8876146a3c3c43321c11e0e31b90108f03014480c477b8cde40923bcc0850f491dde33590428eeb01440fe407180b201c2036c05900d901ce02c807280df0164037407580b201d22dfc6670b7d170633385c08b7b199c2de45bb8cce16ea2b4c6310ad115ae318856a841f01741074093810a024a121c089048505fe043817e878f017c1e343c580be0f121fbc08b07ed0f0e02f83c28797017c1e543c980be0f2210ac05d0429084602e821084270174109412f80b604ba095c05b025504b602d812c824f016c09343f581160fd216fc63505bd0b7631a82dc85c318d417044958c661252249c63309251246319849085b718d416d4245811209121fcc08b07f1195e317865689af19a426b44d58cd21352196c66b06590cae335832a8cb718bc32d448f8c66123a2b6c6310ad9159631885648acf18c42b347698c6e3ff21b6c06306d90d460ac83508e4b1ed439246df8f6a1b7a3b3c7b50f151c1e3e287068eab1f143aa46e98f8a1ba2378c7ad0de10de63de83788e831ef43d0473f8e821cfa38fc7410e3d1bbe3a086ee8ec71e0c3c0475b8f061d8a3acc7830eb11bb63c186ec8eaf1e9c3ce47538f4e1e4a3a5c7a70ead1d1e3d3878c8c171f3c30547358f9e1e62237c73508dd1d1639a87968e871cd43bd47338e6a1da2398c7790f291cbe3d187748e5b1e8c3b3469f8f7e1a7a387c7bf0e8919de3e686768e131f2c33b47078f8619da381c7c90ced1aa63e386768c171ea4305446f8eb611ba00ac6a900291a8e35180148d3f1a7c00a46fb80ba34b237bc0e700b642e2379c0cd008642ca371c06522a11b6631a913a8daf191c82b46d380a240722b9c6390ae50876032821c844b0194112422180ca088210fc065043d088e0328222867b19bc19e449d8c761272273c66d09cd13a633684e889d719b427544e58cda13920a1c063028501f6030807c8107018404145718c7215c22bcc6390af115d631c85748aef18e42bb44a38c76128a24fc63b093d126e31d849a894318ec250407f80c201fa330c6370cc1197e31b865e868719bc1a1433f8cde0cfa19dc66f067501ee1f3807a8d9f191482446cb808e3fa2364c0651f7504a60948c2a8d8f04a461346c58252309235fc12918411a9e0948c168d4b04a460e465d825230c230bc063035605640a1460f8356018c0a890928b67032c84b44298852150228cc5db04f9134e03181ab02ae1b5a1f8c04300c61b621bdc19f00ba0ba48b0434f8a5211e427541e78ef21cca0bccf5505d23b7a03dc02d22ba00b43378359005a188c30b834f20e20c3c1bd80d703ce05e400d813b00f5079e1bd802d0c2e188c1a7830f03ce428c06b83f083cf035c01686170c460c3c83890c701ae010c311861f0c4209d488d807f03ce04cc015809b07320e1a1f8d07106da43e21f6c047203d0db6022836c86f7023c1a7c02d21460a84337835d016e02c41a7866f005a0a841ae80b1016e0fb41bd804300fe115404d437b8cde00b4150835d01620b04851837a87db00b48518664869f45bc0bc801b0cca0d3c03d437b8cfe19ec1418047203e0d3e0b090f88577009c1df41798cde4472047c129183500b601690790c2e188483e81b5095900b6047817919b6336402f8431057633146668cd319a204a460380d51fce332c14990d300ca058c235807b198e006401680430092095c1a88c4119ae327c064840d034605f215dc179011e3f9c2f586d282f30aec6cc82bb011e05e40948c1d01aa01940b1807b008a010c8b28c8c857705e41a7837b1ff6188c30b830d189a44bc15d437b8c1e185c33c81630cba0c821a8c06503560bf40a1434f82f2023c7f3866d1fc20fb2175c1ab01850b9601483be82f333ec682808f02f219941a882e50cca0d4406c8fe70cfe183c30f867b1fc615c41a781d504050b967f386cf087e019406c866d0c2e188403f807b08ba14a4127c139095d05e60bc808f053e019430b8621049e0faa0bcc17919f502b605682eb0d9505e6682808f1a123f9c0bc84d1189a0bf483741799b5213446878d68811f0b940bc808f199233446668129180e19fc33d846b06f6331c665827d044e095c46542e5998a05e6047866d02f236d41728fe11a9a) (ReplayFast.packedGroup 6 0x83c30581230f5e19543ee4f038c9642f21fac3cd017602bc1e983d71f523edc232840908360fd47da4ecd9d9a3e2c87e90ff07c23c0c79650ffa0923ec426084c30fba057c79750fd87ae0f647668f8b1e663c0e0af8f029d9b165c763c3d907ae3b32762c71705c10fd61ba8431017602dc2bd8529099e0fd41e545979d8e0f8476245938b2e18642c950f98a1a33a27c5cf8b07c20f5c7c74f8b9f160f647cc47f38fe60ae2777ceef03223a2a1e0c63907813ab60318ed3028e3ab239ac4710a1a1cd287bc64b213943ce0af8ce8a1d3008c00b85d30ba20eea1fad1b507e9439e00f80170229312e05b8c4aa1cb1ec4871c71705b5386e0f986d89bfb37f40c88e1aa1c3174c2004c698026001463450df8ba215c2869c03500de04961ca870f0d69048e09281232149433e35990a7078531461b78c50a19b018c257481b90360b6a864cfe305b5431e8ce82b8a18b02ec05b8063216214a2824c6472091430632390bd80c642e623884aea16311e425750ad80c642ac0308e26a1573aac0a38ed08f4b1e9410a4f03816e02bc0e44e49844e3922719d0350efd38961178e329c47388c1178e248fd708c411c8f028fab1fac3ea47658eca4512854c22d04523cf2850c5d90af142760328ff89be71a346f95099a166006c10e509785161b3234ec69d0421424e167908f868a0cf2846c36f079e0f0a845c1cf21130a641084f158086033403e4f099e2a08b4784508786fa0ffa841c1e104394206268817ea0ff069c14d83528f2f06743cb507d88f60e14315507b8036045283cc291042941de0d1812ea0eb141c1fd8c44a0e7033403f45bb8e061d5c2dd476f8eae1dba445d073020a0434445507390b2041c50c507188ae0eea3eac7d9021a1f523f5c107020a1faa837c7b10f121592835c47120bf193c315505d808a020282bc38f208715242b24df58bf617f46fa502b835a35aa684c38f1a1140962a685709a3715cc2b880551a35407e2e780910e061d2c20c501d8c9e12a280cc39d075a00aa15dc0190575405e02780a09f7318d47dc50119c7a3d441e98f529ffb3d247aa85b91eb93fe62a685949fd718bc26084fb194d3a5612f8e949fd31d6c2474fe785ba1c7c3dd86589fcb159c7f1c7470e353f76162810505b93f2e16282dc9f77192c2574fb9a0061b6276fc5490acd333627b862f096e1c24354875b199937e623484909beb124416e87658e3e1d926f9cc61050537c638187470ac937be3ab85bc9bd315343154cb9997216f26f2c66b0e0d374e38f8dd29bc30b1c8204ddd88f213aa6edc02f00de458c3bc42f18c820b341a582f08d5f1abc2484cd199a21aa26ebcd13091d374e3dd86569b9f06447464dc99d7e3bd40c88e9c9b7b0a940ee821e9b770f7c11b8561122136e614f8db083c7078c0f2862a9b6b18ac0f290149b63075410f43f988620dd41e591b507f136be21a83750b0a0f2a6d4c5850791368e045843306f1367e0a5812c9b2706cc19b81869b23036c6c7c1ad0185363606d81af01851ff606a87fc9b13011c03e4d878b423ee47b185851f6136167e586569b07018c2584d818a9215aa6bec31f0c8e06b46be4d7f9cfe052c7334d7d83921a6418b4d7b8d3235e63238317862e197a176c2ed079135d6028811a9ae31d8c3844d6f8b72177a6b5c2a7018535a61ee8d67891613226b1c0e301ce39a26afc3710d3e1ad26adc73906cd356602d90989aab09640e991569aa701540154d4f8aa619343154d4d887215f41e246c18d82024a6a5d0350e75350e04d82809a7f0a841b04d3d8a8e159a69bc5090d2934c6284849a823f03bc0c34119823e006408c4d2d88e64162693c2a706bd0f062e88694876f0edc00e83c09a3f1a5c34a4d1b86fa0ee268bc2c50e3e0b6a689c75b0e11343e28284730939327e2e28c9e9a131d743c485650c0a123a682c47309411cd61d784a08b7f1f0439a85be9a03193c2594cff8c9e0c3267dc3a919e311c424f4cef8e061d5c2e0437f8c4a15cc2b8805506fe0ee2675c50919d311c424e4ce5875e15da671c64f02760c32670c50f09cd337e376870899b70e2424d4cd98c9e04ec2564cd7875240aa669c551005533463af8490999b1ecc24885fb0cb1332e2a8854f0055332623984e4998f11e42734cc5857a4442661c3450d2932462788c909983456c1b34cbd821a065a65cc7570e0532de88586e6996319dc2fb8658995f1f04163910b065932ae8a6865499530b1c1964c9f8116022464f4ca7a29a1962652c43f1943118c0614c9f8a921702648c46909ad323615383372271321e02e874f21d64214876800b042131fe00c81fc98eb141c2754c71809e026a636c05104052fd606e8bf498d30f14176c2ed00e131960d780dd06c51e1e02d8787201604ba630c6390405316e01a80cb04720f7c0384c558192103401d817c98a300d41e983c505da01ba626c0430135312e00f8188988b1494620c47909c930f60d880f5030d137e26f8fc69867068c1748126986311e4281851d09c930b607781a9030d1f2612b87c89857155c3154c27817a07021bdc2e906f64244107417982f23dfa612c7c307713086238849a983b409c1014c1b839e467c845820e982f018c0db80c298270a841604c118a7607223d1c0510f45302e0dc814291ef011447b4c0789de1aa2602c15b07d9))))) (q (q (q (ReplayFast.packedGroup 6 0x12c5254eeb8b0a1a72773c60509ad3b96273862920293b4e22382a901853ab630e833a9d1704041704e5d83aa087272bc2cf0615394e80e860e9c7f11cc6984e1d8b3e07c42e68d3c9c2f009400c82029c2b0cf41a18345206138460ea82209c13189c2ca4c6986de0f1a34ecc690d3937fe2238dfd837614a26fcc1d320f137b6028811c9b9f0e446c04da39b9e3bc26c3c509093935c6326854d0b1d35564ff810d167d31360668c4c989701140768153022d30ce23984e697f706d408f48c589ea414a412c62b0f86208e2aa802a9023077481748058062032c03647f3803a04523f6c64b0b1d1f860db835e8de318fc2a3906f0cad16ce1628fce8847151c2cd86570f621e243d586710ac901a62c2908880af018c211805700d216cc1eb83d91dd516ce0318061020238641e78e150b66360c03180610a7638420fbc6c30de207da3efc4f108d2123a3eec77d0a691f6e0808cea8fa735c429a47d189c2062229ec60d09650fd60fe857683971f9408687e080d3108c0e581470202018c030806902ce1f7a034c53d00d2072c21181470202018c03090490fba3fbc0b3406980ae1f6c72084230202072c1e683d70fa623143e886510c5e0f640328ded1ec63ed4218837507ea208c6c3863f0bd619547bd87bb00d21cfc40281a306cd1f6e02b81cb07ae0f6432d87c58f721d8c2cbc4fb0a6902ee03184b1017602dc2cb45b3879a02ec05b80630046005c25885b30772165e68785288397108c0e580570202165c29e83cd017602bc23285b3a1f2412440884b5097620922cbc1490202018c030816709621f6c28e85970f8a312c2d947db8fb6412426087dc8b6701846fe459787aa38220e5c0611c5a02bc29e81ca86a70dac29a87630e790c8e071910e833b0694887405786460674211835300ae3ddc1f08f7880af165c1918423033a1fb40a380cb02020f3405b806500ae23145fd83e11ec23eb414585b30d662fd43f98fb297f7051c06580b700ca015c7af8fab051616cc3598bf50fe63eba462c023002e203e20d8fdb1a1e0ee23f9c1a51b451fb60318ee507c23b9a3e2c0af002e466a2cbc597033914f629d8d8286a71f1429e83528f8b0f34874859686a701843628101079a02ec0578023002e1f142cb846517f60ee41dd853f093a18942b9827306a51f1605b80af08ae071a29ec3cd0d8e14f2380c3df1b7d0c8e0ce84230e023c441918df90f8a3cba191ce8b018e018c76980651e0e04047568031017202dc057801f1dde061c19187f31e46068c14b919104523bfc160825504d21fb478547f3803e02dc0c38323017202bc6c98f0b22fa1fb60328f0703a60a4406391570e0a1adc03682311e5d1c0621180631da6038c0328f070202067475680b7003e16cc14586b30e02432c6198f230fda3a2c7778d93030e3c2c1918d548fdb108c0ce81011d5a019478385b30d761c4c145822d019602bc00b87f28f8b0f7c2128f268a7b36fc1ef8dd48043005c0108c611a550d4e00b88c4833b108c0308e5d00c2018c70b83cd016e02bc01180170292203c241848b1cae0ee47d187c50fda018461186c5033a1a547f7853d1b05067603080631c2e038c0328e3f016e007c0ce910f0db6079c6ff8e1d030e3ccc1918e53052e0ba41a94dff80c2008c00b83b9032210946ff480f80c2040405b801f1f16203c0c48e1c901f01840808f8b1f1a37fc61186c5015e005c04d80991f46109c2ed8063096243e4407817b0ff60d1434a853d1fdd3e8e0308e2a9f1b018462581911c393e2e0318d0f0962147482488119022130440b4f33816e007c799419d80c2018c70b80b7003e068c0ce8e531c3a3cce19781869d9b18942504ec78a1a128a72fc0650c9616526acc64b0965024e12f80928e871edc32d420d8a2a03a63a186dc80d30a2c11680cb07b2015c6ac90ed028a01a487580e90796003c10690d69cb71c7c1704e498c3a12ca211c4231c83143c6c14e0d8cae381682882dc9ab3032c116828b06f23564359800300d9165e2cb8fa307c23e9a2cbc3dd07be3ec2299c1d30d99108e2cb85331c0a108c1eb8e0d07b23cca706c53b1c1a3e5a707c5cd03ea0b847f1856c8847165c2998e05084614ec7078f2c9c670a4486a4e0f9c0a0f842998597084614ec7974c1b8452306a211c69b079a3ebc7c683dd1f4a108c2a18e0d82be439a702c5331b0614ec0308e051c1a0f547154e0d8a7601847174e0980c2397c1e78e5a9c0b14ec0308e2c9bf302bc00b809a904311c469846c78046005c31d86390779108e0118017084612641dc407b80f61b1a3fac4f11bf11fb60118017077a175c1dc47d387b20f4c7d4477f8a1a308236fc5fd05b914ce29988268d3f1ec438b8fca8b2f1a7c03085971c111a7e763904900c201947028e0d0a661a7c36f88251c1e16042d3882321ee208236fc06300c214ec0b3469f8d3e1b7c3ed84c710491b7e030853b1c051a7e0308e0a8a6701842958ecd0d3e382c29585328d3f14ac82480bb016e018c26084b5102e12c429485331a1d161e2a485c50acd14ce76690490a66130425a8817217a1fb432784fb0fea14c47198fca8a670184299877f0f661b7c0a785871c9a057c71645878fa63f0c3ee45838a9a15ca091c6250c3212ba075ce491c8103a6145805722d6452484b869f210a161c2c180e901d6) (ReplayFast.packedGroup 6 0x19da8bbc4450185270e4e185cd0b9626924e1c9c30b9e2e228bac5c90b8e26827d9cfb3049909963858264a2e318cc4b48a31141e173c1c8916f81221c243ac841687eb0e141be83f4a2d312dc87e441d883a13ec8b7916908ae2eb28b7c4ff08392da627f84fb0a022da28b5c04d013545a620e916589fe45928b3c50116dd45962808b72a03b1e3c3c8871f0eb6458c16f4f79856209f2756c4b70b7d138e2e385c5141510761a281bd083a45942718345203a3de4254835f1d59459605980c1057a1004140801d0135138e31484e30681458e3048492a2c3171c2e28b7ca2bf171c2e28b8aa2bb04346fa8ec4883b10740de901ea2b705c4663501f887a407c2005157890206142735111887a1002702c08d050928762cd86568c0b1c7438f875b0cee180424944db8b961bc220ec23d037a0f9c20e847909b618147e78bbe8c0b18d45b58bb1143a3e345d744db88f21074123823d07ce18147e784a90962407430e860d0c8e1f8484784db19861a6c70250d59f46124a302c479083a091c11e81bd07ce181425484b1203a187430686470c961f8484784db19861a6c86a911117d212dc5ec51118c6a199c50e85c7021a2f946668bd6a1ab2e2c25b8b7c8c0b4404888860521fa2fa2302c6350cce171c67787090c0a1d6c86a5111971643f608685be945f18d46534a1d8b8e43f22dfcdf5222110761f381bd047a28743198a3b083a455c7d385dd0a8a152c3f68a2e883b10742df5157883a33ba86ac10d092110762e38fcf141506f620e90d50c7206f48ab4bcf83122f3a8aac5c50e0d3de68ae8f78a1ab455486a80bf080e0e0c1a281bd22b645760d981b71c9240528adc345017e101c1c18f7986760cfc30e8f78a1ab0d140de915521aa0cfc80a82d5059e0d7c06082bd080e422413e50d5868a06f48aa8189004e0b5c203833b018243528abc3450cde455a8aac1bd0a0e0d14772818309c6455403180b922b60cec680835ea2b70d142838ee500c6138c7245157883e17b41405155837a0fec28383451dca060c662841f0501454e33385490b8a45468028566a1cb0b1487245bb8cce15242e285baa29b15348a5c64b0c55330e3378cc29ca7394c2584a47a28a0b741628a46929316b42d08948a2931434238841b09353b167628658a26b143489a51438896101a8a0c0bf06bd44fe24d837d005603bc24e513d81de045289dc62f0c6228ca616cc2d0a8544e61a59072a26b0ebc24d513381b201fa7d4c2b106d517d625486250fd907961908d20837b3ea40de81e50be93e3632584a89dcf19ac6f0c6351bc1079631a823d07ce07947c68fa7176a07947c683e7047a18d47d38bcd07ce08f431a8fa71dce2b827c6cbbf17a608f41f38ae91dcf05ec648872b19511dbe3ad878e8beb06f47d481e51f1917ce77385f30bea17043b784d69dcf1f04677876b1dcd44c60bd8ef483cb079412980c1225f101c80fc38506fa15c20f2c1e503ae15ca7c6c23d07ce407c7c64fb3853a3eca894c47d0055448e09d84b0a23b12dc25d8b50a237189430c84a8a2330e9c8125115871215c2889c1b101ea0622888c6591f4b1ec438b875d1f4944363b18534a213439432d47198e323f2a36fc7070d521ec481a86df0cad41f6222907d080d344e6898492a203191c25450ff8c8a163a87ec54b19dd06f622581bc9d8b3b143d850f780560b5c873c47d0c5543561af909788fa04fc680453d80aa080a0decfa9212e06f420e853c9fab3f2c7d8cd4b06d514f620382bf07060d14123866f0bda18548478c170a7906f67d4840706fa0e142b882491f52101c00e820307ce3ea420380230706009c00e811d212e19bc1a290e7050a091c04a80c3068a0a1404a81bd205606ac724908e837b08f487b81bd06ae0c647ea86351f6243545df4fd5a0a608f47ea50f7836e423c874c61d0951439e20e8d1ea12f3ea4203802707060d1433781890362425c20e853d0bd943567d38bb4a1330dac8ad8656a12f3ea4203837d070a09241a2841f050a15c484484069a3f18dc68f5089803a080a816d02d0a693ea62838fa9198d420638f82dca0f312dc839469f8d3e3f02702cbf317be2a6425b82c5021a38147e0507399823f02837c3b320d707ec2bb5057a06a0b72829c62f0c66287a828c1a9038140c60d480c29f87043416e4cef8cce33ba7d4cfa91f8540be25a84b716b53ea627183fb08b63ea403184aaa03f18cc7eaca3b1f4e28d250eca19143a3f3e3188fa69f8730f427184aa9f670aa42f84fb1821a3aaa7d7c0ef02393eae0eb82029f53091c0c180c29b270a9c6c981b3003e030a7c6ca19143a27943188f8c9f4f199c7c6c5c51f193e962488fa38c120b72657c66b195d3e362a48cee9f17453432d49e58cd6199c4f24f7b8352071a2dfc6670b7d3de60d884b29eef0c646d24f63896a12dc5014f618cce28ea784c501203d1bc62cd86f09be71a246f947eb8fd63c227afc47919b11e1e0d2878686f70a5c1bd4e158c4e3852799c0db038d373e2e28dce812700e40494f23853e4262788c1a121013c2e2e290569e0f18ec8354da9887236a26c8c2a11b211e36149878c8f1710c43c5451b834e146a3e8c1b50fa102ee67580ba9b0317146c047b583761ed277fc0d301352fd60d78bf48ef3031c3bc4eef8c5e3f52021c04320e5137e0da84de9497)) (q (ReplayFast.packedGroup 6 0x741c1811d040a37a422a88b903ea262464082df1d6a0e3c16182c50afa298c6a78b609173043427f88b89bd318cc33385c50d521d9c8a98f0b03ea11544cd44e397da10f4271840692cf0da427f8991021a334c0de89671bd20fd48a149678cce18cc4b34de988ae375e27f918699a70da450e4a31820e21724c8c4ff06d2264450e81bd0cce13fc31983e713e61aa43b38307146a16ec2ee843d08ae115420383851c3a43fc88049918cce13fc31983691322171450e86a90ece46045184bcf8c3a189c2c74a3188aa281250ec43d080510760c4841c932313fc1b48991037a28d4183c3f5060d27ce2e4896c932310141be83850ae228d23e9c5c7142510765e7833e86d310745df87d3083a0da433386350ba6170c1f3899116e614048bd49918baa26c23e9c41d1441190e06b8f22883b0da41f3841d0ba617442ea85c317d6190c4e68b95021a13fc50e464389fe3d848b8441d8fa6107432183690b862642398c7310e9d2646048810d09fa199c31987090dda06623e9c41d0c860da42e985d10baa1f4a4c4c10d09fe40746c047d3821a13fc8c2464386d2107432187d30baa170c27e86670c661c0c3a38dcf113307cc46547d38ba617544d446438ba217544e3441d883a0da42ea896c8b83164c2aa86e2883b0f9c1b485d30ba2199c5098a3509fa45f220ac2c50c86182a1b4c41508ae10543e9889906d22c4c20a8369083a11541f385c11311262e2bc85730766334a2e0c635177e26c45d68bc1168e199c2e484fb098219dc38186a91fd61cfc38f87570f6617e41b585c104ae3ef24c4c36914411f4e20a845706d2105420e87d292f713ec58548e19fc60b823e9ca21177e26c45da8bad0c6a199c2e281f509f6454c38187471b0211545a383db0fa5226634b903b0c32106c2b84369882a115c1b4889920922cba44cc899083a1054283836908aa0f9c08684ff0c6625ec5ef89c10cce172433b871f1f962a2c16788e092f725ec4c484b520922d924c4c10d131241245f9498989fe18cc33385c90cee1c24377875b03264634248497ba092273a44cc41d082a11547b084ff0c6625b45168a3b140a17247d34369883a25ec0868369165a2644590866711310da627f8369082a10741f3897b021a45a42df84bb17be27045aa88e1074e189c2b8497b92f628ec2e486331ec213fc51684b70fa525ee20e896c92df193c6f448b78c66375a367d0e51f81123632c87b10f121c5c6c0848d05c10da620a841d06d21b3c5f589cd03ea173408682e1021a13fc3198605071e11545b146cf8cce107420a8369021a13fc31986cf116e25bc2e286a9206a460c0868fcb12f525be45b8667021a13fc31989c70b921aa481a8fcb152122de333810d09fe18cc1f3896f0b8a1aa481a87671316460c22a88b7131216ac785498b8cce18cc27f85c50d521d7c81a82cf021a238445cc45505c20b740f9860911720e3c249496f8cce043427f863312de262c2e486a9206a241c0f782e092df0b3c1f3904d11c3199c31984ff0b9219dc37786a9206a043417082dd0c0e33bc11e825b04ae32f47eb817106920d0a367c667083a10541b4810d09fe18cc36788e10b8a1aa481a87671f9646048c1845512dd238622b88e08d9f107420a83690cce043427f86330d9e259e2e286a9206a1ecc3af82e105ba18242fe84930ac2195a367c41d082a0da422b86ce91c3199c08684ff0c6616fc25b8a8313763f2c2e490029133172466646cf821a13fc8b485bf097e3d7c44c43699ec20da44b48a310b9a13fc31986770e7e27cc89b88e086d33d841f3836912ce45e48c985c509fe18cc8ca86a90ece3b9436789f49dcb1154772519589fe171431986a90ece11548c089eaa3270f9c4f89179a2f228d28c8c62906853b9651c8a050b3a3c2a4b3cf610d361a5c27f8633146a171435487b3147a28b425b8fc113b90da67b084ff06d2259c4f885c50c661aa43b384551dca27ac2d588d0a303169c785496787ce259c8bcc5c509fe18cc2dd86770bba1cfc7d485f0a20313fc3198a0314563e9e25a87d29dcb115431991531e163b940f888d29dcb11544af4e1d92da28e470e88e492cf13fc31989670b9219dc39f913711b90da67b089f709fe18cc1f38a350b8a3e9c33b823d0e7e1bbc77281710d0e0b3c11e833b069213fc4b6819504b20da250ec0912321286631f8a1c882b459420a44e38706440220ac4e3177e10748c084e3083a0f9c50c8635082928668ba866712c6281c50c80910c6245e220ac66722ea1c243ac8b731362024420a518f858a0b6a8bec3910b8e18cc38486a91f4e1d643b3841704b6373a271c41d23021074271918f22f9464631981f50722181420b82df0e96180c381518f938627345ca810d0c662fac0fa83910c0a0b8272dce5b0ced45f61f38f61230245c2271c41d2302138a772c6850d0e3b92271c4e3083a45f28c6c46702e2139a8bed17d0c66199c8ba86770dde04348c591858c66199c8ba86770e3e46128bed17507ce26a44e3863322f9462e0488198a30f45a45ed5185971a460e0fa82e0a2eb17148ba44e3883a138c8c0d11107eb00a400e83f4a2ff17242e38960a2fb0e4433387090eb2104a271c41d09c6199c1f3917d09c6199c31987090eb2284c1c88412a2fb18cc1f38a0b12ce45ee04891798e121d6420a4d179a2e) (q (ReplayFast.packedGroup 6 0x12ec25b8b54a4530d2c4374e479e9642a4723522785b21f0a912c1411a01488e07880f30c553c8e7918f4b0462391a910c47b070d291616382c51489487e291814109653d8e7b186569e4708bc11c8e3c9c3b3874791521d802e008c03083bf07c9211e90e84bb097e211a90ec995098e212a2b5c6410ad5486e3258590981712bc60584a8a433284c2798a26a42f02cc058835e99431144650521585420d7a909c64d0b2148463338bbea41f0e24378445987220e3c59c444988b211240615203858a469c24e445f8cce13cc22f51a78202410266dd1a70acd208e325862b0aa6208a41cc4bf107126d61cf84a0903701544da47438e86159a2b5c1f50b9a18c440d846703ea0b1416d871b0e8e336c2b547678ece40d417082db0202181c90184a0a41b015445f520b86921f1a904c47918e9272e2e685c513951d0e3a38742928716a447448e18b3616a44a1448d891a121c24488e0a3e747cc38a481b858a206a903c91d09e624d244cc1f51131481616b9020913322644b65203871215aa900c5d31a3d45d62a485bc9b6b19bc6da9020883b199c20e50c9896a0e3c3ef49b78cd2199c4db4edfa1923b7a5e4c6690cce2f226f7c7030a9237ba6a5c3671a960b723b7c4930ede410a8a9d18f03de252a209c3ef08251e3e25a878e938745d44e150058c62454a6e7c6670c6640146e751ff8096046a841c2ad210547f62b8805503f926263338988a3f7130c5a251f9817e11928fbc443080547d623d862aa3e71dac26a51f183de24fa330d0190ae10c5618a8660a3df0be419d4d27a02a349c19e51ed89f213dc50351eb896e14b28f4c66717e5479e2218400a3cb1fb48f1c2ad0439478616290408f83075c3e0517f8a9a15d2507c5d10b051d862e88572891f11a41f784b50716123c209874b0ec126764ce85cf0b8e26b24cecb6f0b9226724b4d17f141e25a28efc13b0f31477600d8029077125be31c896ea373199c8dc51db99621c7c16d86030bfa329a4cfd1db0b8e17244cf51db9702173c4de4b5396a622728ecc4b7097612fc43b4b9f8cd2199c5cf4b53897212f45a951d7975a13045a351d5975a131444951d3951212d453051d1858a19041774bc58c1e12aa278c4f709e22f12577caef16153d8e31f8a3894573d8c5018a2b096a287a7b1d1d11ec613044fd51d193fa12ec50b4aef89822bba8e7ca710976296a44ec89d10f612d444851cda38e0cea277c4ef1741472e320863f15292896334866714493e2e3178f8a941f173c50751c9867a471e16a82d70055471614b8c1aa08318d482051c38cd2199c58b4cb18f7632c28a1d14308591f0614e824c88bf1f043b5845ea3830df420051bf8c7219bc16a85510c5526a68df85c70b9226a28dfc9cd0b9e2e527d1cfa309a946f61568594a233175c88c51bba00207f28dcc66917a546d60f7918ea35b1c1c8d5c73906d52096337802b05aa20928d4c37d080928be51785f70c063f9a871cfcd0f62181c87151a78bfa43228d1c3490d5946860808ce8a33f1754661519d8c6a1bac37790350cee180c16e519b8ba215e28cbc4fb03250b7e2e682dea2f719bc8bd519583ea07cc4605193853e17c25bccb7909e613bc5c14b79978a13e45bc42df83ea0b7a8c6c64d0aaa18aa8c3c50d093546160fa81f31191460e27d84f5178901ae035814ea0434054810833ca28303048a04a2389f613d45114a2f8c5e28ba8c0c2c51fcd400e3178ca6920b169c4824feba0063fac50e4cab8c5e32aa8bec4f509f62f1a8bdc2cf1e0d45e628284730936343c8b8c37d00a60eea82bc1011f9528be51786a90bfa415a89fc4730a0a126a880c5d1204943fe0f48572972318fc5c850e58aa207e42b9504d83de2502470c8e11b01400e0de84730a0a139c7f59002a03b192c4125003887a10040148023003a44fa7f5d14903793fa6167835506753ef628084fb1705345e27d8d169f4f04046874f5f86d23f2a772c4fb0a022bfa68bc50116f9334e27d850117092e6627d8501141119162808a0a8b77141423983f580aa0144250436982021272183c5d107e90b7e31a8d16837b0b7c5df836919a6174c0de83071dca06f466985bb05be0da421e840700520e0c1c28b991ebe191487f85950bca08727afc4550c6a2e8c5da89b117762d1c0fa84f50b3a454a0deccd30ba616ec34b8637037a330a791cba309e62dca785c5c70b8a2daa5ccc6370cde0b3c324862a92cf13d427d8b988d5b1ab432b45bb86d216ec2e8843d225d16ee1b4896705be3b941b48f230b762f022fac2cf068516ee5d183e71e1613d431a85bb0bba192c2fa4d858b8a36148214f2385be2ed2785c63517462eec2e286670c7e166c32b87b10e0e13bc5d64ee585be288275ac5cd0e0d1e3e1c790431fd21e3a20ed00520850b7e1b482df0d2217542e9841c999b0434666441d8806030405f8405004e00a4126841c91731c7c45c41bd89da06f270ec4f109fa2dea6f4c055077937362e385c5171926462d189349313172438448b98bfa0b6a16fc36911720c1c16f4967887a373216fc2df09fe0da445c8a3b021a18cc5e98beb139a19a40fa85cd1cb522e627f8369037a2872271c191082d0b7e27f8cd3037a0da4183896709fe334c0de899106d2138c086866709fe18cc33783e70b8a16ec35490350ebe112c2038029004e) (ReplayFast.packedGroup 6 0x24ac49885a70b36243c496930f895e163c25481b9088e179423080c2a56b00fc95a530d8c9a0c4a7bcc34b06520d9411e8f78a61713fc82045b38cce15242d944dd8cd63f5a1c1c38309ba101a984cc75260f2fec272530583ea336a8ded1bd0b1d260e00d89828143012c05052f3a5e633a2948c1f319b549ce2ec90629e9b17642b94f3fa52200aa79cc1b524e538e628384e481d73ce40758e389e733ce411682291e7d3ce679c82331e994c0e02c80cb05121c32980c1d518d94bfe238864f25fb04ec25752fb8d1e1a4c14052f9a39e0df401647a188e233a43d0849aa5ef11c466c52f599d61424979c05309353bb67768e88a5e3175c2bc529d81de03cc2734f7d85524a7214bcf7d0b023d3a109c29704253bae21c8eea824b00d41b8840d024a4bbe06380709e973d2c7a18f75044e3d6a7a5d2ef046a08ac7a552ef9e7a08bc79b52ed81ba150a975c63309fe1c1a776c1911dd94ba64a688e303ea2322973c1ef03e228ca0fbc1f713ae07bc4ba41f783e607c44ad4093808e46ea01cc03904be07dc04952e180664b82972c03300dd088e111821f05fe07823d0c0ed00a61e82971c4cf03114b86119806ca5bf1ae439684c8a5bb00bc03751c1887a470296dc091109d4b6600c92d886570b3419542058ade081296cc0270775489e0148027244d4b5e023820303fa4b562ec85709fbf06e47ef52d383ba0a9410e50e39cba011c05990b2a037011480d411b808a046a845cbd7175e12dc5f24e498afe422c37e87450b5d1b3600680130d9915d696584eb09ce15d41be91e685e7016c02e82f294ff0bcc724805b14fd147e28f843d09c9336e87185f919b5438e8718656a5a3043427f85bea18f032c8638070a59f1b644bf49a3934622ea102c0550409268e82489a70b4616a42d689a31342264c893c64b0a9a440450783ad224e165234cc6990ed14b362a98594a597189427384eb070a479a724c2ef05e6068c88749ab8c523922426c9ab109a12dc42549bf935e26fc25c884e9357131425f89aaa59311f425752c789ea1c1a395c05524b9135639584d49bdf18c46f752c580c6472407a802a9f1f16142bf8f8ea587457c5f48b938b962e4a351cc65095101061b880410d454b060f08220a57f069419152bd886e423295dc6d50da2043a95cc43106ea0f0a3e8c0f50fa14ade0d2812ea56b0dbc1e7848b07250ffe069843d083e026c00e83fea55b4ab439c4c338a0a30ca720c0cb00e11f6627b8eac8177191c7f788271c8220bc26284b7003e005c32792b5022a02ec3ec52b580c6018418c816c9c833904824882ea5630c647c04e419c824ac2959c4f90e0d4ac6413863d0cb21ee43b1852ea55b1ca495652af821a3f2a956c2c706553f9e2628fe6a5570ea486f52a98a0a1392357c6af0ca94a9e2e892a5875240928bac5c522e9259e27f8966a0df176c83750438b8a410a672c5d719c9024e0648092a1f7140c87d50e58bb2439289dc635227516ce31a85b28853034c21447278c5e1c9a211c63108454a8e01e83d506de158424583969f633ec48a24eb58c623ad2950c4f30d514a7e0869144a53b0374896503f918a40de81b91449983330432b4fe7820a3f9a248c4f508d2041c248903f1189447688e8b4309822ea294dcebf1c9a051c77052998092020294bc13f02454a5609f84aea52704fc1875291a4764902947c13b19b218a467f528d8bc61fb2945c2ad0be14a2630d861d01fd4a1e2a783a30ae14a162bc85730a9e0ee2941d0a300594a063138619061916362c6862a94ef19342ca4a5794ae29da93fc405005949369268b2ea4fb094c5ffc0b317fd100e201802ca4f715443b05279826a03fa93bc2cf195d47d632791f4a347468c8ef50fb8a3a331a855d0ab1c4d4076238901c8d4f43ec35352758cd6199c57450e78cd219ac56d4ac58b9e17245624f658b9e17245814f3b8c96439a74acf651d2a3cea939c1bb067949c634385f0a4cf19b4933526f89ee14d2936c30b23be0c82935c34b13b949a62d685a112a5499e91d905f88f2417a932c307080147e605891f8a4c748cc91e526180aa15c28fec62703b247f20d8c1b101ea050a63fc02518fd497e8148570a4bb0df4015448f97822f845f98b65172e123c5ea525b854e094a8e7d1990059295e8e784c114ad49660dc8166a0a718d48295257a18a360a92ac13b195e33fc929c2ab043d494615785e6a49f0c4c18c524d95d60d2c54d509da3ce13aa530c61d213a471a52bca5714b612dc530523da47a17c2925c64f1a4d4926326923b0c55491e50286cf14c542a65b085a31231391e7238e3521523cda922c1ef0db1490e0dd84b0a483193c8734ca78c5e472c653523b85a248ea04ec04f013948fe18c816ea46702cc05a85e69c8f48cc723523d8882119291dc2d3005548e621f8464967b0ab410f487790ee21d42628b3c90ef12fc25b8876a3f713e429a4b538b46255a44ecb53113a47ec5d552378b8e2bfa91ac4a702cd123e2e3848ea46708cc1138e3ca4633194258522f86323e62916ce4f1eea08b47ad522ba032475e327847d05a618aa8e9d22d1bff48ac8eb47999bfe14a40dc8798a0ab04dc0b34caf8c9e415258fcad10db22882577c635195d29de8e98a76896b2bbc57c8b11096a2c7a577caef097612dc579522d96ca2f0425a8be0a457)))) (q (q (ReplayFast.packedGroup 6 0x1b1a13ac7bf04ea09ac68c85eb057604dc69d82951a5610e42f047bf84ea0afc05280a7026e40bc2f0cd290bd634ec69c8d2b06de35342be85e10e9d121e15e8487018e339c4478c428c5b014c08e455d80960472243c059057a0aec6738cfd111e09a401a8df319da341c2f58d11052a310c6858cfd17ee04dc31b863b0c5a0ac43df890f08ae12d449687e50aba121c8d6490fa222340c20685b9166d1efe2f58d110c7218ec12a8455089e444490e8cc51a06066c21a840d02f91b0e31c8637185e2d7c48985a916ad0aee09b85eb0c72184430682bd0576163c172821f0a7a34e469d8d2b1a2a0a641188eea85cb18e431d801b05c90aee09b85d504aa102422a84251bd209a469c8c47005e1de436186b7121d04c631c86371c2e306c6a8832102be339c01380190c7218ec09882bb0f7b11541de4131826200cc31b8d5106320b8c60d8321028a057c07780ed0c72385c00c82bf19661ef43df82371b8d32ce0638c43013611546b047bd8c6e354418c82e30642051460d815f01da04c407086390c761ef41ee92e50d66432c659845d025632fc11b85611256253425b8940996718e46dd8d0a8f7b18dc6a8831905c60c840a28c1b01de03b40988cdd026e32ec3de92e48f7f33543df8cb29ac318e46738d0b1b7633f26a8c2bf1aa2007c6628cf31aaf11440e34d51983618ec6a881450231354605f8131003e0af40128c1b01da18e470b8d2101de333c6a88d9119e53546656860d0c2a0c346ca821d1a8e08a40e7837a983718dc60d83211aa2369260dc1451aa204c403386391c2e038469980331ac20b8c099816b197602a409390090d7204dc03982371bd502a617180a90146068c60d8db705f2355a6b0c6371eed3546306861308de322409a84ae991318dc1908c8891a711bc6444131857e00644698dbf057a006403f801f0c1a184c22780c3026212ba617cc2f0afe16046ec4c2f9ac215f46a848d3857e04dc6048c2f23fa18e470b8c0d003236fc013863b11a60ef460f856116b9234e099801f0c1a18542278d91061a057c469522d82be30a42378c00a3fb18dc18c8c189b8704c407f4dbfa1663cd2487c63700de01c40a2823703c9234e30a8613102606ac0d480fe902711740e346c791a6243a09bd1fd026e371c6df83d51b8504de8fe8813079a18e431b863b057e175436383b720c2112c212922d064237a48d88137112137a631c868d0c760a0c6f98de8a67336f46dc8282a45b36746d583d91831204e31b8319102636746cd83d920c230628fed1fd1baa0f3c6f551fd87b60f446e84f358c6e0c8460c48138c6e204a6f9c029003a37ca6b7c2951add0d4e27d835296832d047a18f5b0452393a5a0cb41046208ac71a4b419e6e08dc71e4a01968204345004f23868206cc19d4e3b837e150a711cf23245913660da84d903151fae3f58e231c5d28c60868a309c4b47f40ff40eb81d638ec79a8e2490eb122c1e78874a66f29e4568834b162538ee0758235046e08ac71d53358c6a3c22999c0d72663012403f532f81ae020a68dcd1b076d458e08691632081117e2e3845ea29711c48a5530b821a4c2a996c3ef1f9d368e6d18eb0a65718bc8d6532986420c32993c3a918414c9601785b125de1d1435e532381221062990c4fb0f8d051e0a38ebca63f1a1c3b4531d8d0a40ea79ac231047208dc79a531b89f619ac8d64e098c3a3822718ce6d0ac239e2712ce251c61262e2eb898a9d9b14341d78ecd19c9420633385c70a021c1a3c8d0431b0a1e442fe9080a63319d4948c5a925212b2e27a84ff15952b4e27a84fb15a54c5e0158185239141ae2ec83b520d54c56141931381a2026a165c55103f23392081c2cb02060b72988c4fb0e0d4c3e0d68cfe99b7172c66d524f8c1a185431b8d912312493a237c46f112116468c48590a32b038c09548df8c82374c8c74813863236aa237c8df08de05644098daa92cb236c51481f112c941368ca904d13754c1609d8166a5bf181c16d51bda5be01ba46fc8131a1522463068613095d11be4098d0b08de035446f81c088df204c237814d185d216e448810d10b511be42e810d0c76224a1b9c5cd260900561b9846f002943361f2908b81a640be2128c709983068c1914cb5837e148c2a14bb98c6e18ec5dc8b44969f3fac272441d8b8a107259fc641198128de0868baa8d47229c30686130d4524b631c86370c762d3c8178b3e91bf18343098cb4911b2e9c262888c913712dc25f889a914f183430990cc902f17942c848138fca205c45384bb0fca18e4469810d11ba204c2cd88de91a7043446948a7902e1f9431b810d11c5205e3f288170b3e16a42d5908b125a229c409c60d0c22163c30984a9088e12bc0dc85e508c2204a453c637114e042451b492d8fca167c2d485ab211618e431b863b089e118422a921d125a043451b492d8c22183430984af0b1e04e4496508b8c6e2ee60868a02975f17942f8492d8bca030a40bc7e50c7218dc40b84bb1259205e3f286390c6e205c496c10d1465205e2d186390c763554309860d095212bc0dc861108c210fc40991bd0c7218dc31d845d2115204e03180c28fcb18e4308860d0c6e18ec30987e5102e2ecc40985a30b5a2ebc9878b3e902f184430686370c76184c2cf85a90b562ee440b930f16891f9631c86110c1a18dc31d86130fca) (ReplayFast.packedGroup 6 0x39dc73581a9207a39a46b182690dee39c436a86db064a42bc0f38f1102fe41fc73e84cf20fa3a123d2ce7f0f4a3a04487c1af1cd51e9673d80bd043a10dc3d281411ccd234e0db92428f4b066c05e821f043a15ec1718e7b1d0604b41ea86dd0ea20f22321c72f0e9916be73581ab1afd134e0068e71079615ec6de421585c608720e7c00f1cd5036e06d82ea801f073c73d800f1d0601848308e7906de39d42358ff3003600641a8821509a62cf42d78e8489a7086c91842159cea3fcc00d8e8320c211ac7188163001e4b4c321822122fe243a0e7ce75039e003c741806108d639b411a8e73053e48c20e7c00f0e62134a007ce6f1d0603540e78e85001e39cc46983ed010642cc73683cd009208ac7188e48839f39bc2f58e73001f39ec4698e83045e39fc8308e7906de0f542c0828b0ffa39b40e789388017068c02d82e9001243b486b9117001e0852004c00900161e9243bcc0910ee37ea604ce7b1d06031401983d9046e01c435d8bf90e2639cc602c28904ae0ae25fcc0db1cd52fde3f283c8977339d48688e6c80230044009910f21220842594c74d0e9e4024842910f001e0842355c0610d552c46044829321d92a560ac8e7494030a2c1488e73236e39c24dfc7c31aa524b62c08e82921f39c47368e7304f6095c11a88c291ef06b48d748d382c639d2398c2fd1ce916be2be8e791c620f446a687310b5d229e0398231046e39bc72e8e6c8707110c1c1489d85f239d2299c0890a65223e1178e8280d3161421c90eb222e0f1400980689113106c8e0487781aa39aa439cc651cd5213606e8e6a9053185c73a48139bf61f961eb8e7e8c2f39ac30b815901ea39a40cf8e77242e35f23dfce83045639b46028e748d8f056c73a46c38b0a0dbc21c83ca8d47227443b91d9098e130444445e196262ab42488b1a8a3f07bc51a448796522b941a58a9488772a44593834b15c110d6430922910e50d0678f8e2702963b4215dcb13164212dc597429582960534750427588f212b2135c3451e450796588810d13e9072e42689be82bf28c44494137a47633fa098ceed1d55008601081311e6a30249168021183204c60988637026e0c840b18c7b02a311bc68341379b4a234c098c1310c760afc47b811b02ba33ca054c8d31b490086010863702a20c8409b8067026218ec054815f0aba059a0afc15518f502a6010863702a20c64190806702024c12010c63702a20c64190813704d604c43068615057e0af40ac8021037e02a41a0909b062611448c440a98d16184c0c4851f114e493a010c1510c6e0c840ac815f06320b8c09b826b00420afc12a80a9192a321463981d11e663dec0cd81ad18ee367c64581278daa43bc3c640a982a218dc190815906320b8c0a2813704d6008415f825508de35dc65d81d101c602a409386d521de3ccc7bd81ad19ba1e346db4151804233cc0e581c508ba05420e5ccf3057e0af40e582eb0356355a0e5c63b026204dc2ae806702d5054631c863b08ae36ac1db8dbb1b3504de31b863b026e051419081190d8d04de09b86370c760afc0a8832103ca04646444151826e1754346802103d20a0c098863b057e09540e5810102a204740298275018e376c2808cfd1a1618e431b863b046e15846dd894d1256237422e8ead128d09d631c86370c76317463582370ac236ec495894d11ba117427f9169128105460af8151052a18ec08e801704e90a563068615061a4b4c6568c571b2a351c06382e9238909d60d68d571ad5072e09b802100b20afc15e81cb186e17ac04280c725ba326464e86b3046e31ec5fa8c97087609d463b81a106f20a6c14c8c8b190606b40328ca1038d09d67bd845d1231072e09b80670c6e0afc0f2831904ea41542f581370baa1a3401081e905061844306863b057e163c99c8295089e46c40e582370452357214ac6110c1a163c31d86c3140237dc6ea85851ab909d615e86a283cb315c6d581910bc233cc66781a91025008613a81e504d237cc31c863b0baa00846f4805508aa0efa010c275090e0af409b8295057617ac637843b0872319c0108c64857704dc14a80a70262121c0f287bf04ea09a46f982551bb6102415d85eb17ea10d46f3843b1bbd10d621a840d1b950a5613a81e504d237cc243868b0c260afc14a85eb18d61f94631843d2222101c22a8829035206bc27348298c2218348c4858f0d851f962f58c6f04d218446358c4f0c1a16e43f28c5f0b1e15f46dc88290d86113c66247e58d16184c0d481af187e139c5fc8c66852b04c40f287bf04aa031c14a8dda8f7f18dc31d8145064235d4363cc89029a369214ac27503ca09a46f98409052a31742f5803518d631bc8888c6306e21b1c0a2806f0d66429c6a68c5e8d8f18dc1908c56852b102413a81e504d237cc24381310c6e0afc15d8295081a35b42f58dcb0d8e05141908d9a8d8f00bc03786b30e8235ba14ac02f010a016431d8d730bd6378c6f382950d8e051403786b306f237b40cd8c93038e11742f046c78c6e0c846d042bb8d1618ec30981bd8802479c20280bf037a061c27341e584ea121c02c868d057e0af42ea82550506311c04280c7005e04dc0f2814500de376c35985eb05762fd469d8d291a6a103421d8d2f087a0bac65181a506f20a6c14c8d251a2a06b40328d6a83cb18dc0f245e18c7218ec5dc8d550b52)) (q (ReplayFast.packedGroup 6 0x402435e812d033a0b8c00188a680d337ec44e8e7305460a7c14e8e851cde39c42bf82311c661bf43a88e7b07b236a202ec005018a227473985af1d0a030c73d843d001a0dd473e400fa14e4ae2006c3d91a99002e06f85ae801339ec1228e69001210dc2188e811cfa13847f08e6a80130024740800d001e39bc73d805d1cce079c034812f01163a142c2800b1cee0a841538e731ce2223c71986fd0ea236bc3618e7d1fb639e2097c0c1001e39bc0048e811cf6017473380e10146227473981a905460a740978e851ce21b6c2c281de8117003c737805d1cce079c07082af055239dc73881a305d21f8a034c00f1cde002474082451cd2017473381e701c2138473e808b00d205fc74282af1cee068c6e2417f80d2091473480091d02138473e84cf001e39bc73d805d1cce079c2c2800b07f239dc2dc82a71ce101a606080091d02017473380e10146227473981a905460a740978e851ce21b548d98210801f39ac0078dfb00d215ec02e8e6700b605fc14f8e73113a079c1528e7101120aac73b81a321da43ac5fb8e7a842309147348e7b099e13843c58e7c80d305fc14f8e73113a017473382ab1cee068c1528e71011201a20bfc0091d02003600f8872801300940048e6f001a0aac10a80091cde0034155805d1cce06941228e6903ce03840bf90d7011239c419b915882ff0094108400d801239bc012817f001a2274739829f042308442bd821e801b39dc12e8e7b01c20174733817f256e1b743a890d9001239bc0d282451cd203ec02d81e7004a435c588800d1ce20f2c152857b19fe089212ece7b01c20174733817f256e1b743a890d9001239bc0d2805b03ce097486b8b1109a509761228e6901fa30ec61b889d1ce60a7c111857b042105fe0048e6f05c6017428782451cd203f40128d590441002602e8e6700120ba428d8e76801309747398e7b05363a142c2817f00ba399c0d281e701c2084400490d68a3709747398e7b05363a142c2817f000a290a0bfc05d1cce038414e82a11ce239dc174817f256d0a6e12e8e7305460a6c28d4533828a46bc735429b848a39a401380250112022c738829b1cf9146e12e8e730546190c02e8e67034a079c07090d705c60ba437b8e7684bb146c12e42938b0a223c149451b913a017473381a51cf6079c1168407925a0a4a14dc44504a606142034293990e1b341e5424580ba05c494492c8842339ec02e8e6701c2007c00280c5018610fc21e8e810f0e39f20d4c05d1cce007c0028ae301be39dc8c482e91cdd05fe8488df881f32fe48c4406983ce038401290d705c6088202ece7b052601a474282ad1cde01741548e7103a6079c00c80b3054639cc07c892d042103e611686c71bf5017614980691d0a0ab4737805d01ea39a41578e77055239c419282a31ce6227428d80c1010e079c07080270dea445c857882921d901a614980691ce60a7414f8e711cde03e437a817f0af638cc3df81a91bf505fe14980691ce60a7c73780f51cd20a8473b829d1ce20c9407b83431d0615fc57240f981ea39a414980691ce60a8473b829d1ce20c9414f8e6f03a6146c06081e701c2009c87790af048a05fc2dc881280d339ec0348e6f113a14cc6fd858d1cea03d473480f701f2079c01282fd053608822c6c2391d0514ce14980b300321b1a034c88f0c2e227412e851b00ba03d4734808703ce43b473d87e500d1146e14980c1016603d473481e7003e028c0d0819f1d0239ac73b8abd001e36441558e851bf639cc737822d1cf61f947754293800a0a4c73b813f06bd0a4e07a8e6901ee038401283490a361a843728293088e11143868e8085271a84372851b0c8603d47348349052639bc07b80250e6215ec73d8e830d5616340cf81e701c2009c1928533105305fc2188813899e101c73e46ab800a08bc1188e730d5637ea398c5e70a351c3673e8f11064a1632350c51b01ea39a40cf808703ce0a4c737805d0c861c3400f8005085e21340614643803e0014062912c8a3703d473482931cde007c0028e850d420314061843f087a39ec7408e7d09a2146a2c6c58d1ce1146e6d786430a351a8674280f51cd2067c1498e6f00ba021c0f3861721da43ac09a8e7b0d8636a473c83cd2532204a30bc4391cf51636129908f04990a4e3988292853730dc61d858d1d0a10e42bd80871d060f6441486a08527009410e41e78c2e0a1c012821d0c2e0a4c742829b03cd0a4e220829290ef1e1c73342938c2e0a1c00f8025000a030c47982531ce20a4c73b8877177123ce143801f0c2e009c00c8025187630dc8e3847d043e16362c5858c8c2f39bc00f82991d0a00142208a00834f069c30b82fb1ced1e961168e408def0abc002835e8b5f0a8c896437b86a239d20efd0851bf106a61188e82800b097474181df1cde08c473581ab035206b47338e691cee0ba42d786f706f6402400286b90f4922d60f18252913b032c12e483581964b823d2c07307b239ea37bc1ab0352399c37b8e6884bb073c6fd41df839e077a0f3c89d1ced077e6fd85af0f4a39ac0d68e77035239a40f38c351872077c0ea81dd1cda39c41a18325106a06fc47c88f309f6066437786ed0cee1cf412e88b51f5209ea363c6c72165079e0e78dfb0b5e3a0c6fd819b017a30ec61b890f046e08e47408e6d1cea39cc72e82fd05f20bd417182ff1cce) (q (ReplayFast.packedGroup 6 0x99a278c28504f60d1417344ef911230c2269cc7f1bd90c565e28542861b12bc0768c0a8557192418a40f9861a0c3c15580f8892b231465b832a888b0d6478b44398c8210be317914e880f07cc31a87030cee1d1c38f8405a5be159a1fcc1ff040617548b943eb8ed20c621e5c62705a60b4480c90de879306a42ab903320f50f1e1d392f0878b166c31f91028787110c86d4385830e06340da84e486f7023412c8e9486f302cc6134363804a00a48ee898b0779029e3a486b50786029c037435186962bea192c6a90bfe1592181c2b524a20cea17fc5710a9e450a176c5cb05d3171c5f542b9a60e377214ec04b1dfd0a6e06782998096026a149c9190b522d72147c1c51e3d099625b8caa8103011c040425d870a1012122c5d30d363f2211fc69b1a6d08de2e28dee842717fc7e641e1820a3ec20efc1e10bfa17e45e38213179a289c49f85a903e60b6c38d87470ad2159c0ef85cb169a11545bd41e783e624fa0efc38f03ce077a112c6870d2632d210ac5530b1d084e31f8bd10a9a18f42c741e788e22e8a0f0cbc7144e177431f8bd10bc62f4c0f08a0f220201540f4854d0c721904540881f0bfa18f42fc893f03ce11745a685ad05b61c6c3ab8211259a48ec109802b03f226e42e485bd047e2b6c337917b08ae3092109c13f24824c34833865c84230bd410c90d125f2084a0f3c93f0c7e2f445e981e1141e440402a854d0c721904540881f0c7a079c32985ad169a0e747fc8da7249248ec10c847d137d079e31f8bd117a6078450791010a9a18e43208a81103e18f46d681e704320844109d241137d084631482cf05a60c0c90f8adb05ce061c7c18f69064a3bda0f3c63f17a218f47fc41e1944e2f3449f85c50bfa16a40f98ede83bf0e241c78d311745073e27f810719a106a601387f2834f041c0828a14834b019415691768347226c446417fa53605fc751814d1c2505fe0a581491c0d00160328004825f11c489a412d89fe04343b2849481b7173c8b740c58b9e02442808264814b0e94763408b8bb215da03ac6190c36335a038c285071207a46c0406989e213bc5d5405d8d0a1a0c3ce842c8047189c30c830a802302ec92b400b855e363a004c0ef0311001e3518ebe800b07544df4003909a39ec00280ab000500160e78dfb001622740048e6f051608b4496808b1d05000e0018063000e10c40028e7c800f002c0048e6f0516073c6fd822d113a101a002c1cf1bf6001486187e500160024737828b039e37ec116889d1dd63a1474182a90b0239c471986fd216a1d4435983c7000e1e92001c00b001239bc14581cf1bf608b444e8e67002215ec0118e851d060f6404584371d02000c73b8abd0246397a001c22d05d2084c37c90b520121acc83b80030f49008e00580091cde0a2c44e80228023002c0048e6f051622740088e85004710e4149401180160024737828b039e37ec116889d000a3a0c2c083d9105a1e543c98e7d1d0239ac0088e711c6642d43598d7f00e900467be8023100e11548f340098022002c0e78dfb00ba163414382ad1d0a0a9473882ab1cee01a41e6889d039e37ec0048071014a1acc03a8e751cd60d446bf40a58e82177a038c2ad0c2e3a12034c1cf1bf622741e6808900b200242dc8e7d111239e401a80710d6639d473583511cce068c30b837880bb00441528e71055a3a14005889d039e37ec741823900ba39b43e48c050b721c4473e86b71112316c73c405d8016004474181cf1bf608e41528e71050e019444e800903aa01743958e7907be316c35d80690e260ae4735823f11ea2fd47f54069839e37ec11c88891cf20f7c48a405d8016073c6fd823900220a9473882ad1d0a39f42dc8e7b07b22452008c065000a430c73e8e7b00ca001400883631d0100460328e830016073c6fd800501861104742857d051e1e540088e74801739cc0058e828023069c0d28e66801f4b4c8a382828017073c6fd800b0af6036c0088e6f014a36e40968e6d006639ec2be83d91d0a01c422286b3001e39f2008c00b0b0239ea005c1cf1bf6002c0328e6f04621f9c0058065001b17ac2c9400b839e37ec0048005187630dc0058231046e39bc7368e752312451c0ea82ff05fa10bc17a8011137e39e473d853318a1002e005805d0b2601740058e85039e37ec0048005231239ec1ec843d087e39f47408375001a1d4435e80c5228e39b4019806900e600440a28142818b073c6fd8375001a1d4435e83d9000a1934062853300e5017602e8e6f014a36e4736812d00d239ea096c1cf1bf60024008837b1cd503e60f0821e80d3073c6fd83d9006610bc176405d80163a140e78dfb000a0a6402e80c300d239ec21c808a80bb0a640e78dfb018210bc02e8e7b01170f6434e405d839e37ec004800500220174045874f028a421456181428017001400540db839e37ec11882371cde36e473640c5839e37ec0048c3b186e000c01a80331cf239b48a381d5137e0b8c1828876814b001407c408b9cd62a5444e8e73000a019c0348e7b07b2031403185af1d0a15f41f58e6b01b600240a1900f0c9e12a422686250b1e21e2008cd7f1cce2274739800500ce01a473d83d9014e028c052808b1d020fac21f80651cde1aac2c0801116520f12045cd7f1cce019c0348e7b07b2029c051808b00ba0f2403285811cdd022e1ec874d0ea2) (ReplayFast.packedGroup 6 0x1df627d8a2f098a3b9c43746d7868a06f4824869304ea377423c84e70efa149c292868d0cfe33a4088811310f2126c080925d10e6078c80086d7164227dc55684fb1dcd1b5e31783450dae28b44f489dd09f6295e335834b0f8d1b5e1a286d715ba229c54546d789f646740cc808d0dad1df65f08a3d15d613ec299c2c70cd6469c6874275868a09d45fd853309f613fc6878bac8a670d1413a8bfb209214cc4f48add1a1e1c62299ca57068a09d45fd8171037a19ac3be89f70c5e1c243768d0f0a662c4a3bec1bd14ae18bc1a2866b0e0e1df413a8bfb0a1e2a54516852f096e343c5104a958cd606f452b8fb903d205c4577823d0c5e1c24376819526560234537c2b104f5295e1a2827517f605c482481bd17c228f457584fb0c6a19ac38486ed1a1e14cc5e04275868a30f413a4a43947a2bac5e08a198cd623ca500c4fb157d277e1a5832a937f13ec5d6492d8d0e1a4449649b5a66e0d9a44dc63325d61df427f86770dde28b442e84ff0d26041c297889b032525ee082815e839f041427f81cf1293182482049398c4e03e2479c4ff021a3782331c4ff12f506f633181bd0c9e42c2331c9390cc623cc2928345037a1a4c61e813b1bba11842008889003a42cc1f2493988aa198a40acbdf0dee2efa331c1bd0cc6193c23c92fc8cc72054479851d0d0e198c82483208cc7071433186a31e3d24b666285f0922b28b49688bac921f2e1437b8b7291e706f423c8693068a331c61e8d00917f1bdc49548b5a06e14ca38ccad10dee2baa25ac10d020a21a20dec815037a0d1412a890f0e3212d445a869311e6412422a89e9058a2b447e1871f0f762bac8e98fc08eef22fc51d44b58d2619d454f8aa113be23cc086904908aa263c25a85be8e330d1440a81bd0e321a4c33a8b0711e627dc28d8b132092115459791d30b7d1c664878719068a1a4c1ac8815037a1a441a589150eee147445a84552092474c9584777998e05c461e87771fee43fa48ac915037a28b422b8a12922b4124487834b102a28f483c8a20921f27741a281bd102a243c53c86f720922a6a487ca6f0d2623cc4ea904914e2043433a8a890b7e23e622a8a5691e714742c248bf821a2b3238cc719164e17145964719868a205445f85c508762ed451a8a91021a1c6245fc8bf102a115c51d8bdf177e412437b8bf2917f0d140de8815160e22d65b98a13159229bc08688a7858a0d2c6a5489b8a1e456a40ac8150d260d148a4889a913b025c08a4877838a21da44dc479261243e243bc359086a3c5a40ac479068a1a4c43b8d0f057204043438c2107361da440a81bd068a2e5c56481bd14262e348a2871f0f7606f423c85c51432479c7c68b8e90ef20541a2869322f211e415c881325b2128236bccc504f5159632385650dad21ce68784790c9e4bfc41fc4af01da1a8240ac693068a1a1c89f83a3107e439440a483f8d260d1489f83af074611e468786a10572479c94e482d864203e240acce910e6201c388c0bb217906f641681bd08121c4468747e598e209ea388c691250e1a4c1a284790572479c2c241bda09206f441685c7081221dc388851d23a51c4634983450e2230f46ee92cb1112437a388c8770a4a147443c8527198a1a4434385f108c2030c15681c702461a1c23c8693068a1a343b090df03f60e741f1888924ce0ae41f5816902fe388c41f457585121eb20dec89b105a171c0de87e5113a19d487e41bd8aea102423c83450d2640a4409837d037915d644d882d0b8e10241a287e50e2222741ce83ad0d1a15d440a81e90ade499c3678a74913b0d14880919b159a2edc0f482c7125e168c8844711905a10241a2857503d21c422bac4790d261a442b98575187a048a3f2c89b105a171c20483450d262b9c5de82c7021a04b416e838908221c7486f86ed259605c43f2489b8b8e28ea447c8790185223651a8dd7176921e605d90c4905b21dc28e882d0b96171c98f8a3b17b22fa437b8bb0905b1a1c34983451a1e21cc43b850f105921de34983450b0b16146634873a1f61474616484d82e23382416c3451a1e04042e5867515c22f6c51a91450e3a1d8c29848298c3a185431186291169204e1c284ea900f0444089802a8b1b14242c645b98a0a16e2005c0dd00151fce31d914a8113022498147e7835e30423f2c4ff19791f8e27d8194842b192c10a47c98a1a26d2102c1532035076e0ed82048f7f031c96e47a5805e4bba3ccc2a121351e5632592cc8f27052495f478f8a0a33223c5c47125e91e1e31d901c8edf075c93e45f38cd217ca3abc5d522490c5e34b83168e9f111c3cc47418c6a476a398c4f70f1d1cae2e2876e8e37172c6e747138c5e32c2302c6330c091c4627f915c884718fc211470d8cda417a385c64f243d1be6168918c8def13fc8b446f58b4e2522372c1ff0406075c97d46db817e071a366c0cf18e11b1e23892a903111b0e067809a8d77014482346ab853e3632350c1150232014c89f4421809e0df421083ba8d3b13847ff46498712040424f464389f61aa230bc1130756127a2ffc2492029073e31981ce8bbf192c2dec471095116e689f8889199116be2ed8cc280171104005458da5ee33ac23883148b0b30f4258423f8c7608fa2b2c7a1095d154e2dd88be8a67043427f8192862341840b341438622050a28dc10d1625099e04885010e16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83648189e915d22b842e29290820f0c8408340d38c9e42f43fd87ff01a612fc3eb41e597ea05da0f0c08905c105de08386930d0e05dc258419b820e1a4c34385231c760c82083c6930d0e041c29181410a8626ac987410783361a3433f81070f1633ac0e7c115252e069a083c6870d26066c2998345020e046429d8eaa8337193c1a282250276066c31484ae8337338c85d8cae81d319fc1a280e913ee066c0e780bb19d6040455682dd0e3a1bb44628b1a839f0b0c16282c71e0e28fa0d3d1d703434bfc08a419f833e16a42d68af4833f2414483419b81d2186485e882119d61e2c1c0812301da1174665907082ef150c0ac81ab0a6503a65898699068a02ec02080e904aa11740bb898f13ea079446286eb206a4a7a0bbc4bb153a27ac0bac17b021a22d20b9cccb03f615e2093d0e50cc103a634c8b190976117457840e789ea05ec23491f32289039627f817b08d2135419540e182f61b5a069c13b0c9e019405c84af06ba18a48ef40ada47605d2044c9e9021a2b42043c9dd021a29e202ccb130a3609d2020c345017603a4112818b0082016409d8ef100b72fd4258405981d20d1405d82250316010477a868707d5010607486930d0e01042a1805901a605647b9868701d21a4c020854301a6056409d860f02e209dc6e4405981d201041a28059096204ec1ac405981d21a4c34380410a86051429580bb04aa016c1ff827104f202240cf8059010e03940568f6f01c23b6a072cf471dae03862688433041a09fa056c14503a21e3438286b721b220d413f8e1902c63b82043cf6d1e8a3ba40e8812704fd01660ac81571f260a340cf8e4d00b2032c7cb808709a210cc05640899f423e7c7b581a109a210cc28a87730e5e4364044827f1caa3fec771405b81d2010402d928f0d0e016c34980410a8605c4069860f1b91034e02084b080b703a434386930082150c0ac84b08083066c0208e9d01d205cc29d804100b605b40b781350ab901060cd853b0a42148c043817301d2051405d804100b2034c7468eb107fe09c413c82770aba422c7988f0d1e023c4c0708f2903a200cc6af883481a7019c05d834502020394018816700c604ec1ac80871e5a3c940cf8e8d00b20ffc138827904ee422c06980c3050e3cc47868f011e263ca41b8843103a2032c852404181d214ec0cd804101ce38b40ad8ed481cf040429d80e90242059c0bb805b989a114c0214041828a02ec0d3827f2012010402d81611c0209c413c8e4503a238da02dc00304e209e475d81d11d6d01060d380e700b6021c0208161039d010670083ff04f2422c7308e37008239620e7c08702e2368c1ff827921163b2475b80411d85066e29d817301d209540cd8f1e834f069c0aa81611c31069e752815b1c15066e046853b02e2368c0a2815502c23b54716827f0daa402487a86b90ef21efc20483cd02fa3ca41e98f2c82fb40a4316417782e2368a0bac64f216e04da0b9c0e90d261a1c2c6853b02e61e8478f41738d0e163429d81730d0e33ac0b0858d0a763c7a0b9c4710d261a1c0b6856525fe0c620a7c1a7110e043442b4107820e12d44284107820a041c4f040e98a5602ec1a286930cfe1a1c248814f039e150c299819b035606b44d58ff702e6041427381190bc23aa47608ea51d9603a45658ad10b7e1b9a074c34b02f61e5c074851682e7225c437817b1df210d478384231125053e0ba86930a760d1405d852303161244778808702f605dc0b98b1b112e041475891451e3e046438e84711a621e843708fdb21163b540a78f311d1a031c3b281e10892435c171834b100105d629d80bb068a148c0c5849104aa21bc56d81051de23ac40ba811908e234c47ed83f321163cc47168e8d018e00bc3b2817d07de2ba2400c3591e491126143828d06ba3c920bec80310022b240be828708911d962188f2c8dcf1a6457546d789ea064c37586e7206a1dac7d1449181760d1424885230316289c4f4817b0a763bc2248c0bb068a1a4c33f8687039e150c29981ab035a26ac7fb89f7144e21744f4849102f6288477c8f07107d14ce97681c10a85139e23884aa884728c413ac7650fe9073e349868725da41442a141bd90b6041c0828a1e81770d1405d90fb187a147425840bb868a06f482481cf0c9e09d4273864b017628b456e8b2117ba2a2c299834b19a62b5c5aa85a1167d02ee21180bb13ed108e349834508f206f482481cf0c9e09d427386d7107e02ee0e7864f068a192c3498479037a412431e827509ce1b5c24380bb09f614cc52682c524063f9c300843519d2126c15c811102260e2492e842321ca10ea41fd26b13d11b5e3178359107e1b5c4fb483f907e2ab452984fb0cd6480a41fc62f06b21b5e9908d9719f243cc18d44e797c228f45978aeb153613ec31a8a5684eb0d140de9049039e192c3278275145a2b745d68a450cd64c2a13aca4320a609d4335871913d109d613a89f7199a2c4a13ac4fb194e1f1c25b9336839f41241a281bd08f21a4c13a84e70a1e1b5c521905308f2073c41f8a2d13d2288427d866b23d520fe41f8add14322eb241fc7190cd613ec38387390f6233345898ad126363ee44da813b1f762eec499863f0efb08d432b41cf838a20fc08c897b18fa1df444f8bad097e073a41fca2d13d2288433584b711351b5e36b8479107e343a439c0ed095d) (ReplayFast.packedGroup 6 0x5c38884710936014c02c801f0c5e1a3433f806306ce1ce439d87170f663f2c16e82e10c0617f499086570abe02dc05cca41034e2aca05bd32725fe291a043c47109360e24674805310ca045456b932701da219c43584db1f7621b2031c4710d26126c1c48ce901760d1400b8ad300b2007c97f80630332023405b864b21ce2ae499380870876480c3788a48816f04441a2868d0cfe489c35d880703c609ea043c69325fe0d1456b932708760d1405b40638dd6467481a87b31f960b741708a410bfa4c9c32b855f148d01661a289e9002e28b405d8a2700c6005c05d8a23003e231437586ef0dda1d7c3c2873d00b227dc1b3834b010e143c298408794424bdc4ee406390ba021c00b8a2d002e02ec511801f144e131446286ef0f0a14d202cc4b70fe900e606a8206803f03940328017017600e402c8651068a018c51580b9003e07140f28ef0803f018c072813b068a02ec05c80170ca2019401c8a2b00b2007c51186930d22289c07391308173063407e80b881cf05ec0a28ef11d9e058c071812b1c3e1b5480480310da21ae408780e913ee28b40bd866b021601bc2d680e682170adc1a940e991a2236c402835281cf3e2c32d87b10dd21d743b687df19220e2420583e714261f8c046842c80c70194080801701ce01840318fef02ce1f52073c065002e00e40738a2d096e2882073c065002e245405d8039002e288c47280e7205a196a073c0e5007216a42d18a35015e28e2072c039003e277205cc18b036a4892044c62f0b4e107201cc10d00ca2c4c02c81010c5e005c05d869319d2259c0868039175a02e4044817b17364a444934039821a02ec00b8693020200e4674896700b2007c31780b91bca1ec407380e514e1039e34880590cd602ec00b8693020233a44b380b91f7207a42c1862f1bca1ec4086931b011205ec5ce863f0efa249a072c017104e24a40578ba701a718fc2d1865681731a4c080803919d2005c40a85c708aa243a057c68d0cfe1a4487290250a9a48aa01cc10d01761a4c0808ce91746039402c80e9021602ec00b8693020233a44b3862f04aa05ec04480e7017205ec057834d0b4e16b401c86d90e3a1c5c37687630e721f8c8fd836b01921b0201cc17b015e0d3416380390cb217ec3ee87290eda0cb406984d680730b1c3d887b90f761ba439487630e7e1f8c19691fb06d6074401c40e7858e196c88487b10f7607a437487290e7e1f8c196836b011a039a074c10d002e1a4c0808ce91759039632880170d26040467491d281a716dc3d640afa55a0d9a044c66b26363ee433b8aef056207a4377823d04f602343f14087868a27a202cc34502021a4c6748088803f1a4c0808ce9068a022400b801f02021944349805919d20aea02cc01f00b204344fb40598176007c349805880cb1a4c8d04059820233a4584805913d9007e1a5907306960b343358641020218bc00b80bb0d2609546748967003e1c5c394870706520cac59f836705e21cec39b8121029209fc39286d505de43bc14881d3048616d43058467090a01942d1822b231e3eec50d4065817605ec4934041863205a200fc34b1ab5005e05d80e90d32019400b8041010e040467580af06960b3400f810d0e461ce43d88727126502be1a58a2702f61ac41954087820233ac51e810d1781010603280e9002e02ec453834b144e05ec24a401780ca02ec1a286870d2601048738699002e021c5758641015e11c467583150a46148456d89e9058a13d4706904101ca2ae42d080d315c903969938ad715c202de2e58ac8815f01941a28699010e2bac05d869120a62b2c32090e715b627a456882c51f9611a4706930b0e2a1c74305855b0eb6151457091150925021e1a2810119d60222032c041068a02ec5268a8113ba40fc0808ceb010d007e16687170e520b74195810102f633ac1064017808203a405d83451b06143c00b90c110061fdc40c881f0696039200bc225068a01041ac8065003e005c0748271015e040408e90bd10061fdc415882f0fe218f4166834b052e3832057c271068a010405b8359015e018c0308ceb02d61f540e0815e84e3010418c422580c6018400f801700821a1c781811d044a0fac0b54225803e005c781811d068a010405b8359015e1f540e08d7b02bf0c6c85684351d79038610d85e52435034e65285e5125902e65a38a0502ea2d32020c0b90d260104343813b027e05dc67581410a66034c05d815f0d3203820afc13b027e05dc675815e8173193c1a284b1095e148c2908629044a0c4c1ae80b9055e24b2112c4b10a461484032822500ca3292112c2ad125908365d1810d144d05ce0b9857081cf08f453740e18a1e038444b889301ce2172070c0e1097e2f540ba8a3c81c328840708ba282bf28c40af8105144107960bd814e81a71a64069417782321e2c08a4107852a380a069c0bb068a05dc28790e701a62b644f384f5020e0404573863508ae2b1c2e389491fa1041e1a280d313ce18d405d8ad9020e04ec0bb869303ca143c3488ceb02ce0c4456780d908d22b9c7e88ac708a6010c03f801d2285034e083813b03ca034c0b3831102460d14106808b0337036422e820681a7041c1a280410336034c09d864f068a1a3433f820d044a09c4257812308fa37b40454275804e007408e42718c9e4b2431642258f1604440d3cccb034d)) (q (ReplayFast.packedGroup 6 0x1e1e2d388fa8f0b18942c747798ca20c841474293852616b43bc477da17e023a3bcc5a7129d1dce21185c71669162e2c58fbb02820c14386912a8ed704fc08a476584320854238813f00564bcc2828fde8e7b270c383473b8d1e1a142f847378c4a29da397c5a109411c9e29185270e9d1c9650285a71469154e23985528e4706ec061422b827e08aa224c13b1f7618948918a770a46086c22442678b9e099a38ec39b0b191c6610c8a768aa718ec33685528e2b13e427b8b6a8e230eac61047058cce2faa378c4fb13f91bae23d8582822f03bc08b46e789ae1fca36fc38910411b5e28485428da317145b146c1821a38321a8c6c1149e1b041a88a9c8d832ae41a58a628d770a04800815e8d6f444c18946b189f610ba357c389020233c2355c5a316ad15ae2a4856a8d430e2408084a28d3f11c42c14661a53a1a82329c4f50a022cc2305c4fb14b5181628084fb166518060598fec8bc302d405f81c08a7b400429e45bf8fa212ba057cfe3015d0ade23c8b4e8023004415b41978022065a2dbc0111da516d600890308457004411541d38022074a0d3c011034d05d60088174841b004410641cf8022073a15dc0110575168600886ba8b3b00443554597802224b22c6c011100d039e00880e6815b004405640fd802203f2093c011024d002e008800a879700441e5436380220d8a108c0110421160e00888228ad300448614137802204da2b2c0112491157e00893168abb0044665455b802243da2a2c0111ef914ce00891cc8a63004492e451b8022499a28bc01119411456008923a89af00448e344d58022472225ac0111049125e008898a892b004480c4491802240aa242c011236112060088d6a88ff0044662445980223292229c011157911360088ae281870044061444980221132015c011005510ce0088fbe885700447e244238b96171459b441d8b9a17144cc440f8b52166c48943278a920fbc234839109fa22dc20e845f1f9e194c193440b8cce2d8a1ffc37f09c90ef65a2845916b50e5e1cf918686bb086490943538bee1804357432d844e303a195c1051c190c562828d0480af171c217401180ae117400843118cd24a8200fc2c5003d028e051806e85ff193c85c405780ae2022178c2f105fe2f942d58b5e85ff16942cf8b5a85e3245c4a6859d12a10bbe313861d0c4618a42ca9083179d0b361538828858f181416e86030c12344a15dc6390cde46fc87b42b78c76488c24b86ba855b15440ea8572852341344b242798cfa33a213bc2571d1d09c61388ce921f21a3c2c183ba84e30ef41dc85d70b05063e065818e84870d1419d422b8c9e12bc09186210c5205d2112c6310c662eca0cbcfbf094105d68fa8f3e80c341840ea8175044a065c0ea804700c23844099820319964b5a112d06103aa048c96b420d900e127a0f2c48b007e0e5a0e9c66d0c56069e24081a6839f3eec23d9128834f11fc0154197808e080c2a692d682eb011c85980b31b6241840ea81750b164b5a0bad0e3008e42cc0598db103aa35c410140f381e637b20b9c42b18e1057e0268202828f19ac575412b828e392a065c1890685000614580cb0002431a057c54703e602ba087cfeb0f1d042e44c88e503e207cc4b640fd86b2471c69340e991d623bc25b88e881cf17640b990e5203103968cb84fb19bd034e0698b8b0b9e2712069c5cd0b96269a05dc9cb138a17245f440b783d21b62057c59f0ad101ae334866b13c50196318841c80c7005c98f8a3d068a4c7c00b8aeb002e02ec98f8bd5207e005c98f810d00ca2f0202cc4c300d5007e3208e0c802f02bc02c8063058e19ac00f80170176451438a876b221602dc0698e0d0bf6077c27a817b208232a426b85b717bd034e00f805900c602bc05b80170b5a251a05bd1450e3a1d8c2608596815f0164031801f017602bc05b91450e3a1bb4163866b09f623148208b4d0d264c9c56b8bcd0b962dea05bc059003e018c8a2871d0dda02bc00b80bb12ce23147568ba2815f0164031801701761a4c05b80af15e62c549938175161502be05b8017104e0164031801f0176451438f87bb01ca05ec5a488a714f602bc5e180d3126903960728059003e018c8a2871522160b1c4ef80b7002e209c05d8b4903be29ec70680af13222f0a072c059003e018c8a28715058e1c74376876b016e19ac00b869309ea41040cb808d16aa4c9c072840f19222eb2072c059002e02ec3499327121e1a4c34883a705fd02de00b8bdb016e171400b8bde816f016403182c70cd6007c00b80bb016e3b9c70684f503bd02de2d4904112ce02dc27a8b48816f2b5c90340878c5e1b7a031c01700c60d1456e4063868a018c02c86510e31018e05d8345002e2b4c02c801f0d261a3433f8063154619a404380b70d3e28fa05bc67f0d1a1a4c05b40b986423aaa05bc47125fe33a424d8053039d021e3fc8471098a1304674849b10c62a741c48ad7264e0e6c54f8aa5100e172c26d9203154e1be451f406381760d1400b8ad300b2007c031902d0cb217f416e910d0e39018e3498ce9068a131426080870222005c38884710936014c05d8ad300b2007c317868d0cfe018c1588fd506d61ce439d87170f660b741708603058617f438387870cae157c05b8ad7264e2b0456f908101a623fa05bc0530171018e3498ce9068a131426080870222) (q (ReplayFast.packedGroup 6 0x15c432587f3002203dc01c8edd010204ac43e45a78cde1b9a067c0cf050110d615c8d0e87b70f6c4c985c713310f6e2e485cf166d0aee26087c51f81067e3678005086a0aec36783db086a169c31d85090d36467c002843b06b217542d688350f0e067c89c83d51b66005c11f443587b6175436782930a9a4394943906b086a298441c443587b60a4c328800506324394367854d20d61754943802b08660d649438a0f2202153431d864b0faa4be4008862b01ee00e42b281c51e2e42ac21a469f8c761a7a42dc58d19d10aee88083b50ba24a1c507854d0c9611c467587d500220aec1ac92f890a3140427a8a6687b7216c1ed47958302370a392cc7f03110f6e36787250f2a169c382845710a20f6c2d3862f138e3c245c6486389ea2dda428c9c30c821c14284900310a219123cac5a7000a2a42392c5a7000a1c145488641138e1c944e18d1720060f6c260879516f91c96367850d0b4e1c942608bda8e4b00142d38a910d9e1c943208851a34246023cac62f1e11000e08c80028d9f0a4c42e80050d9e1e546ff46cf8526283c0f480050d9e16b492346cf800a1b3a3cad0e5141e440402a85d10d36115c42887948d9f1b3c47848398cde283c88080550a9a18e4325883890bb0a4c42dca0f220201540fe81d50526215e3258ff88f2b1e541dc4851a28e2ebc10e48398f86156a367c6cf11c920de1a285d50efb1df413e4835800a23b42d68a5c81a3034414c458b9b7a162a40fc81f1ff10c2e23886390a9a1be48eb830a905f13fc27d8a16905b00ac2ae91f48e5f11f4413430b861603861d180e0861715348bf857124e60c2a393c1a709c91c2e3338bee8d4f140448d421580520852093c5d9024d165e3338956842b009c00e90630bb208522c5c21f053e09f2185c6390ae219ec347872e81c315341da8726800b001422e80e0860b16346c340e1800a0c1418580e10251146e413811481c31144231854d01c2030c238870a86ff199c38390810b92268a1a7c46308a2305a185c305000a04a42a680e10c9e1f542e8845708c60dfc38580c2842b1254049c55d0ae101ee5ee85a3128d0016002807b060a17443288093042a4aac312861f0c320c2c2c58cfa86170f2c31c882c8447087c59e9192842b001404987790347068c2d18215105e131441b4215896e20e2049c07b060a1744049813387521a9a049c07b089e0c1403d864f0276024c28d92c901cd024e182807b08aa001442885d10796085409d864f0c7215c4312861f0a9e15447fb84010126039c00b81fb044604cc8ef80ef24a206ec1a7847f0e75024e32784d3012620d2111c223061602cc04d430b844636f459e8db9017a165c140413399b204cc07f8835036a01e46268061061611fc6c982808a370e741d6863902762144269856f0a360f8c8918fe102cd214609d883d8ba2048c2b94835827633645fa8166905f2e9c2d18928839f2eec2d18932800b073c182807b0ba240943268a0f105e0f2c3288321011e00120e7c07b060a4a9c0e7482f80c23fe2415c99f096e2672413c64f2529162e076811500a2162a412d1e71fd5208e8fc904e8efb45ac14047378a2a3c1a36dc64f08e21e12353d2870ae218942a8820c8b1715e42b983b50ab9159604092990af10d761d090de807305ac01c816880f701ec0944215a4aa0ab4657421188b6112c0614129a4d242a2079c0b50db501ee32883052202283c02a854d0c9a174431c87d500f60854943847122f6159497c906508c901ee326854d0faa44045078055075e0e8428a807b0d46001433792f9025241946c440058a9a193431c896f23ae001439b407b8c724404507854d0c9a1f5402a83a10a2a084409d83af0836418403d896f02ea03cc1ae800b02cd01ee353877d00f5084609d864d19c6084418942158c9a18e41dc837f0f2a08542c584a8903f01841f248199a1e1c7489f48158b964aca401c5030d290c1618286f489bb18bc3fc8803102a168c59184dd15bd205647d84dd120d200e317859b0b52238447e931b12111aae355859b0b522384262883c8d57200c26286aa901319643dc8763101214d435548098a6a2382403cb230b46241a402c59b0b52172c49047ff8a022daa37ac6f50ffd1aae3558940900720ec2d188a0900311c425944439866110c15c47ff929e168c5f347fb970e168c48f47f99a2e166c2d4850112411bd62cd85a912a51aae2d18bd6881f1bd420786f50d5624423fbc16902da011489947f18ba617c23c3c78711e90ae6239850505711f562f1858e8f5b11e429392248f0b18ec315867d09390c16182862d05251d9603d86a68e4f18ec21985648c5b11c47dd81410c5a1794224462d88e23e347dd859308ba1d92224c44f0fa90c1614981cf06090c2e185815b062508661768b8c839f193409d844900ef448c7dd812308fa11e43c28a77225608640d781cf00ee415431683e4860b0a4c22787270f5a18a41828fba8f5b0a4c393821b0f5a19343288461018605040dd93288e4f1eb414985931c12179439387d48d231a4493847d786aa0d5c06147ad8f5a446c94647ad8f5a0a4c10d87d68fbb018c14147d7896205043eac46101851eb688d8a768f2f242c2d48b268f1f14343b9849d09360e7c2c647738a1a11d4219858d0762128a211c77308462d623c6c1051d55057e13e815f0501) (ReplayFast.packedGroup 6 0x459a09ec4fb150503265418a7322d2275a052d0e500f715348f28856807705bc076816c802f0e9428685db20b20294696847508ee22748a140118a02220a000c651000a0c64008844f08aa117400081a300f6175400b80c900760ac423f81cd01ce04cc1f681c5095604f41a041cd8b4608ba01dc0c90022115423080050ca20c6400b916b0002384422e81a300f6175412a83cd090e09b41d4813303f607148598f0f1d12389c7828f1900760732136d2750c5e1fe42d1859b05221f1a064c0170022113c0d1807b0192111433982d501ce080c1d5805119e1032603d8345002211542308001089e068c2ea877d056a092439d9327002e00440d187110405005e008844f08aa117400081a300f6005c158847f03ba168c064822f85221372064c0010022117422a81a303ba1fe406441dd8752466a064c0050002472c008846108aa11740d1807b0baa03243558808819311c41a2861701360a0c12486450e3a032200bc07b002e0004008844f08c211540d1807b0baa1df414282b521160a6439d84a2839b0a2c86340c98866127c1cd84d70f2a00aa000c005091a0014215807b06b2068c2ea8011254a0a44328831908aa11842bd8255079a3dc40ee916b1d320324000869304da3d9c1448449040607340ea8f4f045e25f2224c3ab00a2128a000d16b1ee2175412a877d07f24b4c0238e2300010776002842b00f60d640d185d500224a94148865106323dc422a84610af609541e68f41046a112434986910d9e3bfc278827b1d3207340ee80c91e9e0a2c4be46cf80360eac278829d094511267b882550efa0a149698c4d000300047a7442b80f60044002848d068a118422a85d50efa091c21584488b4720143fd85c71296168c5f14487800a0d642d184871e9e08bc7b8467385ae1112246c64b091900060008e4a885719cc21541a3802211840d1844f002107de0fb9211255e3d82353c18308fa13a43148f3888fb060c275444588fe09a41354181868a009c00c853309aa091c0c080c2849f13ec4fb91691625073e7f584e8834701ec008824f08ba073c0d1428f85ae11f409e818101fd068e0028651063a175400b80e7003211140d1828e8957001443b41cf802201ec12780e7026a005c0028651039e0b5c25581c71a4e03bc02044ab85ae04d423e8f390955073e002801100f6175400b824f01ce0064222865106321a9c0e381cf1e3d1a9e002801100f6005c3288319049e039c87285d50032111411080bd0bce073c1ac8f571f023e6c2bf8486888b439442b911925a61b8c6a1424f80f6004412786f5000a005c353845d088a10ae21582ef8c2a0bba215c64b1e7209ac124842b096606dc0d8833c888b07140028651063a0a44222424f80f6005c002865106321bd4353824f027211f421584b1003606bc08e8fd28d4f175423f80c30bca1a9a339c24f0c5219ca353c7ed0b261554969815e8ce704e479c84b08cb313fc3ff45a9892a437a2d3c88907c901ee008845d00f6004432c85a68b37201c2cd85a91211196695583a919f615443ba919a8c8b20642388cf1041a0f9450e815302464882149c667242212dc5ef409f977612dc5ee407b80f6027c0e7407b813e004403d84fb08aa0a4a2e0c185204116ce0c29204852726a400291cb194e0a4c5a9870a8b4f027c37a41cf80f612dc0e7458f8c9611c41868ce88b0747b450b84fd141115ae54584b714f112362f585c10b1d093e325824e88cf13ec2808a68887713fc27d8a70882f140427d891c86ff0dfc4ba85c512ed0dfe2e485cd15190a46002843b0b521e5c148834b11e10b7e2e48bea8523240c2d48ae083ef199c54c409f8022449c04f412989fe1404532409f813e04a40fb85a909f614044dd8457134107de27d85011182115c45d4129802207dc2d4812908aa19148da87170e7244dc2808b0084f313ec27f8ba48253001427f84f50a0204a453e8d2d14d507de00881f704f213fc27a8501125624dc696891e84f3004422a82790522140446a42918c8213b433981f50ad6123435342798a02248a0fbc011000a140422a88e6813f027c36789c2813f027c0fb85a9138d07de00281f70c82004446188b1118e16cc162866708ce4c2c82088bd020a20c4901867d0b0507de00289750b5222ca04fc651000a0c640ff862f0d9e027c0fb82790b5228d48da81ef0e3e348c33b4279800a194418c86cf0022027c0fb829111ba252c162866720824c2c082892b04f220ea148c0050ca20c64367801106fe027c0fb81ff0c5e0b7c51d88d50cce262404887591d1e158420b83e707de236414888d70b4e1962148c4b718620a4216fc2df03ea348a0fbc1ff000a1c4c2d481f70dce29aa389c8cd11da239c0fa86e781223a3a1bfc1ff0e261c7c1bf86412006199c6918a3b03ea454a367c45500211966317870705be1ec44198eef08ba236a13cc2c5000a18bc354903505ba040413c85828b4f001446a809108e2160c7dd867d0f4231622c1c63b08e2185c7dd82ef026a160a1bfc1ff000a027c1bf80050b5207dc3a089d686ff233447688e703ea02447484129800a250c5394011802204a2149c62f0cb20dfc3d8419f826a048a01cc5c713f1004642e82930d9e176494380110a9a41ac2d3401190ba0a4c32880050632067c1a883591b321b3c2a6906b21ca1764943802b1e9a)))) (q (q (ReplayFast.packedGroup 6 0x195c3d887170c5e162439e84390eea0f6c46f81e903b9015e3d586670c8200440a280010cae1ec43db87af0e2e1d4c02b8b69091210e42e3879111be3f2c0f4803d141e4abc1bb40578c82000432b87af0e421ec438b8667002205142388589087217142e3805714122df440682c511be3f2c08184fd03d200f45ba891d141e07ac5bf854b082a082c2368a7e80af199c02b80010c82195c3d887170f5611c42c484390b8e170c03180110ca21304132858313f2237c7e59099063224340f4810105621cc467886cd0509099633380010c82195c3d8871708e216246e6843880af1eac320800104ca3b943d586670c82004400084330e2a015c57f47158cce130421785c716022bb42c1c0e7022233ea219cee50cce190400084328913190432b87b10e2e199c38a91610872160c00a8fcb09122e9238ac667096e3c2c21c8583002a1c523c8ca07096e2822132c6670cae1e843d884b7246e09922c4c4ed1ebe2e621bbc2c50e42199c405891b16da1e4408181eb0a9610542c4837714fd1eae32883190e351bd638b86410c5e343c89f810107123f2c6c286f48f2b199c3ca44fd9a1e44fc08881130746439401542658c5e1c1c13284fd15fd1e863338b0b15fa171c27c842e8f3700044ce842e8f2f171c4bf47958b8e13f421c477580021dd23c8cb6d0416246a3bac96908711dce297884d232d1c761a282d50b191aae1658773226919ce4f892af1619194e1a282d483db190432b87b10e2e199c31781ed1f9617146c28707071213d489f89ee8b1f199c35544db8cce18bc8aa44338b8a10ba16ac2d5049240541358008802f11cc84e8c3280231c74008801710be131c25f84c514be29d45438ad70a1220842198a6d264e0e2454984db1519005e00880171159103e67590571475005e0088641000219cc32b401180222184008871d097e29e438e84c5098e00440008017081e14249938a62881f04bc3338a5b08ce29a41d485c7089210bc31f8a84802f1c7426284c70022000400b8a6310420e243178ad70866472c32b8d850f62420453540178cce2a0c00b85c509da019421783890c7e1124542432b8f22277218dc065152100e6687913f02020e243c84017950617142c78c21241e2a12008c6670002190400b801100720c6c2e4842f09fe224a18dc6410002195c3d8871710964abc42242f38c82199c217403980021c7401c8011802e190433380010c5e0bcc00886570f6211c4097832b087213b418d849b09de334a195c5c90b8e2122008c2f3002e190400086570f621e2438b8471002243e48c3810107123f2c3ca40118c82199c00089c30872195c3d8862f002236141c4913f0637420427a888085e7005c32086670e3a000426384c505e60c6c2848821025e4c9c1ed84ef0ca610ba18dc6410002195c3d886670c5e04bc4cf831b21022cca18dd32709da10e2179c6410002195c3d887170f120bcc4108ceb071204048218fcb14690bce38e80010ee907b67e589f0802f1904000862f002e0c6c19587970cae1ec40f6908108ae21520f6c6410cae1eec39f87b10e521c5c46f8fcb03d2005444586390bb2103c957887f0a16018c7bc857b10d1005632086570f621c5c7e588df007a1ebc39082c505e61e6c333862f0b8a152464f8d8503da4bac21c87ab020613d400a47978c82214c4388787858a1b02195c641000218bc32b87b10f120cac8408855104204bc3cb432b8c82000416287db1c190c6e328831b038a000479040178e3a000400b8039897e2884320832a802f1e1c38e84c70c82199c00085090cae1ec438b8017104233ac993812f09de04043298fcb007210e200bc6410002195c3d887170f1218bc4108ceb071204048218fcb13fe005c37a47878e3a131425f864100021e1c1958a168f0f1c7426286410cce000432b87b10e2e1dd43c384ed0a1a10e42e38fdd14111dd626286670eea13b4286916108710cae162832a8f2f0e243cad04310b11e1e26284c7264e27f48d08fca8eeb131432086570f621c5c3c4847119d2126c08083891f96410c5144743849214ca339c7b10e2e19ca3a0cbb1125e1ab60f9918e8c87196c3d986670c5e190c7c5813d0d5a1c4447546ad8a9217140f98742844f19048c786ad044e474236fc7b10f121b7c82147399ffe3faa398cefd0562089c13e92d31e091c76328831f0e3700047cc47138baa02cc15f882904f91c4627d8f8a8e1726f48fd89a48deb420450546e797321c1a367c5c90b8e25c2321c64313a91aae2e493108d072b144c246739fba28ea207c63521010bc620782f0842717dc1094497866a125a1aec0dd0fcd0cd62a7835c844b18bc11242cd866a0b32322c4750f91123e27f916280d301a4247455b8cce32e2192c631064913de337855a81b7140406d426589ee099211bc667046d084e338821286f70ac41bd436380360d8a20ac6350829175e3358fb88b471714398459b89fa1c6a2bdc69b233d13c62eb857289bb175411f44ab803a025c029914286a700047c58353173d110e15c8401017e047c22144a38976131c449448d89f62ea21e1c02d078612ca243ca7309ee2a0a23bc4fb0a022e02224c64b08e20c3467844338a12163a215c6830d0e09f2148c1bb1a7d0a2628088628507236c25b88d684db13d45b3422f93aa12dc4e941cd89fe140450341a389fe) (ReplayFast.packedGroup 6 0xe4243822f252203a201cc4fb027a275427a803914f5032633a86428023004401e80150ca223e43d54011807a04bc01e8015000200440648a8300ca0e243bf40c98982065c2e28ad714b9004601e850d002a199c00880010cb61ec43dc86e90e2e1d8c7c585c506fe2a0c4eb90f90f1e11c40318101148e1dcc16a403d802a119c01e80c9002a15aa01ec001002a00f433381f70d9e3e2c11381011a1e33ec678838901b629542608a6881b7199c317824f12e629ec1f780da844f18bc38486ed010e27448c5895a83ef00040088015007a032411381f714d2130467d8a5483ef343c333862f0b8e1c2421781f70eb217ec67d8cf10712093c53d83ef09c6117a127c6670c5e171c38487590982104c52c42278cce040408881f70b8e29a426080e714a907de21780870c7e02944ec41ed820233ea064c001002a199c7c5865b0b8e1ee48868a68807b00542338015007a199c00081ed1f1603241178065080e021c24588e883db005401e8001032f199c4ee831b08e21924043403d8b8a171c5354015802a28ec00088df007a07bc32082c51c1a065c086892e832f005451d82c500021904706810119d6065a01ec01514760b140008641007a38340808197021a07b20cbc0151476190400086570f621c5c8c781e9058a3834080819703ee11dc76692af091907de00a803d032e28ec32080010cae1ecc1628e0d02021ec43aa8717231e07a411387b90ec6093c0fb8261000242620fbc5c3137a1bdc4d68ecd03ee0f6c260870a849f005401e8a3b0c82000432b82c51c1a04043d887170872093c8da8265255e24ba132c641002a000432b87b10e2e28ec01e82c51c1a040421c824f236a19a449d801514760b1400086411f4e3832127c9bd136e1bdc68789ac844f18bc4c68b1d0dee13ec5878ecd16063d941888091162e0c541c48418832f190400086570f621c5c01e801514760b147068101032e089c9578ceb1761089e16280010c82383408086570f621c5c1b992af03db33ac4d64197802a00f451d82c50002190470681010cae1ec438b81ed032e4abc87c8bb0832f00041b989bd0dee43e44d6408d8cae1ec43d98789064900f60cb8255002a1904008800114760b1413285590c721aac1278e0d011a142c01e857b0eed00f632086570f761cfc3d787210f621ca438b88df058a383401e834b06520d941138574811b190400a8001049e195c3dd873f0f621ba451d88df03d20b147068011032e099435585db021a2ea41b3909906920d2c1588acd068a0a1404680970fc605c484784d50c4e0e84045424f802200540cb8a3b04ca1aac16286410002093a132c01514760b140cb86410002195c70687b10e2e0994086874084cb19040008a3b058a383408090f8849f1b0458741978c82000432b87b10e2e005451d8197255e2efa0cbc1970c82000432b87b10e2e00542074197832e000400a8a3b11be07a432086570f621c5c32881ed049e4abc84c927b141e0ac418c892f04423d2a127c1ed002a000451d86410cae1ec438b8fcb020233c40318641032e000432b87b10bb2005451d88df03d21c5c7e581010022194484c82b1050a3134366923e83ef0ea42bb8625093d07b600a81ed05da00540008a3b0c82195c3d8871717121ab449141ed8c82000432b87b10e2e28ec7e5810103da068c0fb843883db190400086570f621c5c3c487b308e2343c6788589071210e41928bc8832f065c00a8641000228ec1628e0d020204346758b0e832f005458e8197160619040008a3b0cae0b1437b8e0d0f722c3c080876319f62bdc26091fa832f00545818b25002a172c280864114760b140008e0d085e040408691c31a1e2c3a02bcecd075e0b2c0fd8196802b015c0f68001002a093c13286410cae1eec39f87b10e2e4abc41f836684cb04bc32086570f761cfc4da424f802a015c12782bb08ae000417985c904ca25b2179c12f0cce10e4132882e857704bc22b86410002199c4df842f0b9226c2127c057002a19bc31c800100c6091412782bb04ca28b215dc00100ae0054328824f096e48ba13ccfeb08f238e2132c6410f0d093e31c866f00c609140978bad025e288446f81e9078e0aec5a3401580ae115c00080570c82195c3d88717049e005413282790b8a4abc51a4279849e005417942658002199c21c85c517690056417801504f1093e32086570f621c5c238850d093a1dfc08083891f96361451a423f89de20820f6c05708ae07b402b812f049e2c820f6c05708ae07b400086630cce190432b842f0f62171438b867283db000402b850d08e207b424e405784ca015c3338641000218bc11f86570f62105421984ff06ed10ce32080010cae1ec438b866708721e6c9578968882b190400086570f621c5c67581011f9625a490c843883db04040f6426584ca176432080010cae1ec438b8057047e07ac20a8795255e284a20ac6410cae1ec43178377a1022dca0f5c1eb1041099632080010cae1ec438b866704ca0ddc20a8795087217149578a0a882b199c785843886ef000432c8015039909962ea86410002195c3d8805710421bd40f5d1a903d508fe2818c310a3a3fac2c241eb8a1218ec031823f0af6040e1ac802c80af199c00087ab00ae040c4158b690871040e32080010cae1ec438b8471020613044cf85890871040e23886410002)) (q (ReplayFast.packedGroup 6 0xe767a984371eb1099e1598266815b0eb41ce80ad09291cc6283841b1bb91ca62ec91248e4f36f4929833a8e4318e4312861f0a9e0d3a28ad0e5005607ec24b434f8c9e14541a7802a815b04fc36180ad043d1c562ec855103f215da067c0cf0ef91b0e32786c28133026400c804d092d04ce2e881328e17032400a45bb88e619b431d85bb237505d62b8857300aa05d237cc3a10766145237ac9590b3e2fc2375c63110291b3e27d89448d9b041442746c385a64a4a322c1a90c8904de0a081368d83078c20341818fae060235bc79d04c10dde28083768d43036410340d581aa05aa32cc0bd017e179a2fdc62902e90cae19591d48b4316842c1c0292111105e27a84fb13650bb61c7858285d30a2400a841717190a262fd86a105d20a2400a8001082e0bb2144c001082e0054675823f02020a222fdc417002a196417480010bf50ba620b801505d11a8600a8417146917ee5da8475146902e60e280b88b0b018c1a342938526449220bc6c100221a842c286c32522105c35b45858b0a17ea361c58514251a863608585002217ec5098509000a1a8427a823f16f51a8604686a1010d1b068b280110b0a284c00285fb2522021c086891a8bf717145ca4563821a0b842b190d48b0b140400880050b0a1b0c2e5862f011a0e24360842f0bf618fc51c913f0bbe289c2878fd114751b06334913f144d161600880050b0a00142e592910d811b0e2e580110d6f001435b46c1811a0e4449946b7811a1abc04345858b9607342c2808c8d571ee4260910c811b18bc04685f90bee37c2341c5cd0b962582144c289010d11d60868087810e17dc3018e0c882b156420a40178a0a005a1cbc475072d0c9e33483268cc302c441b430b8c960c2a321c5050cc2343a2e1c4711ca510e625d864885db334c5c6870517b60bb43888439098a2a442d4d2ff114916161c88a2088bf084c22f842e871b0e441c68b468a970e442b6451d81b248f2070c6390cda11cc89f86f901c10056507801486a714c4393434f827e03e2149c04b0b85005600a820d80224bfc32a867d0886466a094c4710419022e1c4919a80472b342e38aba802b49ec00a80630bb2162c04580110c9e1944341832100460b3c187813f01ce128a045c6830ef2005403185d924f61a0c2c58651064200441a7802380c6176431c8757189a023c011808b02520a4a011c0630b16193c3318023036e496c84f827c869f18e403185d90776004432782cf0b520c3c1aa834e852718e4045804f02e904a63898c70802b04a45b48683000200545b486ab038a152a094c5d10c721474000845d0252161414941298c8618bc32d812906a514761dd851d18623fac1a346438cea1aaa1a9c3531f1628940868b9e852746e4149863f22ca28e43218bba852718bc32b8129085d005600a882b05251aae4ce864912d10a4e149842e8d071d8422080108ce7030482d46638c4a187c49c444388e2209c09ec3b5074604f221ac4351a1e44fc1be84428cab11c4674851ba5e6146a220c13b02450ad622082b48c9304346fa8fa50ca9190e08680868c57035c142461b8aba1d820b4c1b50185035699880d502d10cae25b832a8be7193c31584af05f600b22e1c407053202cc12945a98d6e423a1ddc69b077516266de91ee897f2c4c89b89b08947128c5a384bf10f916161ed84bb1339160e25d87de8afb1a0c56287968aeb140450044b9928a210425c893083a715740e9456b958e0fbc56c43658a020d921f6c6f307da0a022a5cd0d1f1513f644a83ef110913be62686c302cd138e5c58bcb07de2fa2135c26b0311130e5828b2b07de2c62246d0011855109e2ea80b3057a0a9c3be84270501122606f8464890f15742d443bd856238121c5c38b077911de31887cc88db0fbc2f9446793061f0c2ab41a3a286012c3ce4129834613fc09487b088bf17e41b2443b89fe26fa074c4ff01d110568af8b92849b02f41268414886706c469381b70679106619d835f082b0cec0d99014881f389c1bf8f18870f186c30c8386880f4c5413e438b880e2ecc1c5838f1715101e1c6838f16e10eee336880286ff0f4c78d437789ea13ec5ba43658c6245421a5c39b07c90cae25f889e825704ac76e4329a47212c2192c1f712a90c6e2688e6285e73cec375802a85ab038c95d83228597211c4d784bd109d0aee24d868f0aed09b626384c31289099602a83ba84c31434216414b9eae052c76c424f849e15fc2c08f90849f3d4c2be8f5c845f15043e5422784d21f020fbc92507de24f20f5c0c1220d065e7c88f5d0b023e7209ec55d0e6d04a6840826c81d313d45d140db89fe13d450a401788e6005c1be84ea802b18fc04f40118022005454c40398a3a11e47c64011802200e400a80db08ae04a206dc01108ae000400a8011007203a4333813d01b6171c4e88a5509764b4209ec45d002103a633380db0b8e115c5324039802a00e40088667000204bc6758821020213bc42880e90b8607ac36740e9810e277201cc0151522004422b8001002a004401c812919d620840808389065500e600080150072199c06d85c51521036e21785fd13ba4c2c53c4039802a000400886670072171401ec015152100e64ee87db010d004601c8011007a005421d83af09f644fc27a8a7a81933b3467281110226157201cc0110cea005400086510192) (q (ReplayFast.packedGroup 6 0x13402880bd01662cf422e86910e4e07240c38130818f466c1e38015209207745e0845d08760e245cb8bf30b8e28f408682c6810b02141e38015209218e48cd8761141e07741d686250c3e1864091855d252e04d407692c1063a42cc06b81bd1e96117425c8ebe810b0214023855d07c6437a051cbf1249a028a055c0250455029e7c78196810b0f8c04240a3852e3e0a042c073026a048c86f407fa49a3c5a039c0472241017e05982a30b2100fe0088b64806b00fc7a98f05006e3d5401a8eb9028a017c295853b0a7e3d5c7ac807300fe055c71e814d07ae3a4c95c908b0e9a3d443968d6680ff00dc7aa80351d7206c46748c311de613440a740739e0a18cc01f81ab038204ec01f405f9e0a00fc01b8f551ea60dd401a8eb9028a18cc7fa8e3d00623d5c0a683d71d264ae4053908b0e9a1c3c7a8872d256a122c20484cb22d60a2201fc03f1db200dc7aa8f5300be4ae40bb8f5680df111c928405f806a3ae407180371eaa0dd421881450c661d243a691b320120fdc8ca819d04fe33041718f591de63d3c2298c8d1ff900fe01a8eb91db200dc7aa8f5308620514204805f1ea210347498c4d1c7a404401f8ad50e9a1d4480486bd01460c8a02fc4091ea63c14319908b1d26017c71e83e3096201b629d923880bf00dc03f8f54806f00dc7498633087a107c04d801d080100de78283e7006e01b47ac81af0c6600d402f8ef309c23f1c0c487d101f605ac07f405f806a064475c4037806a00dc0398f50806f3d4c7ab805f00de3b641e780371eb501be7ab80351d720514319815700fa01247a88cf110e9017e7a98f57006a3ae40a283cd00e63d447ad848b006e3b640ab805f1eb24af43a6872d0322132c77980050361017e29d8ff4806f3d4c1b780351d72122c02f8037010a05143198d451a92038c0378f59035e031c8468c690156093c19182d5155216dc36a86dd05923d24387873303a207941e284ca818f122c01b87490e9a1c3c3968393099213e4208904480df1e4c80592bc80db38f40638f55006a3ae471e8031028a18cc21e806d022e11941e6806f0d66429c4448f571ea24af47a94117806a3ae4319841f1d26064420d8f0480db115c2958f57006a3ae471e8031028a045c03686b90e5a22246b48f50822f10f471e803502963f6c6878116829714ac7ab80351d7200c40a28f5107ba122c8de411786fa11748708d1b076e15bc5a0407386fa01241f1880e806b3d4c01a811700e6208208bc11708ae00d208bc63305323a4c01a815d1db2045c0a5839c82bb3d5c0398f51079e00d40a28c4b1c7a1efc35990a7257a3d640a5c53b1e09045e7ab80731ea20f3c01a852b028a2b543a690090e5a09fc2668ef305d203bc6f6407f9eae05140a640739ea63d5c8308e3d07ae418471e908b1d26014c0a287bf0d661ae4865872d00e6120c08e80ed01de0f5476c40739eae00d42958145099100d601a863300e6107c14c407380e60fcc71e40739d2601cc0778ef30b860f340a287bf0d66432c07681c280e7019c03f80731bda2d02039c14b1ea2170c03f8ded1eb60f347498f370ac211541749324806b00d40398e92806b3d6c319807f006a0db40a585c31c7a3d447aa8371079a0514063840d21a6158479b80511fe23c12039c04b00fe437401acf5502963d442e183cd1eb600d4025804500a23a4c71e8f371682158409240359db23d5401a81450b860f347a992b90e9a402413f8ef300fe057408b40359db2052c7a885c3079a01fc0a28e3d006a01cc35990cb04fe15a2039ce3d028a01cc3df867e8297170c1e6814507c638f47a988891eaa422c0a58e928cff3a4c71190951681170e7ab807f0f06474a2b4cfaf1de5106e7bd8ef2838709fc76c407f8c66070c03f92390b863c1203fc07f07ca0fce3d48f0480ff222403f83e31c7a070c7a98f5700a63d540a2814d1dfe3a4a03fc1c30c663d4c7ab8053028a47e45ff85691eaa3bfc749814d00fe38f20e1cf5303863c121eac27f1de5070e7ab81450efe10941d2841b1d263d54806814d1c7905760ae8f0482ef0f547ad414d87ae052e1ba8431219e1efa0a2c633028a3c141f98e3d029606ac0e183f31c7a052c7ab814d1d720514076817687e73c1433f853b1eb23d5c0a283f31ea23d6c7a992bd0e921c3c3d487fd1d724a8c79b467f9e0a19fc3d48eb88cff3d5c78281491fea3b62319c0dd1e09178615691e285d7326c64c869483f300141b941d383f207ec0e940ff8bc20de42da82eb01fd090630f906f0bb23d342b883a7084a19fc319807f266602cc12082808c67106c1dec02d0eca434404741998e7e1bbc1b583bd03310b1e31982c68807100c34a46c5848e0a0235fc01103791a9621f87228a634ba429892e7230a25aa298c94d25ce271216fc2df138d0d4600e866f22660d44081801d004e00a429886c50d7e0f4432e4351803a44cc337835b06a21a923c7c2ef05e51e3631c882c885f19dc45c842e8f0f1d7438b92eb0ac713fc2b144f189e200523bcc1fb03f200aa3bac4d706851dce1a38e2506851d562e8901e8ea7437c2a791108e7b015402791248bc7178c2cc43df8e7a0f441ef8e2a891f0e4424740af815e386a3a0c6351cb5129e325830c894b129425390008e7b3c9c1ec8e2881071754379862b01051cde1268189204110de43d878d1405) (ReplayFast.packedGroup 6 0x1d5423180950a8a17ac00885d1040e178471188ef12aa07dc0bc911300c61dca001c063068e025434d869308ba118c6c480cb08a21f3c22b86990ba218e48cf83790382050c2da81ab068617d431486d30022361c0bf80370005032e34c8321012a174422b86930d36117404c81bf02b2018c2c289ab1fee139c0a1925f019502662dc809881d7153c2bb4099a03e0ffa04ac5d10a76446c2b9407b8c7217441dd869b08ae114429f840280bb173c3544037a5b62212003c05d0036001c3438095006e0b3c12680fb0d2e112c10887d71fd22044026c64f24d900de0038697012a1a6c03d85070d0e174c02e80fb006e1a9c21681c7013201340ab40378a0e001c34d807b00ba03ec00e801b0d2e004404a868707f63fac1c1869d2042189c01b81ff01d618040a640fb816602c410840eb911e06ec81c40378ba6440401b857680bb01ec04a800701f6017203dc507000e1a6c03d83b1073e02543438473075e0e940a7802b09ae1a5c08781ff1e7241d422d9331111e17bc093824b1fd101ee0a581170036007402a80491112001c34b80950d36141c34386810cda1a9c2f6845b0bd208440e3807b1fd2055a03dc50724120a9419c80eb0b26155c62085072412137c386807a822f052c08b80290f79045e04a80070d0e053c0a585070d2e00ac1a9820107320e0408b82cf05de051208bc007012a1a6c34b86810a1e089438680110176045a0a7c0250b65052e04a80070d0e0e9c1d083b309ae052c1b185c1092d052e00383b30742135c04a86970d0e174c3bd8185005645b415685330896116c2f487d70b26004418c812481f7001c3438681012a03ec7f54127863201ec0ae8f3d1e8608e471a40fb88f2149c1fe869d09ae492c6da40078a0e0adc07d80950a0e174c0ff814b024e01540fe8bf5075e076c22b845520c2389426981ff0c7211e433690010c8e1c3491a801107d606f4003414b8a0e19b407d80950ba607fc1e090630d3a0e0c0a540378022384403d831917e2053c1058036829707fc71281430ee605dc037814a82ef18e48a6414383ae3eca093d0f1085903ee07d81270285053e0088a51152e276c4bc8a890c6a0acc2c791aa80f7004447789551192238c33385c900f5029e0538034828703ec398919a824f061424b40fb824e0fec0a180fb234a174c2f8845b034903ee0a780fa82bb00448248530829f0254085c10b129e147c4e340fb81f6049c7f583fd0d3a0fec0a785f508b61f5a0a7c1430ba603ec0938feb07fa1a7422a8211029e0d0c30e862707d63d0c32f881705e1053e3da814b889a17c20a1c1270a4e3faa093c0fb0a0e050c22d80bd0306049c35284e882870254283845708b608440a1814b038e3774198832f02ba086c326814e82bb1da40abc011029b0c642988efc829703ec33685070ba6025490086951fd20c6400885311a41050e33685070ba637740a1861506621a520a1c5d3012a116c22584550422050c0a587d7029a053e81d926c829b085c111414b812a1154008814b0ed20bc20a5c14b07d63d0a0a5c7690a61050e323864f07d6050a0a2c31902870bc400885311e85049e0c1919108f9045e8f4843b17c2474c29640ff89fe192207dc09501f6174c7f58fb30496049a07dc5d30a0e19b407d86950666377207dc6130a0e139423e844b08b612142db87f0812b03fc2e98507068a19b407d86950d4e480404a8247042102560108615068a174c1408243012a115c22582110fae180418c8cf281f7141c1a280ff0d4e1a0407d8097022e06140a1814508fe14640a583350ef1052e1a281430d0203fc28380fb0d4e09e40a2847f0a32025c08b84df0ba619b40a5864b0d75052e3368507068a480434d81430d0203fc07d80950d4e09e40a2888f1fd200445f8847f0a32025c18c82031c2200d40ec8303014d051628380ff1889050e07f85070d0203ec1a286a7012a091c62280c2822f0d1463a86290bfe069a07fc279068a174c283866d09c20fec07f81170d2903fe1a286151e7203fc847411787f609e408b852708fd049601a80a717e1045e08b83fd04f213841a285d3024a409c3bc815f048e049e2938210824b0d14142842b012e0924015411784f20ff41fd84e1068a009400c82d70abe3ce407fd01508b6120207dc507068a1a9c2e9866d0bda1b141084003837a000a071c17b0a5e1f8c64885110a260d9c1b5834d04c6315206bc1710692424a056c6250ade128203dc2c50d9e4c2c8f083691261004e03d8857209200d40568013000a2fc42c080e301f6035c74d40fb802601ec01a904910ae00145f8857f010a388c11885eb1ca1038e03d86c3018e08543bc864f03ae09448118e5681af01ec0428013000a00d41718559079a035c72186fb0dfa1d142d840d7802600142ac83cd2649004e056807b006a0b8c04283cd1c9e038c0098e9f01ae3da2056c08500f6031c361804d0aba049c04e83e48027038c0428e4f00f6215c063803505c615641e681d704de02b474f8f89005e1e9411381250d661ad47ba8f95216a1c3c145820f00260e54204875281c7038c0a0813b00f6021471186c30796050c47b8f2081c701ec32783cb061d035e40e87a480f718e406b854d018e075403d8085011e475c24a910081af031c70881d5015a437c0638e111b6207548348db90c4e4a043908ce3027e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bfc025861f0f021e12025c0090c76013c04192ff0096193c238853c80973084678867d00a23c1c1e484710ed63eea014d2ff0c7611c4327804f01060024014824f00960bc4040865c8097160c246402988e2013c31d80291a9e0024041804b0a1a0994041800925fe1e04678404b805218ec327800908e2400404183f5040500a697f80090106193c238861f0cfa00a42f1809b26021282014c00925fe11c433e80830102023c014930105f24be4250402980124bfc238867d009e020c03e8027010200a4336861f0cf619bc32780630b3237041738c6d050233ac25084210e9e012c400407d88e219f41fa861f0c7601f404d91cf2332098a04dc66d0c3e193c05a8d89011e178c17c82fd078501f633e861f0c9e11c441084a100fa4c042f1407d8cda193c8e791991bfa425c40080810095002697f800900fa11c428d800900fa2b5c041804f0c9e018c238863b0d1e19f428485051e0e026c32980f90aae069c7ef84a881f311c47dd8fdf0bbd01f656b8083009e193c03184710c7633a41188cf10db61a3c33e83ab0e5e1a7c126404999e20eac0154009801233c403e804f001233ac12784710c7603e433e850d1a9e0714174827100920c8478f84371e420f8471340f988e2002424e407d801211c455a8063009e00246758083049e193c238863b0baa03e4250867d02823c1c126801d23f208bc03e812681f30024041824f009e052c17880f88297193c31d84671e0d05061748b6481f3018c238867b0cfa1974250804900f900262ea82ff0012014e02982508137026c149404b811e447c0164009904205040318083049e44fc004876b0036012c022913b224a0a14849910506920bec8dc80f905d24b0c1bb87c7081e2be207cc50d0955020e041824f25fe0c82041c013009e09ac783854f0aa211c40bb85d9049e193c031863b01f2495409f814b0a121434282825d069e04f43bc858b010609bc025822a84df013c135847102ee18ec32780f9027e04f4678414b8c76193c027847104d605dc07c813f029604f4250414b84d618ec327804f08e205dc07c813f1e0e154492a811500a2052a135c67d264e187c83582410cda013c238863b093646a401682638be6419c047424fa5fe093c32a42518e5e0452127c64f263909362ab848d0137006c360404f8c4e013c96a804f05a60b4416786230c9e018c238863b0efe33c424d85a10d1e0a4a027c04f05a20b4c126802b0c4604f42c1839f059e018c389809a849b0b4c311813d05a20b3c03187570406013e16882cf00c60154027424b88fe0a1203ecf150c5601f2118c39b19e108ae17481c5064200d478c8efd1c4e3c747448229081a2492100c2011459089e2a79220837b07140de8eaa8323193c31c81910156070424a41d983b2075c1359026844b137c979913d0939083e1078118842f009400c903309ed085689f843a8423451456e420f88e20c32105c67708ee1c7c96f42018db22b720feca3b0002161a0fbc3350b0507962fe81db800a195a0e8c5470d5a07cc2cf8fe48347001c28686450e6a0ebc0d141c988e6416421a41c78682391c42141c383d204047668014824f0f7c093409981322092055c0190155069630c81a4833b14040ce419b89e6066a036c0dd00d907062aa8718837f18c419341a788f612ba0d2c6110cc506762e793228337171c209419985ea16220cbc3cd0595064640f917e830f19bc2a686390bb2439406582f3059e1e3a0c1c66d06a249fa0bfc62f085d05f60018b5c82f307a40cc415d8d0a498c39d415996ca2d5437b8b4682af09a415a85f0806f0d648a08345060600da0a7c43b08722eb2041c081010505361a282bd0d89052e029919a828b0cd428a404f809e1d5a02bc50d00ad050e6ea83d31b8d049e7978f2b07a638ba087c54908ed02660038738812b142c2d7400388ae18e42e88003077630c4031845124c9017e92d877c806f11142f840038d32017c34d8003006e1b5a02fc003006e117404a810f024e115c08b8119037a017c04c81bd02323ac204cc099052a444c75984d11d4d017e04a810f037a046402f80031c05049e2e88457203e043c04a803700061a6c36b8119037a3aba08bc4fd1155043e04a80010642000c7904099912a2e8425e8b4a812b174404c8095019749842b9409988ae11742e8869b006e000c2a185090cfa017c31c80950ae21a641dc817d02ce05bc18c830105ee1f0a04ac0372235017e22e803708ae000c2e886390d36066c2b9919b0c3e189c30c80490dae309201bc05f0a42174431c869b012a187c0918539222600dc2f892511c2a161201bc5d10c72025430f85390246444c01b869b0aa23ecc313846318260d0c2c2409588c6115c01b845d0a4647dc02f85210ba218e434d8573040e0ef429c80950be2304c04c40958ba215cc928809880f70044051405f8a42148c2e8869b0a9a192c22c85e500be17c201bc4630a42148c23f84570ba218e434d853700c6100c240877c8017018c3be40038a76174422b901f006e000c00585d108ae407c01b8003012a118c34d85f104e6304a01bc5d10c721a6c2a0807b07d24a0c2f84003806e000c065928e81f715ac5734099828603ea01bc003037e174422b86930d36117404c8095006e17c4113827301f71c943b9403780061a642e884570d26117404c81bf0196) (ReplayFast.packedGroup 6 0x45f407c805d13350456454813316c1040e03b8009000a196c0ed863f0206130408a862d1392013c5f3411596ba013c4cd410397b6027e02789c080ef001432d81db0c7e18f432891d30656027c09d807681f718ec800920d0ee2127a07cd0350f66079416d40e982fe17dc301910281bf42ac0b288ae819311e40bb408783fe0ba202bc05720962f5202dc05720922f5202bca27010e26e402b805b1799015e02b8b4d0192000406f8ba303da032400088df1502015c5a682e10e3e1eec32b863f03222f42064c08723e226e2043c001010e2f340648ba30dee03a206fc10d0dee0b840ef8dd28193015c0078b4c810f079c04388df17460024540405781be24fc8248bd50b5a196c3d8878900ae2f3451381f30b0e2f4a02bc93f20922f542d680df0cb61ec438b8057019207a48c78a268193015c49f904917aa16b406f865b0f621c5c00a8a2701fe3f745d180c9112d015e49f904917aa16b406f8a2700ae03fc1068ba280af41245ea80df03d2015c44b8a2701f22f4431f81051d89015e49f904917aa16b406f865b144e07a407c8bd10c7e1ee43b18b1b1d8a03ec08082b31372000c5e392d123f62e8c02b8b7a81f724fc8248bd50b5a037c32d87b70dfe08ec1048a810f621c5c36c8adb059e18fc8d140f99502153449f904917aa16b406f865b0f621c5c27881e9144e1b6456d80f922f62e8a07cc93f20922f542d680df01fe289a06fc93f20922f5425d85ad09822e8c5e38ceb1042289c080838901be00447078009137103a60018bc681bf000c5e64087a092120c5d18a27021a03a45ea80110fb200140ef80870cae19c43c387b081b3036412d825f1ac9036668c82591a39034674a837b04b63cf2058c43f02d102be19081190379026e508809112d5023602881150e5e0c72041c1e90e150206183809880fb06ec447407985d207a42fc8b910b960d9202dc1f90021013e00880050b9a0dcc02d81f1009e02341c4800503d2013c174877f05063e2c334866b11b2001c467405b802200141b985cd08be013e27d8a2c80970844516402f8012013c017860f00b500be0048319009e003c004802f007e003c8b88f19104210f423280d906fe389a017cf1b1e3a012c744804f001e00240318255010201e4017807d1c4d020667b806309b901e68fc8bff06be3c5c03c807da0ba054c06c832880f318ec713807909323c64207840d00222ce203cccf70bda3c3c790828d07b208e4863404f80120c640078009009633ac02780791046003c67892d91a1e06240984079896204e40d881ab063e04c2027cd0f19d6404c007923880970a748458cf0809345cc142400f80c6012c26e804f001e002418f804907522b5c03c81c51a2e33d400892c31466228c547810523c101e656b804f00e601f45bc8049001e002418f83ab0736071478f807909323aac03f81c500c6135c18f84331da205244574079801e002418f8cf500e601241d4806322760eac1cd8ad719d2045407880ef00f202fc8438f1d00fe13542618415241501fe1ac807e80fb01cc0248063001e002418f83ab073614146878643038a0454112852701e201e607e8d2700fd01ce0048010809f003c0048647062d0126007804919e2014408a80ed0352002461086851af20c7c41081c5227e2b5c7ec804f00e60d02027c31f038a004408b8f1c80933084342800f001235e4004800f089230843478ad719e2012406887dd0d92208489f81a91fb2034411580df0f4d01260318c210d1e2b5c67886850012003c224827d050a1b246268299053602c43f481c71af20c7a007cad700c611c430b8049184233c489f868f143a003c03c81290e2a013c52586e480f31a3c03182270b06013e5258284801f0124678800f02a60f92007c4710c2e2b5c989804918421a3c0048063001e33c489f8a1d0d0a3eec25884af0c8e0e1c38e829107d601ea024c04f073611c430b806300921d0c0e48ad72352012403e804f07520e24238861700960024031863b00f2078c2ea840680f30ba4323864b00f101261cd8471060a0e6c42d807d07360ea4238861715ae0024031863b0d1e12642038049026a3eec04182170102191c079804081071a3c8928253016605ca040c13500c611c430b8ad7051e13bc125407d809e0e6c1d484710c2e018c03e8fab0a6501f602583a908e2185c31d8ab10c96191c56b81c92352002402783a90712004403ccbf1249a0c6451e8f7f064a138c05780fa809f2b5c00488d300f201f40f5804e80fb0e6c469807900fa234c1cd8ad7001216341249217242a1f9203ec4710c2e2b5c004806319d21a3c2038c8d059a0a9c1b0824924f200aa03cc39b08e2185c025863b00f2192c7dd9001026a00aa03cc8d3075211c430b8ad70012018c03c8ce91a1e1a3c03e84b12226080c60e81d720da34fc3be407d9a1e33ac46984710c2e0024031852903d6080c70b81d880f302043c1800920d201f403c836d096201bc008812480fb02042d3807d09622fd40b6407d875211c430b82030222234c1cd804b0012018c31d84a500f9020604088d3073611c430b800900c633ac68780830962444c07e4083a28214a2040c3a908e2185c03181610f464334258844d07f101f636380fc809f41b469f8c71090209ea025c0090cde2b5c336867d184246a4081400988e2193c02780830012)) (q (ReplayFast.packedGroup 6 0x3672061c0cb019e300c061846f1802055460c40cf82422242065c0cb1851019e00f86390c760edc03340cb9ba2007c1ec8dea8193183430984a88187008460a868d0c6e18ec344846f180203b48ff8d7517fa0a14606825f0396065c22e801e817f02fc0618c0d045a3452061c233065902fe0108c151a3a08a46a040bd804203646298c4704ae313a02ac055004218e4346863b0d1207fc2c18c61077e1094024406780ce050c05e8701184502f61e883d9183d02de008924c804302dc0108637063218e40ff810b1a4102de30686150c6e02dc150829f24d902de010903d0c7207fc0858ce6807f14c4640401fa0922d9400f803f02fa18bc205801100721ec43688706807f2d9400f8001081619d401f8b5d002200e43d880b7147602f497589fa817b1b7c01c40b796ca00fc0648b5c807f000c00fc0b70de22d9400080cb16ba02dc21d801f007e0024305403f81962d7405b843b16ca00fc01c87b10e2e02fc30280c30e6a040405e82e0817f1bc405b401f91be070c00f40b796ca02dc0658b5d0c5e102c01f80390f621c5c38383db017e17244cb895f0dee04bc4ca40bf96ba2d4451d89990dee24645a181ef1d161cd205bcb6501962d74317840b005a00dc01c87b10e2e1c1c06785c7017e005455780b713f102fe09780be819f00dc51d8ab7228a1b6408081e92142005476683891686447409640cb96ca18bc205801100721ec43d980cb0d5210742e28a3b0f0e00245a140cb96ca1bc4064d3191231030e27d8996817f056450240bd83de2462055cbad253e2b72052c0390f6210ec051c62f0e0e19c433380e91475021633586030cce27943bb82dc80bb12ec02e406b81b601ac383407f9d2a034413b8e9680f33ed47db84d11df501a633492c680bf12ec07f40578e2e19ac36c86e68087194401ac035000600dc016862f0012008a01ac02d001228f401b8034804710ec93a8039002a1ec40f487170e0e080401187d31475008e00086d905c21ddc01185c7096e01e201ad27515d6038c4798bc0805b00dc87280a500ad004e01b90e50bb218e40098043017a02fc0dd8527225e00b4824805f0022493418c821d006a3e0c034854d01960bca034c65917e215fc7c2405f8c7205d4026854d043d010e00980030086153494685290cda0322021d04900be018c01b90e50bb201a400883590b16010a034c0090bb200dc03190e500be15e439e9125018e1094942405fa09207ec00990e50bb2017c03482230cf21cbc3c640698006017c3278013006e18e402686731bfa02ac0e9405f806e439402bc01106b20884021c3190145004e03185d90c4e15cc0f492d5006e000c824801306320f2c00486f90ede040c3be805708fe1eb402140578a4a010e02b80688027004c2ec862701964b542b98623006e4394001804300fe0b640a2813d023a04ec3b78085061206ec84f805e810b01840b280f30b3a033a03fc13501e20352021c0e7010a04d4078816a802700dc82483210086039c009808501e203dc0088359249a04ac4574043864200dc00181c50086004403f40438642002405786a30e3500de02180370c52187416782d7181500de01b83451e72010c00190e50cde17640c38727087e0d74294847f0606001c23c873b203e13ac68f81850642039c2b28e23108624641368f1e808700dc5fa804321ca0d1406186270a9a1c9a061c34521ca17642b981871b7a087c7f48e108087037c42b9049068a17640428043018603d414280110632081c5f89233014d037e0779049068a43942ec80f506322d04711816d02de07ec15e80df250e09d207ac66f21ca176431c80f481df412433790e50bb218e4077831901eb0b3c220817481df49dc0088958806f439431c85d9006e0b3c337911b02e900de8728037030e088201bc03722363d3206fc7e1258900de2ec818701f202cc05e8247029a00dc2a781f718e24b5201bc1fb00220d1433785d90c72135c3bc853301fa00dc07a80ef0d2e10a48b5831908aa1a8406f40f98022045c0c385d901f2055c34b831917e217a405340f9830e07ec1a290e50006176431c8419022a18a430e862705ae07dc96a80e702ba12cc07c87e122260cfa08bc345057a09a420c862921d1045620c86270c3a13da081c2bf21160a0207cd15706a5038e5cb85c717e5017e832805e80af00e43dd873f0f721d8c3d8876d0eba1c5c374843b00ee015c58f80f9145a27dc4f487ef096e038c3ef40f98db20782074c00501d103863348c0681871b2c9998578811317442b980030d961472043c007010d01e607f8aba80ef00e43d8862f0e0e19a402b405d89822eb201cc0e100720174002865b01f201dc22b8103094601e423184510186148c8914079859e0d5410d91de8073017422b80e101f2001403c805d0006196c01c8057020638740448b3b08462d8c5a381bf1571022625d8b73177e0e34044410380060024410881b05d103e602e8003000a196c5ae84bb098e16a45da40e188ba017203cc1db0c7e001402e800317ce17dc22b807880ef076c31f80050cb62d847b184bb06e62eec00489c880bb001432d81db0bee18bc03b8009020604bc10681e901c2130451689c1170a334c07c805c81c3040c03b81db0c7e001432d80e117ba131408a40e180ee040c10681e9025e00240ed85f70c5e06440708b3b140a) (q (ReplayFast.packedGroup 6 0xa401b8015007a25a437b899e807b00dc00880390f621d7422a8007003e016c25d87f5021a27cc51d4015805200dc00880390f761cfc0028015008e12fa00ac011059e00a401b866f006600e43d88717002a25a44ce81e905c204047838c7f0c32154405685bb0d261cda019c01100721ec401880290c5e00cc01e801503d231fc0528057008215d41bb866f027a44fa020c03901461ec201ec01100721ec4317803d00ee1c1c0039274807b00a4018801100721ec438b843b0e6a011c08084fb009500ce00880390f6218bc01b804324ea1c1c097843a8063000c014c031005200cc00840318062010427d84f500b608fc5ed403380721ecc02087050c5e0b7c3544031800200c4019845d007900c60208bb4805300040208031176a00cc22e80288067010400f805f146900a60208bdb007a00a4260803280530104000803d17b61c14388821915ae00a201ec041111900a6014801080630104004803c800b00c400280010c5e165c4ab88cb0b92163c35887b10c8200e44784031806200dc0394031800a0104472806b117e01ac02088e511f600c447680390f621c5c8a2810525fe20ea035c8e500d6004401c87b10e2e240c041c6d903d20832035c8e5000a1bdc4994005800a01cc03580390f621c5c0428087145a012c56e81050db2020c4214087800601ca042c00500e601ac01c87b10e2e000c0558a2c800b01cc03580390f621c5c0028003145a02140a78bad003e043417081e9018d0216039800300d628b401c87b10e2e021417481e905c20404337844319e1021602380738082253a035c06b0006251a035c041006223b2020c011010e0044039800500721ec43c4806b03d2161c0208b6f000a084c01c87b1008218bc2e58cdb015101ce00280390f621e2403581e90082025c509800500721ec40f482130f0d01ae02082e8809f06645684041808218bc008800500721ec43ae8455003e013c337834500d601cc033800700ba016c17680850b8a2efa042cd0924221c1a035c01100820024020804f09da01bc21d404f80220104004806b013a013c00880390f621c5c0208009010a1e1c5df409d802200e426d87b0810f0024020407380e60102035c457087501a63dc8763144212dc937404f80d2004401c87b10f1228ec2e2800520860e240278007042a027a027c0390f66013c02d406980d6004451d85c50082176c285807d00de01a2035c063008101a601c87b10c5e0024035404f8c5e03845164041802200e43d8804f00d2027433586eb016e2b5c00f84fb0081013e034852b009e021c4c3409d802200e43d8875d0e2e01a4295804f000a021c4d880b1013a2572058c01100d214ac02780390f6226c438b929f12d9027e31789e50e0d01a604f80690b8a17344e640698162021c1a3801100721ec405e862f00d102f6336806680d301a402d40b1802200e43d887170f121ecc00282e903d2084c05b85cb0ace15b4303839105b602c40e68eb512c502c62e5862f016102de008800505d207a410980390f621c5c3c480870ab202dc2b38d3d0c0e0b6c4b08a0d1d6a193490c8553039902de2e692cf0d0502c61c483111c7e016a043c01100721ec438b8789000a156404382e9138607a420281fc810f021c22b805b0cd2004401c87b10c5e013c20b87070b8a2732043c559010d02a60e68706813b158c27f8474812f172c2a54017802e0c5204ac01b012e1ca2010c0210949020601085ec80fb00841dd406f804215ea033c0210489018601091d680ab008425a404d80421502024c0210c4a17ea023c037010217440d183af0e6a044c35b404180221aac01c403f80420252019c00f003d00c617180108043034401886890d1a00cc01f863903fe011c6308613004201241f8860d095a00c401986890d1a00fc31c81ff008e31840eb83ed02c2008402483f1019a11ac030860d0c2a114c1898040807f00fc2378deb007e01340198031004218dc31d80551b1634cc11a893111c6042445781631a0d0156237803f8c76015408c868900421a340338285009a18e431b803e80cf0154379803080ab00cc018815b112101360198031009a058c31b8320809b05440264041806200cc0ad863700810136019868b0d1a1a04344804d00020baa026c0310c76058408c4033806600c430686130152054c25740338062183431d8613015221cc08d40318062019c06480210d021a242f8843f08ba118403e40318062033c30a8637009a030a018c03100ce1a2c30980330b4e13aa019c6890042019c22e86810be21854018868d067a033c064874f016d00c606480310c1a184c2df40318062019c06480210d021a242f88461055202c2018c0c9036a184430680cf0b2a1a2c31c86150d1a184c068806f067600c406c80210d1a1a24606827d019500c634686150c221834067859501920344037833b01aa0324033846101620a1c22a82e508ba06d406783cd004218e434686370c761a2402a815f017e00c404e80bd218e230445e88c9096e362a018c0310066047c64040d99c2e204c0c740d587ca019a068c0210d021a242f840cf80ce117423080c9087e008430686810d12184c25781b92516223a05bc637016d032e31c810a80fb0abc03e40c386323652033c0cb0186115c03340cb8c1a032c309801f01860f5c257846f0c7618dc3518c8f02aa) (ReplayFast.packedGroup 6 0x3b4243400b88e200647dd85df0372002c6758ce9010a113c04f400b8032177c2388fbb0372192c0049049019618c456b800f0152129c07682050c2e11741a583e5089e22241c48499001601ac00b838480334124063800915ae003c05480cb00b600f2004d0490012006400d801d076a1e2c0948023008a007c0048019004601440ee401f838a0ed41908f191c4e007c78d4023803200241da8cf080334bfc064802325fe006467580b880331cbc0d0400980a61a143b48053001219f4327847101f6014c2868009015244ec042866909da1a4c01481710e121bb400c82cf004e4bdc3978f3925c5009e06481950326041404d4019810a136404a809d25ee006401381b3064204da014c0530a1a00240149017014233c2014c0090186014c28680090152032c04286690a1213b4349803300521d04357802a806702a489d866900aa00cc167833d202a0d2411e80c500e500ce33480430066099c04b4055815205ec74385d70135014e674805518420aac0294055807a44ec02a800900b9015601f80cb08e217340fa876700a90106086804080b7012c0e8806080ab0294354403b821a00f2002c06900be07bc00240259cca0c6c7104023820a00f200bc05b00a9002e00a85490cd200fc23b870300161d2c0cd400d8712008c00680a307560e6c0308461089e2b5c22e80cb20c2422c0128017015207fc01d8c4900ae024402e403b807e18c4381802b0e96020c0ce8028805718c41054017804a00fc0658017038200ac0c080ab002a02ec0874025819607cc01e4017807e0c64012802b04062d0410e86e325a6180413d807f007602ec0528029017a005a012c319011e0bbc012869e81470034065803181460182006c0610006008c95383af17fe47e45079061019a19941858e5d001a1faa011d049018e018405f80b10752032a008c03100464cd400840cfa092018200fc3d3003d02de1eb801e8163169400f40a38b56007a04fc4cf0a510276267818a812b133c0c6405b830a016a042c50500b501f6281805a80ef07ec04a40498c420122016d049005901ae6ee852880cb13cc236404d81ca035c9904035806a02ea01fc04d007e08fc27a805a809b13fc023403f89f6013a01cc0650029005e01491e10071002e04181f50109001e20483e707de016c15c8016800300040058071000200dc0174001868a1754000803f04fa0ac4003800b0692005401b80bb00d500fe00581e9000e0d2400a8037014a02ec0659053087601342cd807c800f115400f800b016d00060058349002a199c01f8007013e016c03b803720a6032c2e2807d08d202c400f80a30b4602740008a2c8163115401f409d81960e3c051872a80ef2b5c058801e80e701dc990807280fb01f45d6403f806e02ec01f82b1002a002c1a4806b8cce44ec04e804d01961aa47eb875f00d6123c0178b128147032c2d58060807f005419b823d001600fc01b80cb0146016c04e82371f9e17741f3873b1bb9028e01f8037017644ec065800b002a08f41a484cf0146199c996804c807f002c01f801f016f0d24058c00700b6027c00a8667006e01c4065913b0b8a1aa481a875f016228b45d68001071e4352058d13b0196432403ed321162501363e38076807f115400a8037019615242e2913b066e0a9c11e800b013a005433383490ab633bc2ee873b08c21a940e787c7016d002e026800b0baa0d1403e805b0006032c33784dd00de1a6c01f8661047a005422e80b10e7617748ba879f0eb2066c02b400b868a19bc26e869b007e002c0268357036e0c64001845d01620edc3fb8f8701924cbc35f8119020d01361a2806f084e145a005c1ad0016033c851804d1e65033e3cc800b819e175406e845108ae124400540cf835a413a066c003209d01362ea83450099026602b850d008d020603880cd005d01c606680150196171489d8667000e027c3818747010201c41cb8098810314348458c2080e314341a2866f0baa09840408070819b04bc01a4001800228da065c00117d902be00080ae8137000404d40c9800222ba063c00117e1030e0008530817f000437a40bd80021b3205dc001258502de00084c2816300041c540ad800202ea055c001028d02a600080d2814b00048f440a380022de204fc001230502760008fbc812f0004555408780022dc2042c001134d020e0008a1080ef0004582407380022e0a035c00113e901a60008a1e80c300044ac405f800226ba02ec001139d01660008b2e80af00045cb404f80022f82025c0011535011e0008bc080870004563404180022b3a01ec001147900e6000897880670004480403180022492014c00112d5008e00088c8802b00045f940118002238a002c931000300c40148033002a008c0008011025e28b40348038800300a40188033002a008c0978015000200c456e80290066008c002803d0482439400880390f761cfc32886f716260d9c0a2834900320b4c02480630c9e018409f926d12de013c0d24001805200c40198015004619d400880390f721d8c3d8871700021b640f483c7003e017429a814e807b004401c87b10e2e115400f803d008249143d88717253e26c2020c00100be26042e48acc807b007c00880390f721b843d887170e6a020c0808add00b24bfc4374023802200e43d887170c5e010c2be89690106008a00ac0330062)))) (q (q (ReplayFast.packedGroup 4 0x32c01f802f0efe0e2401c4009a092030c003c00f19e20ed42e89287001e1cd4675800b209200246748685010a003400b856f0112001c325928d0b7a027c0d79258800f003c674868500161cd467585d1250e0ed404280092092003400b856f0112001c0b3806d0961001e005800f19d6174494383b519d2021400490490e6a003400b867d026a04e400c800717fe12242f3873a800f021497186850ba24a1c063856f011219a434983b50712120c8038779204e00440588755002a026403c8025000e02dc7d640198042401c04f40178ec215440cf81232236401c09c809e801b0c7c006400fa09211c400780170032000c24d808d001b07140068f208033005c0078c2107460444005904900120c6400c80c1016a1de472e82c12662388c0674019800604bc005801b08ca00240058139025e412418c8019002e003c61083a30222014405992170b1a39743aa885700f600840eb86c70ee9006e00490490632000c00b800f18420e8c00584b1003a163405981d50036031c2f380a6803b4cc463c816c802f005c41e401b88e23eea00cc35b0305005e00b80ed076a186a00bcc21001f0024238868f0932003c15d80eb0c3215442c6820e801f003c07684990d1e0144049400f8246126434785708017002c67d92ab03ba01d42a880512172) (ReplayFast.packedGroup 3 0xd14000806700e10006000800d059e090c11e801902e200dc06580150b8a0294318803f068a19bc00d86770dde00f400584dd0101002e01f800b0325006e2e28064801b00dc0658015014a00fc01e8007001217140064019800e00fc01b80cb002a1714000803d068a0cf41618631014a19dc38f800905b9005e004800c801f0024026400da3c2012a002c03d001a003c01f80a5000a004600a85c900b9001631a80070e1241043a0875b0c1207a4002808b0925003e01f80c3014a02b43a0400d800e0022005c10d010d002601d8046800f412400380cb001600c4824803f000e032c0068009200a0052006d049000e)) (q (ReplayFast.packedGroup 2 0xe00180cb0b8a0052001c011000600dc0578013005a4394031807700923362000c001001a0204005400d80fa01ba005c04f001600dc06580150b8a029401f80170079002e02c8037019600542e280a50c62003a000c037019600542e280a50c620d14337801902e20004033800b009e0024072400b8cde) (q (ReplayFast.packedGroup 1 0x1400080ab20a600f42ea803f00061aa433b903500120104170806302f10026001803f007a002477340038016000c2e7805c8007000c02b400b806a) (ReplayFast.packedGroup 0 0x824800700b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32493 : (runProg 6 (evenMask 217) (s32493,get4 s32493 0) p32493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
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
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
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
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h69 h78 h84 h90 h96 h99 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4417 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z913 u84 84),(R Z5358 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5958,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z2943 57),(R Z6727 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z191 u84 84),Z4851,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1126,(R (R Z5487 u63 63) u127 127),Z1126,Z1126⟩,⟨(R u121 Z2128 121),Z6114,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),Z6898,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,(R Z5113 u84 84),Z440,Z440⟩,⟨Z1377,(R Z5602 u96 96),Z1377,Z1377⟩,⟨(R u62 (R u14 Z2368 14) 62),(R (R Z6324 u16 16) u99 99),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3517,(R (R Z7407 u16 16) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z637,Z5225,Z637,Z637⟩,⟨(R u65 Z1695 65),(R Z5734 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R Z6496 u28 28),Z2623,Z2623⟩,⟨Z3762,(R (R Z7737 u28 28) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4650,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5381 u63 63) u90 90) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,Z6000,Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R Z6777 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4889,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u71 Z1163 71),(R Z5511 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,(R Z6176 u16 16),Z2187,Z2187⟩,⟨Z3322,(R Z7038 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z493,(R Z5143 u84 84),Z493,Z493⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z5637 u63 63) u96 96) u127 127),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2432 107),(R Z6362 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3572,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),Z5262,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z5766,Z1744,Z1744⟩,⟨Z2674,(R Z6546 u28 28),Z2674,Z2674⟩,⟨Z3818,(R Z7791 u108 108),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4766 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,Z5419,Z1044,Z1044⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6040,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3022 57),(R Z6816 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5066 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5536,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2259,(R Z6228 u116 116),Z2259,Z2259⟩,⟨Z3373,(R Z7141 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u107 Z538 107),(R Z5172 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1498,Z5667,Z1498,Z1498⟩,⟨(R u104 Z2500 104),Z6406,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3620,(R Z7522 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5297 u63 63) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1764,(R (R Z5788 u63 63) u127 127),Z1764,Z1764⟩,⟨Z2744,(R Z6604 u99 99),Z2744,Z2744⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4812 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,Z5452,Z1089,Z1089⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6076 u99 99),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6870 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z387,(R (R (R Z5084 u84 84) u90 90) u117 117),Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5576 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z6284,Z2336,Z2336⟩,⟨Z3437,(R (R Z7253 u28 28) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z586,(R Z5197 u90 90),Z586,Z586⟩,⟨(R Z1605 u127 127),(R (R Z5701 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2576,Z6446,Z2576,Z2576⟩,⟨Z3712,(R (R Z7616 u99 99) u116 116),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z853 65),(R Z5330 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,(R (R Z5852 u63 63) u127 127),Z1838,Z1838⟩,⟨(R (R Z2850 u56 56) u63 63),Z6664,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4510 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5366 u90 90),Z917,Z917⟩,⟨Z1924,(R Z5970 u16 16),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z6741 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5492,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2149,(R Z6130 u28 28),Z2149,Z2149⟩,⟨(R u126 Z3204 126),(R (R Z6936 u16 16) u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z456,(R (R Z5122 u84 84) u96 96),Z456,Z456⟩,⟨Z1388,(R Z5609 u96 96),Z1388,Z1388⟩,⟨(R u126 Z2386 126),(R Z6340 u16 16),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,(R (R Z7421 u16 16) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z5235 u96 96),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1712,(R Z5739 u117 117),Z1712,Z1712⟩,⟨Z2637,Z6512,Z2637,Z2637⟩,⟨Z3776,(R (R Z7746 u28 28) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4694 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,(R Z5397 u90 90),Z973,Z973⟩,⟨(R u104 Z1966 104),(R Z6014 u108 108),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2963 121),(R Z6785 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4897 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R Z5517 u96 96) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z6188,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3327,(R Z7064 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R Z515 u43 43),(R Z5150 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1469 u30 30),(R (R (R Z5646 u63 63) u96 96) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2451 u127 127),Z6370,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3591,(R (R Z7464 u16 16) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5267 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1752,(R Z5770 u117 117),Z1752,Z1752⟩,⟨Z2681,(R Z6560 u28 28),Z2681,Z2681⟩,⟨Z3833,(R (R Z7813 u108 108) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1054,Z5426,Z1054,Z1054⟩,⟨(R u104 Z2058 104),Z6047,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z3048 121),(R Z6837 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5071 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R (R Z5541 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2264 u43 43),Z6244,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3385,(R Z7159 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z550,(R Z5178 u84 84),Z550,Z550⟩,⟨Z1553,Z5680,Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z6411 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,(R Z7568 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5306 u63 63) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1790 u43 43),(R Z5824 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2781 62),(R Z6624 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3877⟩⟩,⟨⟨⟨Z156,Z4816,Z156,Z156⟩,⟨Z1103,Z5457,Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6092,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6885,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z5092 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1358,Z1358⟩,⟨Z2345,(R Z6296 u16 16),Z2345,Z2345⟩,⟨Z3452,(R Z7279 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5204 u90 90) u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5710,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2584,(R Z6456 u28 28),Z2584,Z2584⟩,⟨Z3732,(R (R Z7650 u28 28) u116 116),Z3732,Z3732⟩⟩,⟨⟨Z864,(R (R (R Z5339 u63 63) u90 90) u127 127),Z864,Z864⟩,⟨Z1873,(R Z5858 u117 117),Z1873,Z1873⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6672,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,Z4197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4562,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z5371 u90 90),Z940,Z940⟩,⟨Z1943,Z5980,Z1943,Z1943⟩,⟨(R u121 Z2951 121),(R Z6749 u16 16),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4866,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1141 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2159,(R Z6144 u99 99),Z2159,Z2159⟩,⟨(R u126 Z3208 126),(R Z6955 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z470,(R Z5132 u84 84),Z470,Z470⟩,⟨Z1392,(R Z5615 u96 96),Z1392,Z1392⟩,⟨Z2403,(R Z6346 u16 16),Z2403,Z2403⟩,⟨Z3547,(R (R Z7437 u16 16) u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1729,(R (R Z5746 u63 63) u127 127),Z1729,Z1729⟩,⟨(R Z2661 u116 116),(R Z6528 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3783,(R (R Z7753 u28 28) u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4751 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R (R Z5404 u90 90) u117 117),Z980,Z980⟩,⟨(R u7 Z1990 7),(R Z6024 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6793,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5057 u84 84) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,Z5524,Z1182,Z1182⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6200,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3341,(R (R Z7078 u16 16) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z520,(R Z5155 u84 84),Z520,Z520⟩,⟨Z1479,Z5655,Z1479,Z1479⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),Z6380,(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3610,(R (R Z7475 u16 16) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5276 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z5775 u117 117),Z1756,Z1756⟩,⟨(R Z2692 u56 56),Z6572,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3859,(R (R (R Z7828 u99 99) u108 108) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4785 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5441 u96 96),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6056,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3071,(R Z6847 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R Z5550 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z6256 u28 28),Z2310,Z2310⟩,⟨Z3413,(R (R Z7192 u16 16) u28 28),Z3413,Z3413⟩⟩,⟨⟨Z573,(R Z5185 u84 84),Z573,Z573⟩,⟨(R Z1578 u63 63),(R Z5689 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2542 121),(R Z6422 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z7589 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R Z5316 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1821,(R (R Z5831 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6638 u99 99) u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3947⟩⟩,⟨⟨⟨Z164,(R Z4828 u96 96),Z164,Z164⟩,⟨Z1110,Z5466,Z1110,Z1110⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6100,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3181 62),Z6889,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R Z5590 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),(R Z6308 u16 16),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3491,(R (R Z7303 u16 16) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z599,Z5211,Z599,Z599⟩,⟨(R u1 Z1666 1),Z5715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),(R Z6468 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3739,(R Z7688 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z877,(R (R Z5346 u90 90) u96 96),Z877,Z877⟩,⟨Z1885,(R (R Z5868 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6700 u108 108),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4586 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,(R Z5376 u90 90),Z958,Z958⟩,⟨(R Z1950 u40 40),(R Z5990 u28 28),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 Z2955 121),(R Z6760 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4883,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u7 Z1148 7),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,(R Z6162 u116 116),Z2180,Z2180⟩,⟨(R u126 Z3302 126),(R Z6992 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5630 u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R Z2425 u63 63),Z6354,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3566,(R (R Z7445 u16 16) u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z5254 u117 117),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1739,Z5761,Z1739,Z1739⟩,⟨(R Z2665 u99 99),(R Z6536 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3801,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4761 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R (R (R Z5411 u63 63) u90 90) u127 127),Z989,Z989⟩,⟨(R u7 Z1996 7),Z6031,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6804 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5061 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),(R (R Z5531 u63 63) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2255,Z6212,Z2255,Z2255⟩,⟨Z3355,(R Z7097 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u107 Z526 107),(R Z5167 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1490,Z5661,Z1490,Z1490⟩,⟨(R u104 Z2488 104),(R Z6394 u116 116),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3615,(R Z7499 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5291 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1760,Z5781,Z1760,Z1760⟩,⟨Z2735,Z6592,Z2735,Z2735⟩,⟨Z3863,(R (R Z7851 u108 108) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4793 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5446,Z1079,Z1079⟩,⟨(R u104 Z2071 104),(R Z6064 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6859 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5080 u84 84) u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1282 u90 90),Z5564,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2325,(R Z6268 u99 99),Z2325,Z2325⟩,⟨Z3427,(R Z7217 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z578,(R (R (R Z5192 u63 63) u84 84) u127 127),Z578,Z578⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5694 u117 117),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2560,(R Z6436 u108 108),Z2560,Z2560⟩,⟨Z3677,(R Z7594 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z845 65),(R Z5322 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,(R Z5839 u117 117),Z1828,Z1828⟩,⟨(R u126 Z2816 126),(R Z6650 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4010⟩⟩,⟨⟨⟨Z185,Z4844,Z185,Z185⟩,⟨Z1119,(R (R Z5472 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6108,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3195 126),Z6893,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5108 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R Z5596 u96 96),Z1372,Z1372⟩,⟨(R u62 Z2362 62),(R Z6315 u16 16),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,(R Z7366 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u14 Z606 14),Z5220,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u1 Z1677 1),Z5730,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2612 u116 116),(R Z6480 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3756,(R (R Z7716 u99 99) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z897,(R Z5352 u90 90),Z897,Z897⟩,⟨Z1897,Z5918,Z1897,Z1897⟩,⟨(R u57 Z2939 57),(R Z6712 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4370 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4418 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5361 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5962,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z2944 57),(R Z6733 u16 16),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z192 u84 84),Z4853,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1127,Z5488,Z1127,Z1127⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨(R u126 Z3201 126),(R Z6899 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u14 Z446 14),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1378,(R (R Z5604 u96 96) u117 117),Z1378,Z1378⟩,⟨(R u126 Z2377 126),(R Z6326 u16 16),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,(R Z7412 u16 16),Z3519,Z3519⟩⟩,⟨⟨Z641,Z5227,Z641,Z641⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z6500,Z2629,Z2629⟩,⟨Z3763,(R (R Z7739 u28 28) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R Z5390 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1961 104),(R Z6002 u99 99),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2960 121),(R Z6780 u16 16),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4892,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5513 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u108 108),Z6178,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,(R Z7043 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z496,(R (R Z5144 u84 84) u117 117),Z496,Z496⟩,⟨Z1447,(R Z5638 u96 96),Z1447,Z1447⟩,⟨(R u107 Z2434 107),(R Z6363 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3574,(R (R Z7454 u16 16) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),Z5263,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R (R Z5767 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2675,(R Z6548 u28 28),Z2675,Z2675⟩,⟨Z3823,(R (R Z7799 u99 99) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4767 u63 63) u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z5423,Z1046,Z1046⟩,⟨(R u71 Z2018 71),(R Z6042 u16 16),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z6819 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5067 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1235,Z5537,Z1235,Z1235⟩,⟨Z2260,Z6232,Z2260,Z2260⟩,⟨Z3375,(R Z7148 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z540,(R Z5173 u84 84),Z540,Z540⟩,⟨Z1499,(R Z5668 u117 117),Z1499,Z1499⟩,⟨(R Z2503 u108 108),Z6408,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3632,(R (R Z7529 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z806 u78 78),(R Z5299 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1787 u43 43),Z5818,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2772,(R Z6614 u108 108),Z2772,Z2772⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4813 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1092,(R (R Z5453 u63 63) u127 127),Z1092,Z1092⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6078,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6872 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5086 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5577 u117 117),Z1341,Z1341⟩,⟨Z2339,(R Z6288 u116 116),Z2339,Z2339⟩,⟨Z3443,(R Z7261 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z589,(R Z5198 u90 90),Z589,Z589⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2579,Z6448,Z2579,Z2579⟩,⟨Z3713,(R (R Z7628 u108 108) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z854 65),(R Z5332 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1857 104),(R Z5853 u117 117),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2857 120),(R Z6666 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4134 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4515,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R Z5367 u90 90),Z926,Z926⟩,⟨Z1930,(R Z5972 u16 16),Z1930,Z1930⟩,⟨(R u57 Z2948 57),(R Z6744 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z6134,Z2151,Z2151⟩,⟨(R u126 Z3205 126),(R (R Z6939 u16 16) u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z457 14),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1389,(R Z5610 u96 96),Z1389,Z1389⟩,⟨(R u126 Z2388 126),(R (R Z6342 u16 16) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3531,(R (R Z7427 u16 16) u99 99),Z3531,Z3531⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z5241 u96 96),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨Z2652,(R Z6518 u108 108),Z2652,Z2652⟩,⟨Z3778,(R (R (R Z7750 u28 28) u99 99) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4706 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z974,(R Z5401 u90 90),Z974,Z974⟩,⟨Z1968,(R Z6016 u108 108),Z1968,Z1968⟩,⟨(R u121 Z2964 121),(R (R Z6786 u16 16) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4899 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z5519 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z6192,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3328,(R (R Z7072 u16 16) u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z517 u43 43),(R Z5151 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1470 u30 30),(R (R Z5648 u96 96) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,(R Z6374 u99 99),Z2454,Z2454⟩,⟨Z3595,(R (R Z7466 u16 16) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z736 71),Z5270,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1753,Z5772,Z1753,Z1753⟩,⟨Z2682,(R (R Z6562 u28 28) u116 116),Z2682,Z2682⟩,⟨Z3835,(R (R Z7819 u99 99) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4774,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1060,(R Z5427 u117 117),Z1060,Z1060⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6048,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6839 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),Z5543,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2266 u43 43),Z6248,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3386,(R Z7167 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z555,(R (R Z5179 u84 84) u117 117),Z555,Z555⟩,⟨Z1554,Z5685,Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z6412 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3645,(R Z7578 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5308 u117 117),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1791 u43 43),Z5826,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2789 62),Z6626,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3878⟩⟩,⟨⟨⟨Z161,Z4820,Z161,Z161⟩,⟨Z1105,Z5458,Z1105,Z1105⟩,⟨(R u57 Z2093 57),(R Z6094 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6886 u16 16),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z5095 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1359,(R (R Z5586 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2346,(R Z6300 u16 16),Z2346,Z2346⟩,⟨Z3454,(R (R Z7288 u108 108) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z596 u108 108),(R Z5206 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5711,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2585,Z6460,Z2585,Z2585⟩,⟨Z3733,(R Z7656 u108 108),Z3733,Z3733⟩⟩,⟨⟨Z866,(R (R Z5340 u90 90) u96 96),Z866,Z866⟩,⟨Z1874,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1874,Z1874⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z6694 u108 108) u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R (R (R Z5372 u63 63) u90 90) u127 127),Z942,Z942⟩,⟨(R Z1945 u40 40),Z5984,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z2952 121),(R Z6754 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z270,(R (R Z4867 u63 63) u127 127),Z270,Z270⟩,⟨(R u7 Z1143 7),(R Z5499 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2161,Z6146,Z2161,Z2161⟩,⟨(R u126 Z3209 126),(R Z6961 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z481,(R Z5133 u84 84),Z481,Z481⟩,⟨Z1393,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1393,Z1393⟩,⟨Z2405,(R Z6348 u16 16),Z2405,Z2405⟩,⟨Z3550,(R (R Z7440 u16 16) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z5247,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1734,(R Z5748 u117 117),Z1734,Z1734⟩,⟨(R (R Z2662 u99 99) u116 116),Z6532,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3789,(R (R Z7755 u28 28) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4752 u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5406 u90 90),Z982,Z982⟩,⟨(R u7 Z1992 7),Z6028,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6795,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5058 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,Z5526,Z1193,Z1193⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6202,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3351,(R Z7079 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z522,(R (R (R Z5156 u63 63) u84 84) u127 127),Z522,Z522⟩,⟨Z1481,Z5656,Z1481,Z1481⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R Z6386 u108 108),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3611,(R (R (R Z7484 u16 16) u108 108) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),Z5285,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5777,Z1757,Z1757⟩,⟨Z2723,(R Z6576 u99 99),Z2723,Z2723⟩,⟨Z3860,(R (R Z7830 u99 99) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4786 u90 90) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5442 u63 63) u96 96) u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z2067 104),Z6058,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3079,(R Z6849 u99 99),Z3079,Z3079⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5076 u84 84) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1277 121),Z5559,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,Z6260,Z2316,Z2316⟩,⟨Z3422,(R (R Z7195 u16 16) u99 99),Z3422,Z3422⟩⟩,⟨⟨Z574,(R (R (R Z5186 u63 63) u84 84) u127 127),Z574,Z574⟩,⟨(R Z1579 u63 63),Z5691,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2547 121),(R Z6424 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R (R Z7590 u28 28) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R Z5317 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1822,Z1822⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6644 u99 99),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4837 u63 63) u96 96) u127 127),Z165,Z165⟩,⟨Z1113,Z5467,Z1113,Z1113⟩,⟨(R u121 Z2115 121),Z6102,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3182 62),Z6890,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5102 u84 84) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R Z5591 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2356 62),(R (R Z6310 u16 16) u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3498,(R Z7322 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u14 Z602 14),Z5215,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u1 Z1668 1),(R (R Z5716 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2608 u116 116),Z6470,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3753,(R (R Z7693 u28 28) u108 108),Z3753,Z3753⟩⟩,⟨⟨Z879,(R (R (R Z5348 u90 90) u96 96) u117 117),Z879,Z879⟩,⟨Z1888,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2935 57),(R Z6704 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4630,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R Z5377 u90 90),Z961,Z961⟩,⟨(R u104 Z1951 104),(R Z5992 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2956 121),(R Z6764 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4884,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u7 Z1149 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u108 108),(R Z6164 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z6994 u28 28) u99 99),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z5138 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5631 u63 63) u96 96) u127 127),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6356,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3568,(R (R (R Z7446 u16 16) u28 28) u99 99),Z3568,Z3568⟩⟩,⟨⟨Z705,(R (R Z5257 u63 63) u127 127),Z705,Z705⟩,⟨Z1740,Z5762,Z1740,Z1740⟩,⟨Z2668,(R Z6538 u28 28),Z2668,Z2668⟩,⟨Z3803,(R (R Z7765 u28 28) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4762 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1997 7),Z6032,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6807,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5062 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u56 56),Z5532,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2256,(R Z6218 u108 108),Z2256,Z2256⟩,⟨Z3357,(R Z7114 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z5168 u84 84) u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1495,(R (R Z5662 u63 63) u127 127),Z1495,Z1495⟩,⟨(R u104 Z2489 104),Z6398,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3616,(R Z7502 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),Z5292,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1761,(R (R Z5782 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2740,(R Z6596 u116 116),Z2740,Z2740⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4797 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5447,Z1082,Z1082⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6068,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6861 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5081 u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5565 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2330,Z6272,Z2330,Z2330⟩,⟨Z3428,(R Z7234 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z580,(R Z5193 u90 90),Z580,Z580⟩,⟨(R (R Z1602 u96 96) u127 127),Z5696,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2561,Z6440,Z2561,Z2561⟩,⟨Z3706,(R (R Z7595 u28 28) u116 116),Z3706,Z3706⟩⟩,⟨⟨(R u65 Z847 65),(R Z5325 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1832,(R (R Z5842 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u126 Z2818 126),(R Z6652 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4022⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4847,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1123,Z5481,Z1123,Z1123⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6110 u16 16),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3197 126),(R Z6894 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5109 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1373,Z1373⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6316 u16 16),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3505,(R (R Z7393 u108 108) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5221 u63 63) u127 127),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u1 Z1678 1),(R (R Z5731 u63 63) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2613,Z6484,Z2613,Z2613⟩,⟨Z3757,(R (R Z7728 u108 108) u116 116),Z3757,Z3757⟩⟩,⟨⟨Z909,(R Z5353 u90 90),Z909,Z909⟩,⟨Z1899,Z5930,Z1899,Z1899⟩,⟨(R u57 Z2940 57),Z6713,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4442 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5964,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z2945 57),Z6735,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4857,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1128,Z5489,Z1128,Z1128⟩,⟨Z2140,Z6122,Z2140,Z2140⟩,⟨(R u126 Z3202 126),Z6900,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z5115 u84 84) u96 96),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1381,(R Z5606 u96 96),Z1381,Z1381⟩,⟨(R u126 Z2380 126),(R Z6328 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R (R Z7413 u16 16) u28 28),Z3521,Z3521⟩⟩,⟨⟨Z644,(R Z5231 u117 117),Z644,Z644⟩,⟨(R u65 Z1704 65),(R (R Z5737 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6504,Z2632,Z2632⟩,⟨Z3764,(R Z7740 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R (R Z5393 u90 90) u117 117),Z969,Z969⟩,⟨(R u104 Z1963 104),(R Z6004 u99 99),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2961 121),(R Z6782 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4893 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z5515 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2228 107),Z6180,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3325,(R Z7049 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z499,(R Z5146 u84 84),Z499,Z499⟩,⟨Z1461,(R (R Z5639 u96 96) u117 117),Z1461,Z1461⟩,⟨(R u107 Z2438 107),Z6366,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3575,(R (R Z7457 u16 16) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R Z5264 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,Z5768,Z1749,Z1749⟩,⟨Z2676,(R (R Z6554 u28 28) u108 108),Z2676,Z2676⟩,⟨Z3824,(R Z7800 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4768 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,Z5424,Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z6044 u16 16),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z6825 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,(R Z5068 u84 84),Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5538 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2261,(R Z6236 u16 16),Z2261,Z2261⟩,⟨Z3382,(R (R Z7154 u99 99) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z546,(R Z5176 u84 84),Z546,Z546⟩,⟨(R u126 Z1535 126),Z5670,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,(R Z6409 u28 28),Z2507,Z2507⟩,⟨Z3633,(R Z7553 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5301,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1788,Z5821,Z1788,Z1788⟩,⟨(R u62 Z2777 62),Z6620,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4814,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),Z5454,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 Z2078 104),Z6080,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3124,(R Z6881 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,(R (R Z5580 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2342,Z6292,Z2342,Z2342⟩,⟨Z3446,(R (R Z7274 u99 99) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z593,(R Z5201 u90 90),Z593,Z593⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5707 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2581,Z6450,Z2581,Z2581⟩,⟨Z3715,(R Z7633 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5336 u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),Z5855,(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u120 Z2858 120),(R Z6668 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4527,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z932,(R Z5368 u90 90),Z932,Z932⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6745,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z247,Z4863,Z247,Z247⟩,⟨(R u7 Z1137 7),(R Z5495 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2154,Z6136,Z2154,Z2154⟩,⟨(R u126 Z3206 126),(R (R Z6942 u16 16) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z459 14),(R Z5127 u84 84),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1390,(R Z5611 u96 96),Z1390,Z1390⟩,⟨(R u126 Z2391 126),(R (R Z6343 u16 16) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,(R (R Z7430 u16 16) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R Z5243 u96 96) u117 117),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1724,(R (R Z5742 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2657,(R Z6520 u108 108),Z2657,Z2657⟩,⟨Z3780,(R (R Z7751 u28 28) u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4707 u63 63) u127 127),Z35,Z35⟩,⟨Z976,(R (R (R Z5402 u63 63) u90 90) u127 127),Z976,Z976⟩,⟨Z1975,Z6020,Z1975,Z1975⟩,⟨Z2965,(R (R Z6789 u16 16) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5520 u63 63) u96 96) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6194 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3333,(R (R Z7075 u16 16) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z518 u43 43),(R Z5152 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5649 u63 63) u96 96) u117 117) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z6376 u99 99),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3608,(R (R (R Z7470 u16 16) u99 99) u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z739 71),(R Z5273 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1754,(R (R Z5773 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2686,(R (R Z6564 u28 28) u116 116),Z2686,Z2686⟩,⟨Z3854,(R (R Z7821 u99 99) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4777,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5430 u63 63) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 Z2061 104),Z6052,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z3059 121),(R (R Z6844 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5073 u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R Z5547 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2267 u43 43),Z6252,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3388,(R (R Z7168 u108 108) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z561,(R Z5181 u84 84),Z561,Z561⟩,⟨Z1555,(R (R Z5686 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u121 Z2535 121),Z6416,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7586 u116 116),Z3647,Z3647⟩⟩,⟨⟨Z811,(R (R (R Z5309 u63 63) u117 117) u127 127),Z811,Z811⟩,⟨Z1818,(R (R Z5827 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u62 Z2790 62),Z6628,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3879⟩⟩,⟨⟨⟨Z162,Z4821,Z162,Z162⟩,⟨Z1107,(R Z5460 u117 117),Z1107,Z1107⟩,⟨(R u57 Z2100 57),(R Z6096 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6887,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5096 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,(R Z5587 u96 96),Z1361,Z1361⟩,⟨Z2348,(R Z6302 u16 16),Z2348,Z2348⟩,⟨Z3456,(R (R Z7297 u16 16) u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1659,Z5712,Z1659,Z1659⟩,⟨Z2586,Z6462,Z2586,Z2586⟩,⟨Z3735,(R Z7674 u108 108),Z3735,Z3735⟩⟩,⟨⟨Z873,(R (R Z5342 u90 90) u96 96),Z873,Z873⟩,⟨Z1876,(R (R Z5862 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u120 (R u104 Z2920 104) 120),(R (R Z6695 u108 108) u116 116),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4574 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z943,(R Z5374 u90 90),Z943,Z943⟩,⟨(R Z1948 u40 40),Z5986,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z2953 121),Z6756,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z289,Z4881,Z289,Z289⟩,⟨(R u7 Z1145 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2162,(R Z6154 u108 108),Z2162,Z2162⟩,⟨(R u126 Z3210 126),(R Z6972 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5134 u84 84) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1430,(R Z5625 u96 96),Z1430,Z1430⟩,⟨(R Z2423 u43 43),Z6350,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,(R (R Z7442 u16 16) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z5248,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1735,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1735,Z1735⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6534 u28 28),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3799,(R (R Z7757 u28 28) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4754 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R (R (R Z5407 u63 63) u90 90) u127 127),Z983,Z983⟩,⟨(R u7 Z1993 7),Z6029,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5059 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,Z5527,Z1196,Z1196⟩,⟨Z2253,Z6204,Z2253,Z2253⟩,⟨Z3352,(R Z7088 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z523 107),(R Z5165 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1484,Z5657,Z1484,Z1484⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),Z6390,(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3613,Z7490,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),Z5287,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R (R Z5778 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2726,Z6580,Z2726,Z2726⟩,⟨Z3861,(R (R Z7838 u108 108) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4788 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z5443,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6060,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R Z3092 u64 64),(R Z6852 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5077 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),Z5561,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2318,Z6262,Z2318,Z2318⟩,⟨Z3424,(R (R Z7198 u16 16) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z575,(R (R Z5188 u84 84) u117 117),Z575,Z575⟩,⟨Z1590,(R (R Z5692 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u121 Z2548 121),Z6428,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3672,(R Z7591 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z840 65),(R Z5320 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,(R (R Z5837 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6646 u99 99) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨Z166,Z4839,Z166,Z166⟩,⟨Z1114,(R Z5469 u117 117),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6104,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),(R Z6891 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5103 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R Z5592 u96 96),Z1369,Z1369⟩,⟨(R u62 (R u14 Z2358 14) 62),(R (R Z6311 u16 16) u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3500,(R (R Z7358 u28 28) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u14 Z603 14),Z5216,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u1 Z1672 1),Z5725,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2610 u116 116),Z6472,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3754,(R (R Z7695 u28 28) u116 116),Z3754,Z3754⟩⟩,⟨⟨Z882,(R (R Z5350 u90 90) u96 96),Z882,Z882⟩,⟨Z1893,Z5890,Z1893,Z1893⟩,⟨(R u57 Z2936 57),Z6708,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4645 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),(R (R Z5378 u90 90) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1952 104),Z5996,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2957 121),(R Z6772 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4887,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1158 71),(R Z5509 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u108 108),Z6166,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R (R Z6997 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5141 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5634 u96 96) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2428 107),Z6358,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3569,(R (R Z7447 u16 16) u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),Z5258,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z5763,Z1741,Z1741⟩,⟨Z2669,(R (R Z6542 u28 28) u99 99),Z2669,Z2669⟩,⟨Z3806,(R (R Z7768 u28 28) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4763 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6036,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3018,(R Z6808 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),(R Z5063 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),Z5534,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2257,Z6224,Z2257,Z2257⟩,⟨Z3359,(R Z7128 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u107 Z532 107),(R Z5170 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1496,Z5665,Z1496,Z1496⟩,⟨Z2490,Z6400,Z2490,Z2490⟩,⟨Z3618,(R Z7512 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z754,(R Z5294 u117 117),Z754,Z754⟩,⟨Z1762,(R Z5784 u117 117),Z1762,Z1762⟩,⟨Z2741,Z6600,Z2741,Z2741⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4798 u63 63) u90 90) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1083,Z5448,Z1083,Z1083⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6070,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6865 u99 99) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5082 u84 84) u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5571 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,(R Z6278 u108 108),Z2332,Z2332⟩,⟨Z3430,(R Z7248 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z583,(R Z5194 u90 90),Z583,Z583⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5697 u63 63) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2572,(R Z6442 u116 116),Z2572,Z2572⟩,⟨Z3708,(R Z7596 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R (R Z5846 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2825,(R Z6660 u108 108),Z2825,Z2825⟩,Z4042⟩⟩,⟨⟨⟨Z189,(R (R Z4848 u63 63) u127 127),Z189,Z189⟩,⟨Z1124,Z5482,Z1124,Z1124⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6111 u16 16),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3198 126),Z6895,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5110 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z5598 u96 96),Z1375,Z1375⟩,⟨(R u62 Z2365 62),(R Z6318 u16 16),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3506,(R (R Z7401 u16 16) u28 28),Z3506,Z3506⟩⟩,⟨⟨Z615,Z5223,Z615,Z615⟩,⟨(R u65 Z1692 65),Z5732,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R Z6488 u116 116),Z2619,Z2619⟩,⟨Z3759,(R (R Z7734 u28 28) u99 99),Z3759,Z3759⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5356 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,Z5954,Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6716 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4494,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5363 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5968,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z2946 57),(R Z6738 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5490 u117 117),Z1129,Z1129⟩,⟨Z2147,Z6128,Z2147,Z2147⟩,⟨(R u126 Z3203 126),Z6918,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z5121 u84 84) u96 96),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1384,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1384,Z1384⟩,⟨(R u126 Z2382 126),(R (R Z6334 u16 16) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,(R (R Z7416 u16 16) u99 99),Z3522,Z3522⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R Z5234 u63 63) u127 127),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R Z1706 u99 99),Z5738,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2633,(R Z6508 u99 99),Z2633,Z2633⟩,⟨Z3775,(R (R Z7744 u28 28) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4670 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,(R (R (R Z5396 u63 63) u90 90) u127 127),Z971,Z971⟩,⟨(R u104 Z1965 104),Z6008,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2962 121),(R (R Z6783 u16 16) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4896,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z5516 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2234 107),Z6184,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3326,(R Z7053 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z514,(R Z5149 u84 84),Z514,Z514⟩,⟨Z1464,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1464,Z1464⟩,⟨(R u107 Z2440 107),Z6368,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3589,(R (R Z7461 u16 16) u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),Z5266,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,Z5769,Z1750,Z1750⟩,⟨Z2680,(R (R Z6556 u28 28) u108 108),Z2680,Z2680⟩,⟨Z3830,(R (R Z7801 u99 99) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4772,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1051,Z5425,Z1051,Z1051⟩,⟨(R u71 Z2023 71),Z6046,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6829 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5069 u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5540,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2262,Z6240,Z2262,Z2262⟩,⟨Z3384,(R (R Z7156 u99 99) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z548,(R (R (R Z5177 u63 63) u84 84) u127 127),Z548,Z548⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5671 u63 63) u127 127),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),(R Z6410 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R Z7561 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5302 u63 63) u127 127),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R Z1789 u43 43),(R (R Z5822 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 Z2780 62),(R Z6622 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3876⟩⟩,⟨⟨⟨Z141,Z4815,Z141,Z141⟩,⟨(R Z1102 u30 30),Z5456,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6884,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5091 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1355,(R Z5582 u117 117),Z1355,Z1355⟩,⟨Z2344,(R Z6294 u16 16),Z2344,Z2344⟩,⟨Z3451,(R (R Z7276 u99 99) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z594 u108 108),(R Z5202 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5709,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2582,Z6452,Z2582,Z2582⟩,⟨Z3729,(R Z7643 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z859,(R Z5338 u90 90),Z859,Z859⟩,⟨Z1871,(R (R Z5856 u63 63) u127 127),Z1871,Z1871⟩,⟨(R (R Z2877 u117 117) u127 127),Z6670,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4558,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5369 u90 90) u117 117),Z938,Z938⟩,⟨Z1934,Z5978,Z1934,Z1934⟩,⟨(R u121 Z2950 121),(R Z6746 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z259,(R Z4864 u117 117),Z259,Z259⟩,⟨(R u7 Z1139 7),Z5497,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2157,(R Z6142 u99 99),Z2157,Z2157⟩,⟨(R u126 Z3207 126),(R Z6949 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z464,(R Z5128 u84 84),Z464,Z464⟩,⟨Z1391,(R (R Z5613 u96 96) u117 117),Z1391,Z1391⟩,⟨Z2401,(R (R Z6344 u16 16) u116 116),Z2401,Z2401⟩,⟨Z3546,(R (R Z7434 u16 16) u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z651 u69 69),(R Z5245 u96 96),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1726,(R Z5743 u117 117),Z1726,Z1726⟩,⟨(R (R Z2660 u99 99) u116 116),Z6524,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3782,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4730 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z977,(R Z5403 u90 90),Z977,Z977⟩,⟨Z1977,(R Z6022 u116 116),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6791 u16 16) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4903 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5521,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6196 u28 28),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3337,(R Z7076 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5153 u84 84) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1476,(R (R (R Z5652 u63 63) u96 96) u127 127),Z1476,Z1476⟩,⟨(R (R Z2477 u16 16) u64 64),Z6378,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3609,(R (R (R Z7472 u16 16) u99 99) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z740 71),Z5275,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,Z5774,Z1755,Z1755⟩,⟨(R Z2689 u56 56),(R Z6568 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3858,(R (R Z7827 u99 99) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5431 u96 96),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6054,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6846 u28 28) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5074 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),Z5549,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,(R Z6254 u28 28),Z2295,Z2295⟩,⟨Z3390,(R Z7184 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1574,Z5687,Z1574,Z1574⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,(R Z7588 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5312 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,(R Z5828 u117 117),Z1820,Z1820⟩,⟨(R u62 Z2792 62),(R Z6632 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3881⟩⟩,⟨⟨⟨Z163,(R (R Z4825 u63 63) u127 127),Z163,Z163⟩,⟨Z1108,(R (R Z5463 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z2105 u43 43),Z6098,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6888,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5100 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R Z5588 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),(R Z6304 u16 16),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,(R (R Z7300 u16 16) u99 99),Z3458,Z3458⟩⟩,⟨⟨(R Z598 u108 108),Z5210,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u1 Z1663 1),(R Z5713 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z6464,Z2596,Z2596⟩,⟨Z3738,(R Z7682 u108 108),Z3738,Z3738⟩⟩,⟨⟨Z875,(R (R Z5344 u90 90) u96 96),Z875,Z875⟩,⟨Z1879,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1879,Z1879⟩,⟨(R u120 (R u104 Z2924 104) 120),(R (R Z6696 u108 108) u116 116),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,(R (R (R Z4309 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z954,(R Z5375 u90 90),Z954,Z954⟩,⟨Z1949,Z5988,Z1949,Z1949⟩,⟨(R u121 Z2954 121),(R Z6757 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z292,(R (R Z4882 u63 63) u127 127),Z292,Z292⟩,⟨(R u7 Z1146 7),(R Z5504 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z6158,Z2171,Z2171⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6982 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z5136 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5628 u96 96) u117 117),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2424 u43 43) u63 63),Z6352,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3564,(R (R Z7444 u16 16) u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5251,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1736,(R (R Z5752 u63 63) u127 127),Z1736,Z1736⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6535 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3800,(R (R Z7763 u28 28) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4758 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z5410 u90 90),Z986,Z986⟩,⟨(R u7 Z1995 7),Z6030,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6802 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5060 u84 84) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1199,(R Z5528 u117 117),Z1199,Z1199⟩,⟨Z2254,(R Z6208 u99 99),Z2254,Z2254⟩,⟨Z3353,(R Z7091 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z525,(R Z5166 u84 84),Z525,Z525⟩,⟨Z1487,(R Z5659 u117 117),Z1487,Z1487⟩,⟨(R u104 Z2482 104),Z6392,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3614,(R Z7491 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),(R Z5288 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1759,(R Z5779 u117 117),Z1759,Z1759⟩,⟨Z2729,(R Z6586 u108 108),Z2729,Z2729⟩,⟨Z3862,(R (R Z7849 u108 108) u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z88,(R Z4791 u90 90),Z88,Z88⟩,⟨Z1077,Z5444,Z1077,Z1077⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6062 u28 28),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6856 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5078 u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5562 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2320,Z6264,Z2320,Z2320⟩,⟨Z3425,(R Z7211 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z577,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z577,Z577⟩,⟨Z1591,Z5693,Z1591,Z1591⟩,⟨(R Z2556 u117 117),(R Z6434 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3675,(R (R Z7593 u28 28) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),(R Z5321 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z5838,Z1827,Z1827⟩,⟨(R u126 Z2815 126),(R (R Z6648 u99 99) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3994⟩⟩,⟨⟨⟨Z182,Z4842,Z182,Z182⟩,⟨Z1116,Z5471,Z1116,Z1116⟩,⟨(R u121 Z2119 121),Z6106,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6892,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5107 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,(R (R Z5594 u96 96) u117 117),Z1370,Z1370⟩,⟨(R u62 Z2360 62),(R (R Z6312 u16 16) u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,(R (R Z7360 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u14 Z605 14),(R Z5218 u117 117),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u1 Z1674 1),Z5726,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2611,(R Z6478 u108 108),Z2611,Z2611⟩,⟨Z3755,(R (R Z7714 u99 99) u108 108),Z3755,Z3755⟩⟩,⟨⟨Z887,(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),Z887,Z887⟩,⟨Z1894,(R Z5895 u16 16),Z1894,Z1894⟩,⟨(R u57 Z2938 57),(R Z6710 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4646 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),(R Z5380 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1954 104),Z5998,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2958 121),(R Z6775 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z4888 u63 63) u127 127),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u71 Z1161 71),(R Z5510 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u108 108),Z6172,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,(R (R Z6999 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5142 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5636 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2429,Z6360,Z2429,Z2429⟩,⟨Z3570,(R (R (R Z7449 u16 16) u28 28) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),Z5261,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R Z5764 u117 117),Z1743,Z1743⟩,⟨Z2670,(R (R Z6544 u28 28) u99 99),Z2670,Z2670⟩,⟨Z3808,(R Z7783 u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4764 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z5418 u96 96),Z1032,Z1032⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6038,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3020 57),(R Z6811 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5065 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),Z5535,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2258,(R Z6226 u116 116),Z2258,Z2258⟩,⟨Z3372,(R (R Z7133 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1497,Z5666,Z1497,Z1497⟩,⟨(R u104 Z2495 104),Z6404,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3619,(R Z7520 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z791,Z5296,Z791,Z791⟩,⟨Z1763,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1763,Z1763⟩,⟨Z2743,(R Z6602 u99 99),Z2743,Z2743⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4809 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5450 u117 117),Z1088,Z1088⟩,⟨(R u104 Z2074 104),(R Z6074 u99 99),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z3120 u108 108),(R (R Z6867 u99 99) u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5083 u84 84) u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1312 u28 28),Z5572,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,(R Z6280 u108 108),Z2334,Z2334⟩,⟨Z3434,(R Z7251 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z584,(R Z5196 u90 90),Z584,Z584⟩,⟨(R (R Z1604 u96 96) u127 127),Z5700,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2573,(R Z6444 u116 116),Z2573,Z2573⟩,⟨Z3710,(R (R Z7614 u99 99) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5327 u90 90) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1834,Z1834⟩,⟨(R (R Z2849 u56 56) u63 63),Z6662,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4849,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1125,Z5483,Z1125,Z1125⟩,⟨(R u121 Z2126 121),(R Z6112 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),(R Z6897 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,(R (R Z5111 u84 84) u117 117),Z436,Z436⟩,⟨Z1376,(R Z5601 u96 96),Z1376,Z1376⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6320 u16 16),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3512,(R (R Z7404 u16 16) u99 99),Z3512,Z3512⟩⟩,⟨⟨Z625,Z5224,Z625,Z625⟩,⟨(R u65 Z1694 65),Z5733,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z6492,Z2620,Z2620⟩,⟨Z3760,(R Z7735 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5357 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1919 u69 69),Z5956,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2942 57),(R Z6724 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4414⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32493 ok32493)
