import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s30140 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080980466318344216) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 9150639012831959007304) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013063) (lf 891795196571336726) (lf 119311039013063) (lf 119311039013063)) (lf 62129856913457)) (node (node (lf 81000834017446539126980612) (lf 8634112140179386712092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 9150621013826612281444) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416017) (lf 909828290939273254) (lf 5436416017) (lf 5436416017)) (lf 3162383)) (node (node (lf 12013723795) (lf 109963242962996) (lf 12013723795) (lf 12013723795)) (node (lf 3557179412) (lf 7305766411889671651336) (lf 3557179412) (lf 3557179412)) (node (lf 136903762026697) (lf 1071971072872398928) (lf 136903762026697) (lf 136903762026697)) (lf 116557292929048)) (node (node (lf 18143888187405) (lf 7822320309438543102010) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362469408) (lf 891789699013197836) (lf 4362469408) (lf 4362469408)) (lf 135805726941383) (lf 15301640203))) (node (node (node (lf 1335431) (lf 1117019159478976536) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 128656551526476) (lf 11745419427) (lf 11745419427)) (node (lf 120410282221763) (lf 828759099197227040) (lf 120410282221763) (lf 120410282221763)) (lf 811059)) (node (node (lf 385041) (lf 100067101294636) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 6051162634893771505672) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 972868785957175334) (lf 5839167571) (lf 5839167571)) (lf 3195173)) (node (node (lf 117110136348821) (lf 1116991671688151092) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 999873891047030792) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054863) (lf 7969930293024530235454) (lf 6376054863) (lf 6376054863)) (lf 900818890580885556)) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (node (lf 15369609411) (lf 7010555462912068419604) (lf 15369609411) (lf 15369609411)) (lf 62129454227529) (lf 1080949679992307736))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 126458065109076) (lf 11879620745) (lf 11879620745)) (node (lf 14027432139) (lf 7969849211738563002400) (lf 14027432139) (lf 14027432139)) (lf 7986667575)) (node (node (lf 1695903) (lf 116559775957036) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 6124994647185017716744) (lf 16040583343) (lf 16040583343)) (node (lf 14564368595) (lf 891813893100847152) (lf 14564368595) (lf 14564368595)) (lf 3162431)) (node (node (lf 100615985488019) (lf 136351522422836) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 7305586270103599759372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5906235424) (lf 8781623065464292442182) (lf 5906235424) (lf 5906235424)) (lf 126452897726528)) (node (node (lf 2214797329) (lf 1117012562409111616) (lf 2214797329) (lf 2214797329)) (node (lf 1026937276964814980) (lf 972858890352525332) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 129207851638955) (lf 1116991671687872536))) (node (node (node (lf 9739988966106397196292) (lf 8412670146501176623132) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361732267) (lf 1053968763756265558) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448523) (lf 7969759141945038684196) (lf 14027448523) (lf 14027448523)) (lf 2031856)) (node (node (lf 11879456909) (lf 8633895980591412068404) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 6272631650169745866760) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 909831590682116158) (lf 66526426882133) (lf 66526426882133)) (lf 3178857)) (node (node (lf 396334361072549908) (lf 1026920777310191670) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 35738356244527) (lf 828759097855049740) (lf 35738356244527) (lf 35738356244527)) (lf 57731139264549) (lf 1053958870097805396)) (node (node (lf 15235063971) (lf 8634031099575349706824) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 7969786155846221561878) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13503516619794991923246) (lf 981894675969933336)))) (node (node (node (node (lf 155659) (lf 125351037157400) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 136352864600136) (lf 15369281669) (lf 15369281669)) (node (lf 14027399305) (lf 936831192845123606) (lf 14027399305) (lf 14027399305)) (lf 62129789796400)) (node (node (lf 95118293082253) (lf 128653330300956) (lf 95118293082253) (lf 95118293082253)) (node (lf 26391299260428) (lf 9150666049822886068324) (lf 26391299260428) (lf 26391299260428)) (node (lf 132505178595529) (lf 101166210678822) (lf 132505178595529) (lf 132505178595529)) (lf 3326223)) (node (node (lf 1220629) (lf 8633995059783214399540) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 855758702970912776) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354006204616) (lf 122058139566174) (lf 136354006204616) (lf 136354006204616)) (lf 126452897726488)) (node (node (lf 17594132365324) (lf 8634031091878768312378) (lf 17594132365324) (lf 17594132365324)) (node (lf 1663171) (lf 828744804740546580) (lf 1663171) (lf 1663171)) (lf 1108016365720846534) (lf 15704580202))) (node (node (node (lf 1597603) (lf 1117024657037197336) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 1026937269984608340) (lf 15503581351) (lf 15503581351)) (node (lf 129207314768067) (lf 8191147090228696973344) (lf 129207314768067) (lf 129207314768067)) (lf 2023635)) (node (node (lf 385055) (lf 1026915279751872556) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 7969624018563054534664) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 7969786166841337839658) (lf 14698586323) (lf 14698586323)) (lf 3260711)) (node (node (lf 954862087519248530) (lf 119858847760436) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107859607) (lf 6124985642184786214924) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967062686) (lf 972881980096708670) (lf 14967062686) (lf 14967062686)) (lf 100064618348598)) (node (node (lf 14966595743) (lf 1035940071326974016) (lf 14966595743) (lf 14966595743)) (node (lf 13758963845) (lf 972878684514615316) (lf 13758963845) (lf 13758963845)) (lf 13282196222757368004680) (lf 94563771711512))) (node (node (node (lf 1351813) (lf 8412553052910864777244) (lf 1351813) (lf 1351813)) (node (lf 101166882275492) (lf 131955623329876) (lf 101166882275492) (lf 101166882275492)) (node (lf 114362968260748) (lf 7453376406470775062560) (lf 114362968260748) (lf 114362968260748)) (lf 136356019617974)) (node (node (lf 1140957193) (lf 11543429164) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 7674521149379438624776) (lf 62126769446957) (lf 62126769446957)) (node (lf 118761551708308) (lf 101166881767472) (lf 118761551708308) (lf 118761551708308)) (lf 3162439)) (node (node (lf 100066162565254) (lf 900819985864589366) (lf 100066162565254) (lf 100066162565254)) (node (lf 16711622839) (lf 7010483400919983849484) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 972888577166475338) (lf 7181492323) (lf 7181492323)) (lf 918844284206678088)) (node (node (lf 88521290514576) (lf 1080990361923141696) (lf 88521290514576) (lf 88521290514576)) (node (lf 98530627489893313900199942) (lf 828750302432985110) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 129207784521898) (lf 1116994970222805016))) (node (node (node (lf 9740205143287027277830) (lf 9150539909450900865052) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102816082649251) (lf 1117021358502264918) (lf 102816082649251) (lf 102816082649251)) (node (lf 13893198023) (lf 101166076461092) (lf 13893198023) (lf 13893198023)) (lf 3252619)) (node (node (lf 14026940553) (lf 9150422829054728552500) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 8191102041038283653128) (lf 12282405043) (lf 12282405043)) (node (lf 5973401625) (lf 104465953521726) (lf 5973401625) (lf 5973401625)) (lf 3162479)) (node (node (lf 14698127507) (lf 8486529194683838267446) (lf 14698127507) (lf 14698127507)) (node (lf 105015911309487) (lf 891813890684928012) (lf 105015911309487) (lf 105015911309487)) (lf 6980149284) (lf 131948912230411)) (node (node (lf 12013887651) (lf 1117002666804428872) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 936849887629803542) (lf 44535120453641) (lf 44535120453641)) (lf 132507192058063) (lf 1080973869248479256)))) (node (node (node (node (lf 548883) (lf 704536) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 119860458373196) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 999881587628425238) (lf 58829979623499) (lf 58829979623499)) (lf 16175194289)) (node (node (lf 112711552835717) (lf 8412526040109193527340) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768634470564) (lf 9150666050922397696102) (lf 96768634470564) (lf 96768634470564)) (node (lf 132505178546321) (lf 855775195645329446) (lf 132505178546321) (lf 132505178546321)) (lf 3211543)) (node (node (lf 29139004465157) (lf 8486457135990288580660) (lf 29139004465157) (lf 29139004465157)) (node (lf 99517749035156) (lf 891787499989942280) (lf 99517749035156) (lf 99517749035156)) (node (lf 51683154083914) (lf 7674737351848366751806) (lf 51683154083914) (lf 51683154083914)) (lf 810733703893778460)) (node (node (lf 88521223348365) (lf 1116994970223034426) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 828750302298767380) (lf 14161600707) (lf 14161600707)) (lf 1108016365720617126) (lf 16643981319))) (node (node (node (lf 1409359877) (lf 8633850931400998748188) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 14227783764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173263995074) (lf 891813892027105312) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1728691)) (node (node (lf 1187975) (lf 11543248940) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 828743704423596040) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 7305766430581369323562) (lf 14698569875) (lf 14698569875)) (lf 3195179)) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 7010429357724455305228) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376071249) (lf 7969903275824812474438) (lf 6376071249) (lf 6376071249)) (lf 1035927978913873974)) (node (node (lf 12819095703) (lf 981901273039798336) (lf 12819095703) (lf 12819095703)) (node (lf 15369674957) (lf 7674737328758622568468) (lf 15369674957) (lf 15369674957)) (lf 58830516477995) (lf 11543085080))) (node (node (node (lf 319495) (lf 1035913683047809052) (lf 319495) (lf 319495)) (node (lf 101166882259080) (lf 1080983764853276758) (lf 101166882259080) (lf 101166882259080)) (node (lf 6376005711) (lf 936836690403262496) (lf 6376005711) (lf 6376005711)) (lf 8121139288)) (node (node (lf 2214731785) (lf 125355869110316) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 6125039683181291503624) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 8781505959779352690736) (lf 52232641470535) (lf 52232641470535)) (lf 3293511)) (node (node (lf 48929945346069) (lf 7822320307239519846454) (lf 48929945346069) (lf 48929945346069)) (node (lf 34088820293674) (lf 7969732107153134878732) (lf 34088820293674) (lf 34088820293674)) (node (lf 15369789603) (lf 999913473465630800) (lf 15369789603) (lf 15369789603)) (lf 1026930675263766600)) (node (node (lf 10805805200) (lf 16107044928) (lf 10805805200) (lf 10805805200)) (node (lf 113812943986883) (lf 8191075027137100775446) (lf 113812943986883) (lf 113812943986883)) (lf 62129856929871) (lf 125351036977176))) (node (node (node (lf 106507) (lf 1116978477548617756) (lf 106507) (lf 106507)) (node (lf 1053937981860438178) (lf 16643981398) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040714439) (lf 7969885242734605287460) (lf 16040714439) (lf 16040714439)) (lf 3227913)) (node (node (lf 7674638256168252833928) (lf 1035926877187342388) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550856883) (lf 7969786148149640167432) (lf 12550856883) (lf 12550856883)) (node (lf 8120901717) (lf 999907981276201030) (lf 8120901717) (lf 8120901717)) (lf 3342703)) (node (node (lf 14698373279) (lf 126456051843126) (lf 14698373279) (lf 14698373279)) (node (lf 105015844192414) (lf 1071957875780075532) (lf 105015844192414) (lf 105015844192414)) (lf 61029942616135) (lf 704523)) (node (node (lf 55528894341157) (lf 8855464086054305038408) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333810761) (lf 1071957876451164182) (lf 57730333810761) (lf 57730333810761)) (lf 1080995317913796814) (lf 1080976068271767576)))) (node (node (node (node (lf 1204357) (lf 1117018059967332376) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 125358016593996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 7305658338692754096160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974947)) (node (node (lf 918828891648401540) (lf 819749695953223724) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 136355146301546) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118928) (lf 8191246172719034187814) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326231)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (node (lf 531458844581576742) (lf 936823496263729160) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14698569931) (lf 8781541996272953114686) (lf 14698569931) (lf 14698569931)) (lf 10470088732)) (node (node (lf 4228128799) (lf 125356808634426) (lf 4228128799) (lf 4228128799)) (node (lf 13758963907) (lf 720657311219318804) (lf 13758963907) (lf 13758963907)) (lf 66528037642343) (lf 85767678558232))) (node (node (node (lf 10000343173) (lf 8412526031313100505116) (lf 10000343173) (lf 10000343173)) (node (lf 12416589991) (lf 8634103163766457532500) (lf 12416589991) (lf 12416589991)) (node (lf 5369339978) (lf 101165808025632) (lf 5369339978) (lf 5369339978)) (lf 8121147479)) (node (node (lf 1302663) (lf 9150503889449974857772) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 7969660047360073564168) (lf 12819226795) (lf 12819226795)) (node (lf 48384216547348) (lf 7453376411968333201450) (lf 48384216547348) (lf 48384216547348)) (lf 3178801)) (node (node (lf 84022336846697872777953286) (lf 9150639001836842729524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 7969660049559096819724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6308954192) (lf 8191291226307494019142) (lf 6308954192) (lf 6308954192)) (lf 12482723851)) (node (node (lf 4362346527) (lf 131948912230464) (lf 4362346527) (lf 4362346527)) (node (lf 1026937276964864194) (lf 909808495569223700) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 58830449360938) (lf 1026919677798285336))) (node (node (node (lf 1368199) (lf 7822320292945868685340) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1053967664244621398) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 999887085186564128) (lf 7449731147) (lf 7449731147)) (lf 136905775325369)) (node (node (lf 5436088337) (lf 9150638997438796218412) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 7674566185375712411656) (lf 16174686381) (lf 16174686381)) (node (lf 4353854988144777773078) (lf 8191327243009885143088) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3342667)) (node (node (lf 18143619751945) (lf 112162400469046) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824107) (lf 7305676342096147333132) (lf 12550824107) (lf 12550824107)) (node (lf 15772442819) (lf 1071978764487688286) (lf 15772442819) (lf 15772442819)) (lf 13691314252)) (node (node (lf 2886000675) (lf 112163608428616) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 8191102048734865047574) (lf 927851487757353094) (lf 927851487757353094)) (lf 13503521126143666995246) (lf 524312))) (node (node (node (lf 42333143932933) (lf 8634103132980131954716) (lf 42333143932933) (lf 42333143932933)) (node (lf 1417261) (lf 128657491050586) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 828759099599880230) (lf 5436465229) (lf 5436465229)) (lf 3178765)) (node (node (lf 1220755) (lf 7822320306140008218676) (lf 1220755) (lf 1220755)) (node (lf 12550824083) (lf 972878683709308936) (lf 12550824083) (lf 12550824083)) (node (lf 8120901705) (lf 972888582535184458) (lf 8120901705) (lf 8120901705)) (lf 85770966892568)) (node (node (lf 119859250970780) (lf 136351656640566) (lf 119859250970780) (lf 119859250970780)) (node (lf 35738356162593) (lf 855760901994168332) (lf 35738356162593) (lf 35738356162593)) (lf 4353927054535982596134) (lf 14630838362)) (node (node (lf 15369281699) (lf 8855473093253559795784) (lf 15369281699) (lf 15369281699)) (node (lf 468422745127460934) (lf 855766399552307222) (lf 468422745127460934) (lf 468422745127460934)) (lf 1080995317645164718) (lf 981901273039798296))))) (node (node (node (node (node (lf 155653) (lf 1117009263874179096) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 128656283091016) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614601) (lf 8781541974282720559126) (lf 114912455614601) (lf 114912455614601)) (lf 62129856716849)) (node (node (lf 81000834017453136196747268) (lf 9150620974244193681436) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26391299309604) (lf 126459138850916) (lf 26391299309604) (lf 26391299309604)) (node (lf 101553901283135817486237712) (lf 936849888703545382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244303)) (node (node (lf 14161207443) (lf 918833285802065972) (lf 14161207443) (lf 14161207443)) (node (lf 29140413874196) (lf 7674701293364533772296) (lf 29140413874196) (lf 29140413874196)) (node (lf 136354006204616) (lf 999917876880851032) (lf 136354006204616) (lf 136354006204616)) (lf 9060401176)) (node (node (lf 2147721236) (lf 109963645616186) (lf 2147721236) (lf 2147721236)) (node (lf 1597507) (lf 8781541968785162420236) (lf 1597507) (lf 1597507)) (lf 135805726941351) (lf 1117019160485757030))) (node (node (node (lf 1597575) (lf 15435874328) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 9150666036628746534988) (lf 12282290339) (lf 12282290339)) (node (lf 129206375243971) (lf 7010555469509138186272) (lf 129206375243971) (lf 129206375243971)) (lf 679987)) (node (node (lf 647185) (lf 8855274919476792344620) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 6272523563778688778248) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 999890383721447462) (lf 6107603027) (lf 6107603027)) (lf 3162407)) (node (node (lf 117110136283269) (lf 12080300084) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 5534689831825006821388) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376054815) (lf 8191291221909447508030) (lf 6376054815) (lf 6376054815)) (lf 954862086109429812)) (node (node (lf 1319071) (lf 1035937872303685696) (lf 1319071) (lf 1319071)) (node (lf 15369674947) (lf 7969786154746709934100) (lf 15369674947) (lf 15369674947)) (lf 66527500738633) (lf 1116978477548142616))) (node (node (node (lf 1155205) (lf 819740898383806492) (lf 1155205) (lf 1155205)) (node (lf 12416491657) (lf 9150639019429028773972) (lf 12416491657) (lf 12416491657)) (node (lf 114912724082829) (lf 8191210140623480274976) (lf 114912724082829) (lf 114912724082829)) (lf 16712130791)) (node (node (lf 1695919) (lf 1026915279752052780) (lf 1695919) (lf 1695919)) (node (lf 8781505959783715651750) (lf 828744803935240200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 936849889374634032) (lf 119311307530389) (lf 119311307530389)) (lf 3244351)) (node (node (lf 819742003734659206) (lf 8633913996089433210934) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 675616916899020812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 999907975907491910) (lf 1859683) (lf 1859683)) (lf 136348502523968)) (node (node (lf 4362346521) (lf 14630469696) (lf 4362346521) (lf 4362346521)) (node (lf 1026937276964864132) (lf 999880488116797460) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 130857656139978) (lf 12080021528))) (node (node (node (lf 79791760533807327459983364) (lf 8486457122796149047324) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 1080990361923141718) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 7305703376888051138596) (lf 14027448519) (lf 14027448519)) (lf 3162371)) (node (node (lf 14026940557) (lf 9150404814656219037748) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 6493992579054663139336) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 936853188446388286) (lf 48934106603545) (lf 48934106603545)) (lf 3228009)) (node (node (lf 12550660253) (lf 1080963973643943990) (lf 12550660253) (lf 12550660253)) (node (lf 35738356244511) (lf 7010555458514021908492) (lf 35738356244511) (lf 35738356244511)) (lf 6980149346) (lf 14228185172)) (node (node (lf 11476983971) (lf 8855392028460266979400) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 855785094336987158) (lf 1646665) (lf 1646665)) (lf 132507192090855) (lf 1026930672914726936)))) (node (node (node (node (lf 286731) (lf 126450683002904) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 116561923440716) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270217) (lf 8191327228716233981974) (lf 14564270217) (lf 14564270217)) (lf 62129789599792)) (node (node (lf 112710479126669) (lf 131951865233436) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292645) (lf 131956697071716) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579145) (lf 1071957877524906022) (lf 132505178579145) (lf 132505178579145)) (lf 3195157)) (node (node (lf 29139004497941) (lf 9150503893848021368884) (lf 29139004497941) (lf 29139004497941)) (node (lf 101167217918116) (lf 7674737322161552801800) (lf 101167217918116) (lf 101167217918116)) (node (lf 16644776136) (lf 1071978769453793374) (lf 16644776136) (lf 16644776136)) (lf 128651921014808)) (node (node (lf 10805813397) (lf 116560715481146) (lf 10805813397) (lf 10805813397)) (node (lf 1728707) (lf 7969669061156398088212) (lf 1728707) (lf 1728707)) (lf 1108016365720846502) (lf 15704342539))) (node (node (node (lf 873787397950718084) (lf 16107044888) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503646887) (lf 1035944469373567060) (lf 15503646887) (lf 15503646887)) (node (lf 981897982156300482) (lf 792721502327144480) (lf 981897982156300482) (lf 981897982156300482)) (lf 2023603)) (node (node (lf 647199) (lf 1035922479140831276) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 5534689829625983565832) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 855785095679164458) (lf 14295916739) (lf 14295916739)) (lf 3309863)) (node (node (lf 954862087049461892) (lf 8486529193584326639668) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669479) (lf 6272559594774731063308) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610177917086) (lf 8781623061066245931070) (lf 122610177917086) (lf 122610177917086)) (lf 900819990092513334)) (node (node (lf 1302679) (lf 1117004865827602496) (lf 1302679) (lf 1302679)) (node (lf 15369674953) (lf 999900282278887444) (lf 15369674953) (lf 15369674953)) (lf 13282196226605860044872) (lf 1026915279751708696))) (node (node (node (lf 1105927) (lf 8633913981795782049820) (lf 1105927) (lf 1105927)) (node (lf 96768164659336) (lf 136353669906516) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 7674737335355692335136) (lf 1695823) (lf 1695823)) (lf 2039929)) (node (node (lf 2214731789) (lf 9150566939844758159404) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 7969669054559328321544) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 1071957878195994672) (lf 52232775721031) (lf 52232775721031)) (lf 3211591)) (node (node (lf 819742003734659206) (lf 954863182198341686) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622837) (lf 7305631306099873546252) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 8191327260602071187536) (lf 15504023779) (lf 15504023779)) (lf 954873081225707592)) (node (node (lf 10805821596) (lf 15435874368) (lf 10805821596) (lf 10805821596)) (node (lf 98531217785703672605851654) (lf 7010483406417541988374) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1071985919098699946) (lf 12482723864))) (node (node (node (lf 13490004101) (lf 116558702215196) (lf 13490004101) (lf 13490004101)) (node (lf 129205167055019) (lf 15704342614) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 7969849213937586257956) (lf 14966972619) (lf 14966972619)) (lf 3318163)) (node (node (lf 11879587985) (lf 102266661453876) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 747672311913824264) (lf 12550840499) (lf 12550840499)) (node (lf 48934106505241) (lf 1071961177267748926) (lf 48934106505241) (lf 48934106505241)) (lf 3244399)) (node (node (lf 14698373277) (lf 9150611981338590085174) (lf 14698373277) (lf 14698373277)) (node (lf 105015911309471) (lf 936849886958714892) (lf 105015911309471) (lf 105015911309471)) (lf 15369789605) (lf 136348502523990)) (node (node (lf 15235113123) (lf 13422477384) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 972878684648833046) (lf 57730333745223) (lf 57730333745223)) (lf 132507192058031) (lf 1117002666804314136)))) (node (node (node (node (lf 548899) (lf 14630469656) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 8486529206778466173004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 1071939182069088278) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507191877809)) (node (node (lf 112711552966797) (lf 9150395803058917769260) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470540) (lf 131956831289446) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080978823360118984) (lf 8781505954281794551846) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3227927)) (node (node (lf 46732801187861) (lf 8634031088580233429044) (lf 46732801187861) (lf 46732801187861)) (node (lf 101167217803412) (lf 7969903241739952013320) (lf 101167217803412) (lf 101167217803412)) (node (lf 6308978770) (lf 7969885257028256448574) (lf 6308978770) (lf 6308978770)) (lf 900805696441352220)) (node (node (lf 87971467526284) (lf 12482953274) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235342531) (lf 7305631310497920057364) (lf 15235342531) (lf 15235342531)) (lf 62129454243941) (lf 16644104312))) (node (node (node (lf 2483101701) (lf 9150359765465805717532) (lf 2483101701) (lf 2483101701)) (node (lf 11879637157) (lf 8634058127770183745620) (lf 11879637157) (lf 11879637157)) (node (lf 1053962173398212802) (lf 936849888300892192) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 135255098540210)) (node (node (lf 1302673) (lf 8486403088396713525292) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 7305577260705321746440) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 7969849217236121141290) (lf 981901281160872082) (lf 981901281160872082)) (lf 3244331)) (node (node (lf 30238650343447) (lf 9150620987438333214772) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 7305577262904345001996) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376071201) (lf 909835983359918150) (lf 6376071201) (lf 6376071201)) (lf 1080963973643681803)) (node (node (lf 14966579351) (lf 1117009263874179136) (lf 14966579351) (lf 14966579351)) (node (lf 14295867525) (lf 7969885233938512265236) (lf 14295867525) (lf 14295867525)) (lf 60480320979018) (lf 900818886352863256))) (node (node (node (lf 581639) (lf 1080949679992602652) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1117012562409111638) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 8781587015776552484896) (lf 7449747535) (lf 7449747535)) (lf 8121024600)) (node (node (lf 3288473609) (lf 8855473077860397006892) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 828750301493461000) (lf 132503030849709) (lf 132503030849709)) (node (lf 65427317907527) (lf 7674737344151785357360) (lf 65427317907527) (lf 65427317907527)) (lf 3342663)) (node (node (lf 18143619768329) (lf 9150485880549023481910) (lf 18143619768329) (lf 18143619768329)) (node (lf 4161232946) (lf 828753600296828940) (lf 4161232946) (lf 4161232946)) (node (lf 15772475619) (lf 999917871512141912) (lf 15772475619) (lf 15772475619)) (lf 1053952273028038728)) (node (node (lf 1335331) (lf 16643981376) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 720658410730946582) (lf 127007083520195) (lf 127007083520195)) (lf 62129856897071) (lf 126450682822680))) (node (node (node (lf 352267) (lf 10469687324) (lf 352267) (lf 352267)) (node (lf 1053944579064430763) (lf 8634103167064992415834) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040845519) (lf 891802893152731172) (lf 16040845519) (lf 16040845519)) (lf 3260681)) (node (node (lf 1204243) (lf 1116991671687970868) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 855785093397463048) (lf 12282388643) (lf 12282388643)) (node (lf 5973385241) (lf 108864000032838) (lf 5973385241) (lf 5973385241)) (lf 3252619)) (node (node (lf 14698373267) (lf 128655075131446) (lf 14698373267) (lf 14698373267)) (node (lf 105015844126878) (lf 7305766414088694906892) (lf 105015844126878) (lf 105015844126878)) (lf 61029942616103) (lf 1026940570868416602)) (node (node (lf 10773348923200854310916) (lf 9150611991234194735176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852041) (lf 7305766419586253045782) (lf 48933703852041) (lf 48933703852041)) (lf 1080995317913796782) (lf 1117004865827602456)))) (node (node (node (node (lf 1335429) (lf 15301640216) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 8855473095452583051340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813212455107) (lf 8191102054232423186464) (lf 113813212455107) (lf 113813212455107)) (lf 974931)) (node (node (lf 918828892453732493) (lf 8633895976193365557292) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288719403) (lf 136355548954736) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823360086160) (lf 891803992664358950) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3178785)) (node (node (lf 117110136283283) (lf 1026919677798563892) (lf 117110136283283) (lf 117110136283283)) (node (lf 531458844581576726) (lf 8191327221019652587528) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 122060489244874) (lf 7969903271426765963326) (lf 122060489244874) (lf 122060489244874)) (lf 10469212171)) (node (node (lf 6375612447) (lf 126456320278586) (lf 6375612447) (lf 6375612447)) (node (lf 14295834819) (lf 828753600833699860) (lf 14295834819) (lf 14295834819)) (lf 62129454243913) (lf 1026906483658555416))) (node (node (node (lf 11074084997) (lf 8486313007608072929308) (lf 11074084997) (lf 11074084997)) (node (lf 11879637129) (lf 125358553464916) (lf 11879637129) (lf 11879637129)) (node (lf 43985633099788) (lf 1071957877122252832) (lf 43985633099788) (lf 43985633099788)) (lf 8121147447)) (node (node (lf 1433735) (lf 112161729380396) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 8191020976244990836744) (lf 16040452267) (lf 16040452267)) (node (lf 48384216547348) (lf 7674737340853250474026) (lf 48384216547348) (lf 48384216547348)) (lf 3211569)) (node (node (lf 84023517438318590189256710) (lf 128654940913716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 8191020978444014092300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6308954144) (lf 936857581124190278) (lf 6308954144) (lf 6308954144)) (lf 109960223064128)) (node (node (lf 35736342732825) (lf 136347495612480) (lf 35736342732825) (lf 35736342732825)) (node (lf 954875284611940484) (lf 7969930269934786052116) (lf 954875284611940484) (lf 954875284611940484)) (lf 131407411962059) (lf 1035926877187244056))) (node (node (node (lf 1630343) (lf 9150485866255372320796) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1080989262411497558) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 1071944679627227168) (lf 6375989319) (lf 6375989319)) (lf 16711884985)) (node (node (lf 5436219409) (lf 128654404042796) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 7969714090555602108424) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 972874283515314224) (lf 1777753) (lf 1777753)) (lf 3293521)) (node (node (lf 48930482233365) (lf 8634031089679745056822) (lf 48930482233365) (lf 48930482233365)) (node (lf 104466155454634) (lf 7453250294686092181516) (lf 104466155454634) (lf 104466155454634)) (lf 15772442787) (lf 13690830859)) (node (node (lf 11208532131) (lf 954873077937373256) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 747680008495218710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 110620845065368920025317422) (lf 918844280247222296))) (node (node (node (lf 42334217805837) (lf 8855464061865049227292) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 131956025983066) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448841) (lf 8781442903887011250214) (lf 5436448841) (lf 5436448841)) (lf 3195149)) (node (node (lf 12013707411) (lf 900818887292551220) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 999900281473581064) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973286937) (lf 972891881070067792) (lf 5973286937) (lf 5973286937)) (lf 98965106622488)) (node (node (lf 119859250954386) (lf 900822184887844922) (lf 119859250954386) (lf 119859250954386)) (node (lf 4362584112) (lf 7453376395475658784780) (lf 4362584112) (lf 4362584112)) (lf 131407143526599) (lf 14630469643)) (node (node (lf 125905692565667) (lf 9150620998433449492552) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 7674737329858134196246) (lf 14027399367) (lf 14027399367)) (lf 1076488969238724782) (lf 1026937269984591896))))) (node (node (node (node (node (lf 286725) (lf 14227767320) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 9150666034429723279432) (lf 12148056197) (lf 12148056197)) (node (lf 119310502125705) (lf 7969930271034297679894) (lf 119310502125705) (lf 119310502125705)) (lf 62129454063665)) (node (node (lf 95117487743109) (lf 126454307012636) (lf 95117487743109) (lf 95117487743109)) (node (lf 26391299309580) (lf 9150639028225121796196) (lf 26391299309580) (lf 26391299309580)) (node (lf 114912858317001) (lf 972878685722574886) (lf 114912858317001) (lf 114912858317001)) (lf 3260687)) (node (node (lf 1466515) (lf 8043699249423435006004) (lf 1466515) (lf 1466515)) (node (lf 3557064724) (lf 7969849198544423469064) (lf 3557064724) (lf 3557064724)) (node (lf 14564360392) (lf 118759604682840) (lf 14564360392) (lf 14564360392)) (lf 119855827861528)) (node (node (lf 2147721228) (lf 112162668904506) (lf 2147721228) (lf 2147721228)) (node (lf 5033746499) (lf 972854492306014220) (lf 5033746499) (lf 5033746499)) (lf 131407143297191) (lf 15435874315))) (node (node (node (lf 1335443) (lf 1117021358502264856) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 131955086458956) (lf 15503515811) (lf 15503515811)) (node (lf 129207314784459) (lf 7305703374689027883040) (lf 129207314784459) (lf 129207314784459)) (lf 64877763379250)) (node (node (lf 253963) (lf 9150422824656682041388) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 6493884492663606050824) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 8781650069469870669862) (lf 6107619411) (lf 6107619411)) (lf 3211559)) (node (node (lf 810733704834072708) (lf 8634058110177997701172) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091735) (lf 5903624713299868942348) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967062734) (lf 8781587032269226901566) (lf 14967062734) (lf 14967062734)) (lf 1026919680147488820)) (node (node (lf 10805829783) (lf 1117002666804314176) (lf 10805829783) (lf 10805829783)) (node (lf 14295867593) (lf 855785094202769428) (lf 14295867593) (lf 14295867593)) (lf 66528037642313) (lf 10469212184))) (node (node (node (lf 11074183301) (lf 9150404801462079504412) (lf 11074183301) (lf 11074183301)) (node (lf 12416589961) (lf 128657088397396) (lf 12416589961) (lf 12416589961)) (node (lf 13758980237) (lf 855771897110446112) (lf 13758980237) (lf 13758980237)) (lf 16712130743)) (node (node (lf 927837191354318982) (lf 1080958476085805100) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1450033) (lf 7010438362724686807048) (lf 1450033) (lf 1450033)) (node (lf 14295916693) (lf 972878686393663536) (lf 14295916693) (lf 14295916693)) (lf 3309887)) (node (node (lf 86871553228934) (lf 8855274924974350483510) (lf 86871553228934) (lf 86871553228934)) (node (lf 12416639157) (lf 6272613637970259607564) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 8781650087062056714310) (lf 6913040483) (lf 6913040483)) (lf 1105984)) (node (node (lf 87045020344130017658339344) (lf 1117018059967332416) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1630279) (lf 1071938082557460500) (lf 1630279) (lf 1630279)) (lf 130857656139946) (lf 1116992771199516696))) (node (node (node (lf 9740205138888510980100) (lf 8634031075386093895708) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 1117019159478976598) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 7969786163542802956324) (lf 14966989007) (lf 14966989007)) (lf 3187075)) (node (node (lf 10805715081) (lf 100067638165556) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 828753600028393480) (lf 3959857203) (lf 3959857203)) (node (lf 5973401673) (lf 972881985465417790) (lf 5973401673) (lf 5973401673)) (lf 3309929)) (node (node (lf 14698143901) (lf 12214517814) (lf 14698143901) (lf 14698143901)) (node (lf 96111964126363120197550110) (lf 7305703363693911605260) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 57181383442468) (lf 126452897726550)) (node (node (lf 12013854883) (lf 9150539933640156676168) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 891813891356016662) (lf 48933703852103) (lf 48933703852103)) (lf 132507192090831) (lf 1035937872303685656)))) (node (node (node (node (lf 548875) (lf 131948912230424) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 1026932871938097228) (lf 125906229502117) (lf 125906229502117)) (node (lf 972891882211819656) (lf 972859989864153110) (lf 972891882211819656) (lf 972891882211819656)) (lf 62129386946608)) (node (node (lf 112711552868493) (lf 136349911810076) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 136354743648356) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724066449) (lf 7305766428382346068006) (lf 114912724066449) (lf 114912724066449)) (lf 3227925)) (node (node (lf 46731190542357) (lf 112162266251316) (lf 46731190542357) (lf 46731190542357)) (node (lf 101167217918100) (lf 7969885227341442498568) (lf 101167217918100) (lf 101167217918100)) (node (lf 136354006204616) (lf 130854232637544) (lf 136354006204616) (lf 136354006204616)) (lf 136348502523928)) (node (node (lf 10805813389) (lf 1026922976333447226) (lf 10805813389) (lf 10805813389)) (node (lf 1859779) (lf 8191029990041315360788) (lf 1859779) (lf 1859779)) (lf 1071983720075411622) (lf 16107233392))) (node (node (node (lf 1089541) (lf 16643981336) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 1080980466318360660) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053955576194228418) (lf 8781442900588476366880) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1859795)) (node (node (lf 647215) (lf 1080958476085624876) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 5903624711100845686792) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 891813892698193962) (lf 14295916691) (lf 14295916691)) (lf 3326247)) (node (node (lf 7822230220957683957892) (lf 8855464075059188760628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 6493920523659648335884) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966964382) (lf 999903577860980798) (lf 14966964382) (lf 14966964382)) (lf 100064618528822)) (node (node (lf 1564831) (lf 13690830912) (lf 1564831) (lf 1564831)) (node (lf 14295834757) (lf 1071957876316946452) (lf 14295834757) (lf 14295834757)) (lf 1925227) (lf 1080958476085461016))) (node (node (node (lf 73735) (lf 102265050841116) (lf 73735) (lf 73735)) (node (lf 101166211170440) (lf 1035947767908483158) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465227) (lf 8191246169420499304480) (lf 5436465227) (lf 5436465227)) (lf 66528373178456)) (node (node (lf 3288473613) (lf 119858310889516) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 8191029983444245594120) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 7305766433879904206896) (lf 52232775720983) (lf 52232775720983)) (lf 3227975)) (node (node (lf 18143619768341) (lf 100061330014262) (lf 18143619768341) (lf 18143619768341)) (node (lf 136351858475188) (lf 7969714092754625363980) (lf 136351858475188) (lf 136351858475188)) (node (lf 15772459235) (lf 972891875701358672) (lf 15772459235) (lf 15772459235)) (lf 109960223178824)) (node (node (lf 88521290514576) (lf 1117021358502264896) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217821735768226848774) (lf 7305631311597431685142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1957999) (lf 116553870213144))) (node (node (node (lf 13490069641) (lf 1053928081825906716) (lf 13490069641) (lf 13490069641)) (node (lf 129205167022243) (lf 1117024657037197398) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 8191210142822503530532) (lf 16040714443) (lf 16040714443)) (lf 3178761)) (node (node (lf 14027071633) (lf 918833285130879028) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 6494019600652427411464) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 936857586492899398) (lf 66526426882073) (lf 66526426882073)) (lf 3285391)) (node (node (lf 12550660243) (lf 125356540198966) (lf 12550660243) (lf 12550660243)) (node (lf 860289795624386718) (lf 972878683977744396) (lf 860289795624386718) (lf 860289795624386718)) (lf 15369781412) (lf 704519)) (node (node (lf 8338730055520019054755) (lf 119860189937736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 999900282413105174) (lf 48933166964745) (lf 48933166964745)) (lf 131407411994831) (lf 13422362648)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953265466703896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 8855464088253328293964) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 7305649331493499338784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16174948529)) (node (node (lf 774704907479523460) (lf 98967589650476) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 95119165653132) (lf 136354877866086) (lf 95119165653132) (lf 95119165653132)) (node (lf 941365585509941392) (lf 7674737338654227218470) (lf 941365585509941392) (lf 941365585509941392)) (lf 3277079)) (node (node (lf 83418980732527781374738436) (lf 8855392017465150701620) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 7969930263337716285448) (lf 1499191) (lf 1499191)) (node (lf 6107578442) (lf 8191246185913173721150) (lf 6107578442) (lf 6107578442)) (lf 954848891969896476)) (node (node (lf 1302559) (lf 119859250413626) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 7969714097152671875092) (lf 14161633475) (lf 14161633475)) (lf 66527500755045) (lf 16643981323))) (node (node (node (lf 1409392645) (lf 94568469331996) (lf 1409392645) (lf 1409392645)) (node (lf 12416508069) (lf 119860995244116) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 972878685319921696) (lf 1679437) (lf 1679437)) (lf 2023543)) (node (node (lf 1433745) (lf 9150485875051465343020) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 7453151213295266594824) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 855777394668585002) (lf 1744981) (lf 1744981)) (lf 3309867)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322647) (lf 7453151215494289850380) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376005665) (lf 8781560015069509140550) (lf 6376005665) (lf 6376005665)) (lf 12214919222)) (node (node (lf 14966841503) (lf 14227767360) (lf 14966841503) (lf 14966841503)) (node (lf 15369609349) (lf 8191246162823429537812) (lf 15369609349) (lf 15369609349)) (lf 60480320978986) (lf 954862082686615576))) (node (node (node (lf 1122439) (lf 1116978477548437532) (lf 1122439) (lf 1122439)) (node (lf 58826892337187) (lf 14630469718) (lf 58826892337187) (lf 58826892337187)) (node (lf 5302214727) (lf 8191327234213792120864) (lf 5302214727) (lf 5302214727)) (lf 16712130777)) (node (node (lf 5435957257) (lf 9150620983040286703660) (lf 5435957257) (lf 5435957257)) (node (lf 16174686383) (lf 7010483398720960593928) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 7969885249331675054128) (lf 52232641372183) (lf 52232641372183)) (lf 3162443)) (node (node (lf 48930482233367) (lf 109963377180726) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959832618) (lf 7305658327697637818380) (lf 3959832618) (lf 3959832618)) (node (lf 15504007363) (lf 8781650096957661364312) (lf 15504007363) (lf 15504007363)) (lf 1117002667811340360)) (node (node (lf 2617548835) (lf 7822338331533634011208) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 828753600967917590) (lf 127007486189767) (lf 127007486189767)) (lf 61030076833839) (lf 131948912050200))) (node (node (node (lf 614411) (lf 119857237147676) (lf 614411) (lf 614411)) (node (lf 1053944578930204834) (lf 125358956118106) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092566125297862) (lf 8191327236412815376420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3293449)) (node (node (lf 1543675923) (lf 12080119860) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 891813890416492552) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 1071965575314260038) (lf 66526426865737) (lf 66526426865737)) (lf 3187075)) (node (node (lf 102265185861778) (lf 9150666024534118629430) (lf 102265185861778) (lf 102265185861778)) (node (lf 105015575691422) (lf 7969849200743446724620) (lf 105015575691422) (lf 105015575691422)) (lf 57731273252903) (lf 1053962168632688730)) (node (node (lf 11611185315) (lf 125357748158536) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874249) (lf 7969849206241004863510) (lf 57729796874249) (lf 57729796874249)) (lf 8855513644349823500462) (lf 13690830872)))) (node (node (node (node (lf 1597573) (lf 1053968763756265496) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 9150621000632472748108) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 7010528447911373914144) (lf 120410416455883) (lf 120410416455883)) (lf 974899)) (node (node (lf 918828892453707908) (lf 8855256905078282829868) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719399) (lf 5460866824533992112136) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823225868432) (lf 8191291208715307974694) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3244321)) (node (node (lf 99516339626117) (lf 1053941275965440052) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091763) (lf 972852293282758664) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 8191264200311683235902) (lf 1826911) (lf 1826911)) (lf 11543085067)) (node (node (lf 4228112407) (lf 128655343566906) (lf 4228112407) (lf 4228112407)) (node (lf 15369576643) (lf 747678908983590932) (lf 15369576643) (lf 15369576643)) (lf 66527500755017) (lf 1035913683047514136))) (node (node (node (lf 1122437) (lf 8855247889082935050268) (lf 1122437) (lf 1122437)) (node (lf 12416508041) (lf 8634112170965712289876) (lf 12416508041) (lf 12416508041)) (node (lf 5167988748) (lf 7305766425083811184672) (lf 5167988748) (lf 5167988748)) (lf 7986798679)) (node (node (lf 1695879) (lf 954857684774584364) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 666607518621007880) (lf 12819226791) (lf 12819226791)) (node (lf 5704925204) (lf 891806191687614506) (lf 5704925204) (lf 5704925204)) (lf 3244337)) (node (node (lf 84023517546404981246148614) (lf 9150666023434607001652) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 666609717644263436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6308888608) (lf 8191327255104513048646) (lf 6308888608) (lf 6308888608)) (lf 116557292929088)) (node (node (lf 2214830105) (lf 704576) (lf 2214830105) (lf 2214830105)) (node (lf 1026932878649868420) (lf 936830093333495828) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 131407411962027) (lf 1053941275965161496))) (node (node (node (lf 1122313) (lf 109961632350236) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1117018059967332438) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 828753601907441700) (lf 7449731143) (lf 7449731143)) (lf 136905708208312)) (node (node (lf 9731940489) (lf 136350985551916) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 8191075019440519381000) (lf 16174686353) (lf 16174686353)) (node (lf 5973401685) (lf 8781623053369664536624) (lf 5973401685) (lf 5973401685)) (lf 3342673)) (node (node (lf 48929945329673) (lf 9150539923744552026166) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 7969759128750899150860) (lf 1564735) (lf 1564735)) (lf 8634112179769926238370) (lf 1026937272333533268)) (node (node (lf 11476967587) (lf 8043735289215570313288) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 828759098526138390) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13503521126143666798638) (lf 954873077803057176))) (node (node (node (lf 80999653353768227677749252) (lf 9150611967044938924060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 136354072559706) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965261) (lf 855785095410728998) (lf 7583965261) (lf 7583965261)) (lf 3244301)) (node (node (lf 14161191059) (lf 8412616116499787612212) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 101164197412872) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 999913478834339920) (lf 8120901657) (lf 8120901657)) (lf 100064618266648)) (node (node (lf 119859250970770) (lf 102260353269818) (lf 119859250970770) (lf 119859250970770)) (node (lf 4362584096) (lf 7674737324360576057356) (lf 4362584096) (lf 4362584096)) (lf 131407143526567) (lf 1035953267681312868)) (node (node (lf 125906229436579) (lf 126457259802696) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 7969885235038023893014) (lf 14564270279) (lf 14564270279)) (lf 1974385) (lf 1035944469373550616))))) (node (node (node (node (node (lf 548869) (lf 119852807929880) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 131954818023496) (lf 15369412773) (lf 15369412773)) (node (lf 14564335817) (lf 8191291199919214952470) (lf 14564335817) (lf 14564335817)) (lf 62129789796432)) (node (node (lf 112709673787525) (lf 9150638988642703196188) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741830492172) (lf 128658162139236) (lf 24741830492172) (lf 24741830492172)) (node (lf 132505178595533) (lf 999900283486847014) (lf 132505178595533) (lf 132505178595533)) (lf 3293455)) (node (node (lf 1728659) (lf 8412634130898297126964) (lf 1728659) (lf 1728659)) (node (lf 99517816152213) (lf 8191210127429340741640) (lf 99517816152213) (lf 99517816152213)) (node (lf 16644776148) (lf 1071975470918910040) (lf 16644776148) (lf 16644776148)) (lf 125353386082328)) (node (node (lf 1946320908) (lf 8412670162993851039802) (lf 1946320908) (lf 1946320908)) (node (lf 1630403) (lf 5903633724897170210836) (lf 1630403) (lf 1630403)) (lf 135805189808295) (lf 1117021359509012586))) (node (node (node (lf 1597587) (lf 15704342552) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 136353133035596) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 7674638256163890004000) (lf 129207314800843) (lf 129207314800843)) (lf 2023651)) (node (node (lf 385035) (lf 102266124582956) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 7305541231908302716936) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 7305703380186586021930) (lf 5839151123) (lf 5839151123)) (lf 3227943)) (node (node (lf 954848892909928580) (lf 9150566944242804670516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 6051198665889813790732) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610177917086) (lf 8191327250706466537534) (lf 122610177917086) (lf 122610177917086)) (lf 12080701492)) (node (node (lf 12819112095) (lf 13422362688) (lf 12819112095) (lf 12819112095)) (node (lf 15369609417) (lf 936849887495585812) (lf 15369609417) (lf 15369609417)) (lf 13282160193960349040712) (lf 900814488306286616))) (node (node (node (lf 1220741) (lf 100066027552796) (lf 1220741) (lf 1220741)) (node (lf 828759099600830600) (lf 9150666041026793046100) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027432077) (lf 8781505950983259668512) (lf 14027432077) (lf 14027432077)) (lf 16577781943)) (node (node (lf 1187857) (lf 1116987273641639980) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 7305586267904576503816) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368533) (lf 999900284157935664) (lf 14564368533) (lf 14564368533)) (lf 3350935)) (node (node (lf 100065692762246) (lf 9150422830154240180278) (lf 100065692762246) (lf 100065692762246)) (node (lf 136901614297269) (lf 828750301761896460) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181475939) (lf 8191327257303536304202) (lf 7181475939) (lf 7181475939)) (lf 524299)) (node (node (lf 88521290514576) (lf 15301640256) (lf 88521290514576) (lf 88521290514576)) (node (lf 56630687899719) (lf 6493974572352735019030) (lf 56630687899719) (lf 56630687899719)) (lf 130857655943338) (lf 12214255640))) (node (node (node (lf 9740205143286557491204) (lf 8855392004271011168284) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129205167038635) (lf 15435874390) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 972878685588357156) (lf 16040730831) (lf 16040730831)) (lf 3195139)) (node (node (lf 11879456905) (lf 8412553066105004310580) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 7969741112153366380552) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 999903583229689918) (lf 8120901719) (lf 8120901719)) (lf 3342697)) (node (node (lf 12550643859) (lf 119858981978166) (lf 12550643859) (lf 12550643859)) (node (lf 11732417495893935505438) (lf 7969786150348663422988) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 6778798116) (lf 131948912230407)) (node (node (lf 15235080355) (lf 116561655005256) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874311) (lf 909828289865531414) (lf 57729796874311) (lf 57729796874311)) (lf 132507192090799) (lf 1053952271081603096)))) (node (node (node (node (lf 286739) (lf 136347495612440) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 13690912844) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 8781623039076013375510) (lf 1663051) (lf 1663051)) (lf 16175194321)) (node (node (lf 95118293049477) (lf 810742495222071340) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 128658296356966) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 7969849215037097885734) (lf 132505178579089) (lf 132505178579089)) (lf 3162391)) (node (node (lf 46732801155093) (lf 8412670159695316156468) (lf 46732801155093) (lf 46732801155093)) (node (lf 828761849185206420) (lf 8191246156226359771144) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1794139) (lf 7453376422963449479230) (lf 1794139) (lf 1794139)) (lf 1105944)) (node (node (lf 10537312397) (lf 1080966172667199546) (lf 10537312397) (lf 10537312397)) (node (lf 13624729795) (lf 675621314945531924) (lf 13624729795) (lf 13624729795)) (lf 1108012517094375590) (lf 16107044875))) (node (node (node (lf 872488965) (lf 8486276978811053899804) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 1117009263874195540) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398221003) (lf 855785095008075808) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1859763)) (node (node (lf 81605370723245044590002182) (lf 1116987273641459756) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 6124985639985762959368) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 972878685991010346) (lf 14698569923) (lf 14698569923)) (lf 3162411)) (node (node (lf 954862087519248516) (lf 9150611980239078457396) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642841239) (lf 828743704692031500) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610177917086) (lf 1071961172301643838) (lf 122610177917086) (lf 122610177917086)) (lf 981884783385329718)) (node (node (lf 1826975) (lf 116554004594752) (lf 1826975) (lf 1826975)) (node (lf 15369576581) (lf 855765300040679444) (lf 15369576581) (lf 15369576581)) (lf 61030076604459) (lf 1116987273641295896))) (node (node (node (lf 188423) (lf 1026906483658850332) (lf 188423) (lf 188423)) (node (lf 101166882275464) (lf 1053962166686400598) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465223) (lf 891800694129475616) (lf 5436465223) (lf 5436465223)) (lf 8121139304)) (node (node (lf 5435957261) (lf 9150611975841031946284) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 675614717875765256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106488855) (lf 7969849220534656024624) (lf 48934106488855) (lf 48934106488855)) (lf 3260743)) (node (node (lf 13745439023113) (lf 12214337590) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 7305649320498383061004) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 8781623070961850581072) (lf 15369789635) (lf 15369789635)) (lf 981894678989979720)) (node (node (lf 10805821584) (lf 15704342592) (lf 10805821584) (lf 10805821584)) (node (lf 98531217821735768159698950) (lf 7969714098252183502870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929895) (lf 5771886616))) (node (node (node (lf 900799099506311300) (lf 1080949679992782876) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 837765199746654370) (lf 16107044950) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972615) (lf 7674737337554715590692) (lf 14966972615) (lf 14966972615)) (lf 3211529)) (node (node (lf 14027202705) (lf 1026919677798383668) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 7010555456314998652936) (lf 12148170899) (lf 12148170899)) (node (lf 5973385289) (lf 972886383511928902) (lf 5973385289) (lf 5973385289)) (lf 3309935)) (node (node (lf 14698143891) (lf 8634112154473037873206) (lf 14698143891) (lf 14698143891)) (node (lf 105015844192430) (lf 999900281742016524) (lf 105015844192430) (lf 105015844192430)) (lf 1892455) (lf 1106006)) (node (node (lf 1351717) (lf 8486529204579442917448) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 101165136936982) (lf 57729259986953) (lf 57729259986953)) (lf 131407411994799) (lf 1026932871938015256)))) (node (node (node (node (lf 1106053) (lf 1080989262411497496) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 9150611993433217990732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 828753601639006240) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 132507124760752)) (node (node (lf 918820095555379332) (lf 819749694476828716) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 96768634421388) (lf 131957099724906) (lf 96768634421388) (lf 96768634421388)) (node (lf 8855378520966094717072) (lf 7969885243834116915238) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293463)) (node (node (lf 99516339626131) (lf 9150539922645040398388) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 8191291192222633558024) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070923) (lf 891817186803892286) (lf 14967070923) (lf 14967070923)) (lf 1035913685262712860)) (node (node (lf 2214846487) (lf 9150611983537613340730) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 8191075026037589147668) (lf 15235375299) (lf 15235375299)) (lf 57731273498697) (lf 900805692213133336))) (node (node (node (lf 9463472261) (lf 7379508363183486566428) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 8486529211176512684116) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 999900283084193824) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495)) (node (node (lf 1695889) (lf 109962706092076) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 7674512142180183867400) (lf 11745452199) (lf 11745452199)) (node (lf 5906276434) (lf 8781505956480817807402) (lf 5906276434) (lf 5906276434)) (lf 3326251)) (node (node (lf 47832447000599) (lf 8855491096656953032756) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 7674512144379207122956) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973352481) (lf 7969930297422576746566) (lf 5973352481) (lf 5973352481)) (lf 900822189115768890)) (node (node (lf 1318945) (lf 125351037157440) (lf 1318945) (lf 1318945)) (node (lf 15369674885) (lf 891794097059708948) (lf 15369674885) (lf 15369674885)) (lf 60480320782378) (lf 98961818288152))) (node (node (node (lf 1237127) (lf 10469507100) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 1035953265466703958) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 972865487422292000) (lf 6375989323) (lf 6375989323)) (lf 16712130745)) (node (node (lf 3288604689) (lf 126455380754476) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 7305631303900850290696) (lf 11879686289) (lf 11879686289)) (node (lf 4353854988144777773126) (lf 7969930285327948841008) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3195211)) (node (node (lf 48929945346057) (lf 9150503894947532996662) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325099) (lf 828755799320117260) (lf 12819325099) (lf 12819325099)) (node (lf 15504007331) (lf 1071975465952804952) (lf 15504007331) (lf 15504007331)) (lf 13422878792)) (node (node (lf 2885984291) (lf 9150503904843137646664) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 7305658333195195957270) (lf 127007486173379) (lf 127007486173379)) (lf 13503521126143666995278) (lf 136347495432216))) (node (node (node (lf 1155085) (lf 8486529180390187106332) (lf 1155085) (lf 1155085)) (node (lf 1053944579064422562) (lf 126458467762266) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1712209) (lf 828755801064947750) (lf 1712209) (lf 1712209)) (lf 3326217)) (node (node (lf 10134659219) (lf 7527172400960118521908) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 936849886690279432) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865689) (lf 936859785516154954) (lf 66526426865689) (lf 66526426865689)) (lf 3219847)) (node (node (lf 119857371906194) (lf 131953610063926) (lf 119857371906194) (lf 119857371906194)) (node (lf 860289795624386718) (lf 8191210129628363997196) (lf 860289795624386718) (lf 860289795624386718)) (lf 61029808136231) (lf 1117012563415990362)) (node (node (lf 12148056227) (lf 8634112164368642523208) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745161) (lf 8191210135125922136086) (lf 57730333745161) (lf 57730333745161)) (lf 1080995317913600174) (lf 116554004594712)))) (node (node (node (node (lf 1204359) (lf 1080990361923141656) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 126457528238156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 7305676353091263610912) (lf 129206509478091) (lf 129206509478091)) (lf 811091)) (node (node (lf 253969) (lf 9150404810258172526636) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 5534653800828964536328) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 8191327237512327004198) (lf 1728595) (lf 1728595)) (lf 3277089)) (node (node (lf 117108525670533) (lf 1080962874132316212) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 8781623031379431981064) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087639) (lf 909831585313407038) (lf 6376087639) (lf 6376087639)) (lf 98965106720820)) (node (node (lf 6375596055) (lf 131953878499386) (lf 6375596055) (lf 6375596055)) (node (lf 14295867587) (lf 765693307493105684) (lf 14295867587) (lf 14295867587)) (lf 66528037642341) (lf 1053928081825431576))) (node (node (node (lf 10000375941) (lf 9150395794262824747036) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 9150621005030519259220) (lf 12416589989) (lf 12416589989)) (node (lf 5369339916) (lf 7674701306558673305632) (lf 5369339916) (lf 5369339916)) (lf 7986798647)) (node (node (lf 1433759) (lf 8634031084182186917932) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 5903633718300100444168) (lf 16040452263) (lf 16040452263)) (node (lf 5906276372) (lf 855785096081817648) (lf 5906276372) (lf 5906276372)) (lf 3309873)) (node (node (lf 84023517546408279781031942) (lf 131953475846196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 8781316788803793485836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51682952740896) (lf 972886378143219782) (lf 51682952740896) (lf 51682952740896)) (lf 9060401216)) (node (node (lf 4362346525) (lf 1053962166686400576) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276696379524) (lf 8191327227616722354196) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 131407411765419) (lf 1080962874132037656))) (node (node (node (lf 40133852209157) (lf 9150503880653881835548) (lf 40133852209157) (lf 40133852209157)) (node (lf 102816082665643) (lf 15301640278) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 7305676355290286866468) (lf 7449862223) (lf 7449862223)) (lf 2040049)) (node (node (lf 10805715085) (lf 8412535051706494795828) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 720650714149552136) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106603593) (lf 891817192172601406) (lf 48934106603593) (lf 48934106603593)) (lf 3318163)) (node (node (lf 48930482233353) (lf 116560447045686) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356244535) (lf 8191120057635816423436) (lf 35738356244535) (lf 35738356244535)) (lf 1876069) (lf 1035944471588290644)) (node (node (lf 12013838499) (lf 8486457146985404858440) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177416278150) (lf 7010555464011580047382) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 13503521126143398363182) (lf 109956934729752))) (node (node (node (lf 81000833945388945089052676) (lf 125354795368476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 8855473108646722584676) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965257) (lf 891813892429758502) (lf 7583965257) (lf 7583965257)) (lf 3293453)) (node (node (lf 1237139) (lf 9150485879449511854132) (lf 1237139) (lf 1237139)) (node (lf 3557179428) (lf 1071957875511640072) (lf 3557179428) (lf 3557179428)) (node (lf 66526426767385) (lf 114361558171728) (lf 66526426767385) (lf 66526426767385)) (lf 109960223064088)) (node (node (lf 1286173) (lf 1116994970222854202) (lf 1286173) (lf 1286173)) (node (lf 35738289045536) (lf 7969885229540465754124) (lf 35738289045536) (lf 35738289045536)) (lf 127008828350631) (lf 15301927012)) (node (node (lf 12148121765) (lf 8855491107652069310536) (lf 12148121765) (lf 12148121765)) (node (lf 13490512009) (lf 8191246163922941165590) (lf 13490512009) (lf 13490512009)) (lf 62129856913489) (lf 1053958868151468056))))))
set_option maxRecDepth 524288 in
private def p30140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e038808284b701cc12d43cb80a60f2a03ec07100f9105603a84148793014c1e443cf80a60f3a1e6c0530799086e028821a843f014410f421d80a2087209fc04f027d04ee027813a827b013c09e4139809e04e2209c0750825105e03a841680ff01c403f46ed88fa10e212ec07304b9106603a84188dc71bcc371468d8de61a32374c6f51c59198e37a86628dcf1bd437446d58dea1b52363c6c70de11b9636386e68dbb1b1c36e46df8dbe1bba350c6df0dc91a7e376869e802b1bdc00a46678dee1a8200ac6670029198e33180149c0703440268e029ba301446e84d7b80b635ea6b7c0591add08c602c823087b7016c1ed414b80ae052a037c05500dd051602b814487bb016c1ee43df80b60f7a6cdc38f1b35363e01e8d8e9abb01646ae46af8d5e096a738c63f0c49380e70180608d53015c3544e6f8ab200aa736c0f7028f015c0a34dfd81a637f20a4c057029139ae14f80d706f20b2a734c057034a05221f0c05b07c1399e0d4852c9ccb06a40e780b70a591b1636f86c497cf320418b8be68db31b1c36c4e6381ea053409c4e61804e0f0272fc1af1ca5397607c802a9cb706940624d81807a3602342c2bb0bf508660288218815f1a140574a13886e284a72cc051062e379272bc0ef1cab118c0624e5381de394623280c4905f20bc0404e4f85aa0312726c3790389392e364866c9c630e147184de59bca02ba6e8c2a31ba139260778e468daf1bdc36b4e47855e0312340c04d015e1a0437a866d00ca00146e94deb85b60312366c0af1bd604ea341c0af0d021a0c37a86f30cda1b3403180070791390605786810d061bd4379866d0d9a39041e44e4586620dda721c05905620312720c00700c938fe18b86aa9c7b19043124e3b805e0202359c6710d6538be06984551c5d38de226804d070a38da71cc04d1c6f0fa41e546898d1202ba71ac0af0d021bd433680649c6701340a9813a9c6316bc20c4e2f87de19a602686689c5b1a0405744d189a218926e9cdd3043138a60268e289c5719c435e4069809a01a2714c03300c1389e0a980d1053a1aaa712c04d1bc1376e1bc82ce8d5701346f786df0d56085c00780051bb537be02686750d2e37ba6f2cde504391ad636f86b49c4703dc710c0570366051270fc1dd05251b4e36386d2905f20bc0574e1d873a35e2701ce030389386e02680c900fa018c70cc6710cf9385e252851f0a2537ce159837284b301cc12c48658346064a33fc6b50dbe19fa3ffc0e1051e37ca3cfc79f0216043c432479f8ffe044c3cf4e15894613dc25c46878d0e02ba6d5c2e506011abe3578dab0595384e6b68a6a9c2306b41bb4e0f8b2a193a706c2e506a5382e23380c49c1311cc29546a381ba1a8a0a1c05703620c940a14e0785ca0bfa702c6f50d5d1a9e37986a69c071a74338c6f30ce137f60288dfc9c03054c0e24dff809e02bc6f5813e8d7703b40e746b18d621aec1664dfd8062018233dc6f70cf5373e6e782cc9be7010404a4de98dee1ac26f2cde90d4d21de0288df2905f1a0437a86788d4700dc04a466b905e20ec0f888768ccb1a8c35586650cd619b43688de49bf71a0c0574669815e1a0434186650cd219b43668de59bca01926fcc0af07961a0c6fbc6f30d9937d635586df0da137ce0ec82189be30e1426a83ce9bdf018400181388d771bdc35d4ded88c203126f3cde7015d1a4e37986929bd71a4c6f4c6f30d05379e3428da102711afe33586be9bcb001c1e5468f8dea1a3a6f1c04f006603440a98de180c20dc605783710cd9377e1fd83bc9baf375c3514ddd8dea1a8a364c6f50d911aa607b81428d2b1a5437686a89bb704e40308dd98d1e375e37a866c8d171bdc3454dd58cd61aaa2d9c5470b65374e35580af0cd61a1a6e8c1d9042d373e05786b906e31bd4340436f86e202fc1b74dcd89f2372e2d2864c83cf07940f386329807300c5eb85731801372631b859d0c99371e0e187aa9b8b0ba41864dc3836a0dcc6e0c0c30a5936fe0f0802a9b7b070c1be4dbb837e0df218dc137063536e608381050c6536de3198db5804a009c2ae4db38c8213a409b84d89b630ae4137449d856e09c2249c493016e12726c2c4df143b128425b4a1b8032009c1dd4a17871e361250ac469071e10ca509ca13142a164c2cf8a1c942b288c2ca8a1a9427285c50a8599142536be6d78b1507ce2c326d7cb1116320fac5854dad859a1a8c6d5c6f50d7136a605980b70a4d1b0637a86c09b4f02dc06081c896230fc41f28b1087b3016c1ec4da580aa03940374da38d9e368637686949b3f0bac1854d9d817a00aa0f0c1df03c218ca6cdc05b08d20f626ccc46b0865365e18481249b2b11cc0624d938352149a6c8c6430cb9363e0728055081601ba6c6c0f7024d074605880b90399072e0e880b30395362e232849a9b1303ac16f4d87856a17e26c2c4690855360e0d481c69aff0e246bf452988c6016c1fd838707b5149629480c10a49360602a80e9081201ba6bfc4411afb11842154d7b88c6100c1ec4d79842207f40154d7789fa1942288c4110a2135d615d82729ae7078c1374d71882214526b7c5851ab935b631c84ed0ca135ae08381769ad3139c2788a2c9acf18ec3284d65895612b40154d638ca2187417f4d61859218326afc2e706be0d426aec1e3056e08c26adc51f094a1442141c2c90505) (ReplayFast.packedGroup 6 0x30405b81cea00b17b42a985889c8b0af47225003816e02d42fd5001888a3ffe1c4842a9ffb013c0cf8686872f0e5c31948618546087a41cc047077a0f04263840c8b7711b42dd839708591fee41c87fb0f36043c43047fb8216044c3fd48398f7220e4086890e8df71be438081130df51c8e3918711021e1c52391c10d02161c8a7fdc05701893fe603d81889fef18dc3264ff58a8e158a7f9c61b09713fc60d38f829fdf187c2b34f538ada01247a94fed8a9a09842e24feb85de046c1884fe981260a4a7f3c39d075e00aa730c0191cc13f96021809c9fc731dc64085af19153f860ff83129db33b640324fdf89f219427eec51d0a793f6e31f85490c493f6609b8bec9faf11f429c4fd58822356a7e9c2070ad93f4631d864e9f9f0b8c7e54fcd85c60c027e5c10b06013f262ef86df0d0d3f1e0f88e069f8b151c2b24fc389e23cf27dbc4f31f6d0c6e320831a9f83128427184b89f7f10442dc4fbd894613cc08784b89f7700bc785c4551e153ee61af837c9f6f128c25c4fb59bb204e27d9c0430131135e30c861f09ad0d4612b835083d307a40f586329f6301cc14d86869f5f14b405984989f5b03bc24c4fab88b20e142bb83ce9f5301d422b86e89f4f0aa40d08dfa9f4b038414680989f4706b41ab81749f4303ac0d380c49f3f03ac0d480c49f3b131c2824f9b855e0a2c7ccc1dd04dd00ee01d806e93f3168c2cf89f893e316642ce859513e13e5e25185129f2b151c2b34f9385920dea77dcefb07913e4659c815716453e3e07680df166d3c1e22783e91e0e0f327c6c5af0d613e2e017843700fd1ade36386b69f1301140954f878b0a08c27c2ce790cf9386670c807c9f070ae40624f8181a60182366c04f0d991ace35982589eff09f47bec1d904b13dee024802a9ef3075c13f82589eef191c3194f75816e02d42fb4f73811a0a4a12dc29b03ae09ec12d4f7188ba15c41e54f6f8c060b3a7b6c1ab02913d662348f589b630d5c6d84f6b80f610fa7b4c0e101313d9e04981929ecb11cc6c34f638942137425c4f618a8a15927afc1ff061504be07c8174825304bc00c81289ebb11cc2fc4f5b81c612627acc38f07b53d5e0498296878718842b343b9877200741e14f5581c602627a9c38907753d4625484c8850b01c40398284841b08341884f4f89e219427a6c62d0ada01241c583ba861f0ba41874f4b89c212e27a4c54d0b853d1e212851a9e8b0b841804f438aa200aa7a0c62306a93cfe15c83729e7b12e430d86509e77070c2a04f398aa2153c0154f378c72139c3284f358952146a6f5c2d31bd53cce31c86509e63136c3284f2f82420c42142c2c905093cb608981869e5713843284f29840e0c2a793c2670b893c962a6856c9e47099c1ad4f2185ca0d5278fc1dd04e13c7631a8650887711f421d4f1b80e23c660df81849e2f151c2dc4f1589461452708c2b906ae3842789c0510da237dc6ea8dfb00160862788c07508b21ba2787c38707fa0f62786c043012d3c2e1c283ef1e130f2c783ce4b00c93c160d480ed1ca13c0e02784d51be2368c09f4f01830201f21b2c29f06f20d9277fc5530b853bf614f83790d0e1b141b24efb9c96018a77cc037012d3bde0d580ff02e93bd62a985f69de717fc2b885da9de3041417581749ddf0de40cc8e029ddb067418b81389d5703e40d1818b02e905e60ba8179020e146a358c27b03ae1ac2190c401028e0c847554eeb83620512774c1b50a593ace2fc8eb30bed39be2ad8e6e9dcf11942964ee58a1e1492771c02701f603f41f08ee18af61604319452f8a1e14ba76fc55d0c653b7607581ce9db702fc0e7432d85660b7a190c321065a0e4e1c983910c653b666eb821897cf2f9c6704ed79cc60eea76acdd7042d3b4e174830a9da3386403f4ecf8366052a766c2b50c220b7a765c61305bd396e02b8e5a9d9315142b34ec7854e37ea762c0c30929394e15981b51ca536560da8d949d87049c09780fb06153b062fc85f70aa6172275fc5e501893af62398e949d7711bc1f04eb9853a15cc30085da9b2b0b046ca4eb788de0f7a75ac54d0b911a36346867c9d67154c2c74eb1870e3abe23783d89ce719c434686931ce6018a751c4631d453ab62b586329d57118c1ec4ea988c61252753c2e506a13a9605a80b306e53a8e1c383d89d430e1c1dd4e9f80520ef21a9c2e706a53a7600383c89b5b0a742b986011b5a086274dc4d5027d3a6608b81f700553a5e0bf81249d2b0b042fc4e93836a395a748c5c90a9a156c1094e8f870e0f82746c56f07c13a2e0f082129d1311c41ef4e8785823a1623880c48d630a6c358825a9d070b041b94e81804a040418682129cff0d741be4e7d869e0db273dc67100d139e633880609cef038c22380989ceb1acc03046af80e609ec0eb86ae9ce7045426f813a9cc70e341c586329caf0b041ba4e3b85c60bfa71cc1a7039d38ce076849486830f8c2854339867218ac1a04df59bea0f2a718c1a5039d1abe14d86ae905f01c44174dd380a2374a6f2c0511bc938be03a8e2e8ccb014c3324de3832e378a6edc29f1bb538b603a8e309be3115c6f84e1b80e2386a713c1971cc52c4602d8e568def065c71946f5832e389a379c44f1c711bc60388e3a8ddf0fcc5884065809a0192030c04d00c1019e026806680c70134031421780a2085a040c0710101)) (q (ReplayFast.packedGroup 6 0x7c00b8bb319aa2ff464b80d3033e0a7422084471a622dfc03a84571f5200bc6e7867900fe0a040bf8d9718e12c4e1f1870095e33c24573cbd10a7e0f8c38083e3017a02c424a805b00b2015c02a804b15e22c345658ae708b6067c58e85750882111c5898aa91be2033480b4bd197a22f125dbc05b00aa34dc5db4bd187c602f4058861509352f1602d805517a21bbc7ed8bc516153f6e1f583ed16312f467ed8bd117893f6e02d80551b5e2c7269dc1d91ba534de1f68bd187de0fa46a64877854621da5e2c05b15752ede6d78b1d00b601546d783e516312ed61f78cfe963f0fd46794aeb98660fa46184ae98c3a0c0255dcabb07e60fd469f4abb9a6e0fdc69d474187ea2eda384c60f1789164626787028a7f01542c8853f20622aea29fcfdb0dfa16441f1805b00aa14fc2858b0c8a7f1bf45e88591068214fc574870915d615dc5da47098b9a016c02c85710b1a1c240e1874095d30f8c37e80bd0162015458f849b15d22c5258fc3e30dfa142c02a8b150c1e2c7a575c05900aa2baa5dac5cd0dfa016c02c858d17691c1e38686511b92194c31a87090b461c1a819c54b0ad91df62ce85a30ef940be36b86a497870aa471f45918b221bf4819903517862f448174bc387da2f0a81ac3e30dfa2ba2819c3e30dfa0fdc1f7850b205f02f405c805b0a5a34f25e1c0bd205e354a2c8c59107de40c45e14bb58ca61e0a2c8c0bd0172016c2968bb48b1b1644313858ca04f02e4812c0b1039d3c2602d8f089fb71bf45e84f099e120fdc1f68cf29e1333bc1f78d049ab300341e74cad8c2a093a590ccad04fa3302346c1810d190d0659083f507e60d041f186fd00b6142c69f4b9380b6015c5e6814f17252f6621285c296431bf45908bd189f213943b54b2180b60d0402a8b0d07c61bf428543418dfa0d02574c4c70a190d0602a83e707d20f941a08b1c95bb0e14209468d80fe1a3408a472980b6015457a83e715f91c8e02d8055157a0f9c55946fd8e521c3c37e815315d2136c29d46fd8e521bf405c80b10e1e073c57484db15ba409c0ac8501204a1c8c25dc4a109752b7605e80b900ae14b45e84acd802600147844729817202f402b80550e5214b456647298e1e1ca409b873f206240d2394c0b90162073c05e80550e5214b456e47298dfa02e4058870f039e2ba400f8017204e1ca4280876502560d245ec46fd81721bf405e852d1641351602d805700aa2b3c1f38ac69a87016c02a8adf07ce2b5a64cc2e31fb530462a2856297b3015c02a8d589643016c02a8b211a860fd45874b2187d20f9c5904ae997b21bf4574903100b6015458d83e91a792ba637e847715d22f6405c80b100ae1bfc6a28349039e409c3958bcf026e1d325ecc6fd08ee1c04574c05b00aa10323b2c645068e408237ed0310df91c0638084e909f61d32380c6ff09ca1c0a37ecae900b21c0464f8057181640cc81b8765017602e405881cf18aa054c1a486fd062e0dd4693470195d240cc02b8c99180e40dc02b805b17fe0fb405c80b1039e2f44068815f204e1374380805700b62ffc02c8bd90c9602f40588069182219d41d285750d4212642fe85aa993340cc2678ae9206e055c3b2834900b602e402c8c9901761bf418b83751a2940de02d805700aa2c6c56684cf161d40ce819873f0e0640d605c80b100aa070c0e78adc9deb163c77a8590a0671cfc8198703017202c402b81c3039e2f42819cae90e7e02e405881cf0e06070c0ab8c548ecb2ba4818805700b601646818cf117da321c267865d0c861d942ba8d08a06302f4817c0b90a59351605c80b100ae3514817815702be073c5e4502f9a8a02e4058805717d6054c0e78c349a8b02e405881cf1a8a015c02a902b95f205545614ae9817a02e42968ae89ab332946ac8ab100ae01547ecc14d1585356602b8ca51a8b01545694ca5994a054c0ac8b88994b2e440a78bc8993b087c34a813e95d3196c57480bd016233f45cbc65f09352e360a98c3695d31c3c05e80b9016214042968c9d15d2073c6524ae9817202f4296801f002e2e34095834715d12e3602b8055171a2b340a68aba971b015c5cb815917192ba605c80bd0a5a2ba405d8057003e005c1ba87291a8a2e5c0ac8d591719351602b8055159a0c5c5834ca580ae015456e8b9717a13276652870f017202f42968ae900b6016402a902920563f6464e8d450c26093a816cafb17da053c5d54fd9817202f429680571fb1329638780b9017a14b402b8ca50cb640a48158fd98e623f643b24b97817202c400f8017029e054c0e78b971ab30d2c0954ae9817202c402c805700aa2ba45ec8153039e306a652c0bd0176016c02c856f0bf2328e6a28ca3193215c46524d459ab2350c2b98d449ab315d42bb8d58993b016c02c8d511a7215d464e502b817a02ec02d80590c86163c2c8865f1de940a605d80b900b2015c19c8645067e0bc41b9472983861ca2813c6ff03861cea391c1c30e7d1c1e80f87068df71c8c37d50258e02070c39e502380b6015c02a8be515ea054c618502180b2015c174833ea03f016c02c901d8a96163a80dc10f1ec5406633986cf07d20f2400380628b8316fc2e0858886cb06641b25017853a3c4a80ac29d1ba519963328218a02718b431881eca02306ac0a2500f85560862806c03701ba01ba805cd9d07b5402623883daa00f) (ReplayFast.packedGroup 6 0x304c2c681810aee1c5a383c3e315661c1a1a0c53f0a12015c02a8729153e06040db804b02120f8c05e80b103260d04564849b00aa015c02c8ac100b6183c567858d0aea1c5a394c0550a12015c5538d4515911c1e02b83e907de3022378c18d012d164625184b68a132aa41f185910e52012c29f80bd0162016402a8ab70de2053c38385090cb62b1c8138ad115b215d43c1877d07621252563c14f07c6016c02c858d017a02c402a902715b2183c24d470780aa409c56f46f180961bc42c884db0e0d2ade2c883e30a1614fc0a6804b0de31bc437e4ab5893e12da554c34100960fa48138d428e7f178c2c646f9862a38422c8c53f0b22053c02586f10df2164429f814f0dfa1c3237cc04b0b220fb41f786528b2314fc37c804b02a2164237ccab500aa14fc084873f15b60f8c55b8ab3155206040c986f8956f015456d834116291cfe0258bb700aa02e40588ab5039a0f8c05e8495154e2aa40bf8435036e1cfc2968b1a8e7f14fc01a80f500961354557873f0d2219ec03f80cd07012ad629f8055029a409c56d4ab3817a02c43b94aaf833e135409d4705888235fc7a883ba8d67067c09c404ba04e012a346c2c9070119f611f856c80971c1429f805b009630c43468c250cfa1acc627805b07c602f405883f5092a312a359c05b0d66313a33ec05b00ae2f3407a8109172600c41f18023002e2d2c0648aaf156619f403f8435047e3054714866f0d16045425a83ba9567016c5a580c902122e4c5594aaf80b62d2c0648057179a016460c8109172600c40bf8aaf187a06745e14aaf803e02e40ba834f00b63e8c60f8aaf04fe08fc60a4aaf80b2016c60c81d90546032473a82588d1b14fc02d805700962f3407a8059183204243828b930172007c6fe829d0cda38143478eed187a1a340bf8aaf16963e8c0ba8c1f069e3dfa557c53f0e0a012c02d868d02fe015c5e680f502122e4c02c8c191bfa19b43478eed0cea1afc14e80d30162005c04a827906fa0b2a359c3f5088e312a346c05b00ae2f3407a81091726016460c8dfd0cde1a2c33d80d300620f8c08a84b50d1a312c02d8023002e0eec21a844700fe2d2a346c05b07ea313a025c34100961a34382853f00ae016c5fd80f502b2034401883e3178a0184337868b022a12d4282404b8d1a1c1429f815901a202e4058805b00b2015c00f801702fe06040258c9517f62df40cb809502ea09e41a78aaf0ffe0a346378cbb1c52075415186b2955f007c05c8175069e015c02d8bfb00b232546698ab51bfa38fc3368d111c0a3e8c7be8cba80971c1402d805707ea300438283f500b6016464d853f02fe1c141fa818100b62e04382853f0162005c04b809500961ffc14683f500b62b1c2228ab718e632f403a8aae958f11342228ab780b634ca025c197003e02e40ba83f502b2034402d8ab5158e2adc025844d1a652b1e0588017088a025a55bc07300ea32e41ab8e3f1a1d2ad602d801f053a0aa41518ccd1f46329a025c19702b20344018804b1bc12abe1518de28d1b1a340cb87050a7e015c02d815901a200c41f180bd0162125421a8061088e19bc5a0867b0e811a36382853f07c602f4058849509361a345538aae956700c473c4aaf886a0564068803100b6012c30a860f00c219b4337867b0e822d945c1829d08823c445bd4aa7817a02c41f18773888e1252346c0bd01620f8c24a870500b614fc02c8c7f0d1a111c5aa468d80ae016c02c8bd701ea02f40588495086a0564068803103021d04346867d096a39cc2848c968e0b015402d8057158e14fc382902715ae065c07a814d02761a441f1877316160d0629a83408ee7015402d8ad7017a02c424a8aa7006a1dca553c4350cf6015402d87730e8306043a04773888e2a9a3a0c0cb00fd1c8e01a80cb0d191c1629f805500b60f8c05c80b10e022c3428586fd0e0a2c2c29a81cf15ad1c1602d80550e022c3428586fd0a3a141402b8ac7017a02c424a902715ae053428f87050952110428d47098cda0182378c4d50e0514fe57383e3017a02c401180170e8214fc1dd84c70de20fa41f7849517791bc602a83e30046005c1dd84c7017a02c43918495156d14fe3948ae707c62e1402a87410a7e015c37884d515560fbc5c746f18ee614fc3a083e3155e0fbc557843508b602f4058805900ae2ef45ce8b8f0882111c24d819f17722cf41c286f11f561c22378c0c900ea01645ce80bb009600843658df70dae19ec6fd84150de20a8c2d6827904e22e7a557c055086a116c05c805900ae012c00f8ab715562abc2208447156a0e1455e85751be21b2c36b84130a1e05dc81381928ee71d0402a83e907ce2af23a0c05b00aa1dcc5d98bb10e822aca5d9c72915ce0f8c5c2c4c70a13196c2844b1f84ae357a3b9cae707c614fc28e8729017a02c424a84410a0a130428d865b0762136c58987730eee168c3294b138a3e1dba394c3e3017a02c402c80550e522bc6656849a8e5301545788729176a2bda394caf107d21ca2578c05500b62bd458f8cec95cf2f1429f8bd115ce2c4c5784b7f81a60a7437486cd0cda000c0304b1396260f8c05e80b1092a10d402c805700aa012c00f801716fe0fbc5e08cdb19423034220844701a60a740cf8d49170a3ea4017824b0cf201fc1848e9696ff2c4c1f180bd0162125421a849b0bfa016c02c80570096))) (q (q (ReplayFast.packedGroup 6 0x29cc4df8a4f012612fc25b81091fde3d9c0f781b7052e0b141c04a4f89ba293a808c4e71451403e0878e149f5f137452e4fa78cbe2a627bfc1ef1efb0b6414b4f039e2e24ba779c22b0b1939e6013801d025537f61d08dfd1c4f02f42194dfd87420ed46e6c1670055365e129840f1b2d29462508a509b973c5c53a4b7d96fa16e23fdc1eb1cf116de13b8029086513d67be85b70ff6094c20784f51492292c52285b9074e18646e689e689eb372c37d85b70ff6094c2078e271bfa16e430f8621096e13d41d3898710b9389e129840f153216e4446861f022612f26e5c919081e094c7be85b70ff6250449d893f0b7218641d3890109ea372a6d7c1ab01fe05da66ac0ed093521b628f853a8ff716dc37d8253081e1fea425c4e110d91fee6cb8cd510961fec78b887e8ff7044c3fd8e2699ab37f4522488b9e2e16e443e86191e9d16de7be86fb142a094c781846d19aa3ebc1d38fa7081e3dfc77985b7140e29ec44584ef094636ba7e1cd5b14dd3ebe2a58f8699ab094c2078faf19aa212c78b887f1f8629d27d7c93b1f5e29127edc5450b26158a7d7ca791f8622222dbcfaf0b72128c2a485b711093f0e08984a309793eae6ad8a6a8b6f044c2db8fab15753ebe5a58a769f5713bc25c4fa7927622245228fa39d3229aa7d0c24f051609327c3c6430b11331e6618c210a6a331a7c0c113021e1e926a2c4f31a893dfe5a589349efb3d2c7814f6f9ab628c27a5c46d090e27ee16c86168ddf27ec3774f0994fa2a545048a71078e147c69e4f079252356c4914dfd94f2128c6fe4f038df63c061c484329d2f06fc29d4e1b8942386a37dce970df5267678b899c9d2f05ac20e842102d205940498e97052e3c0416b8e469e03008405d82769d2f07741008e969df3005c0954ef3949216dc771c5cf14813ab631c89229bfb22240898dfc9d33044c7b14e9784ee02ec0154e8182263f0a73cc1dd0ad939d62708f329c4f3c5c5464e1b82263d2a6feca6b1e962a626d7c1130971365e49d8cd59e2e24c265ec61f096d2676790899893233c844ce4989834603124c3c11306011bee22286fa92fb044c182490f909629123fdc4f10ff612e2390c04b0e411bee22086fa90973c5c51d475d9e2e271a39dc4f109ba1daa37dc5190842103c37d8daf0e761d74129890f13123c5c79089868e771bec6d7841d0a32108439d875d8eba189c424c2030ad91fee30f85b88ebb07a413b80bb055e00ac14b81051d591cee6d78d731b2e1464129840f192a33543ae873b13221fec78b88490226391470d48499e4221223fdcd4310951cee32a86570ff61cea3cfc1bd0fa11d766cb8c951b5e0efc6b98df104a6103c0f48dfd04ee0abc3ae86611c4e0ff43cf87fb9e2e1fec5df84f309ba20223cfc79f12fa38b465e4cd5881e094c1aa475d852e077413b82bb0c2d1cee3cf8ba7172214d45d546fb883a1084129817304c61bec3ae8e7519a91bee131817308421bec1d383b50056012c39087131c8a1cea37dc41d08423354131817308420ea4015805b00aa103437d84db097d39d61da802b0e97012c3a5475d881e0e9c1d4802b0ec23c5c3ae4d318df62efa66ac3bf002e01246988cd49ce711fc2a04e45822638b60df81829c4f197c473858c9c373c847e1897e9bfb07a413b855d017618cc082802a9be3078c15b827692fb32f479081131ec625f26edc4010b1936be00d801904ee02fc0ba4d97816a02cc13b802502e935ce07c812c9a9313bc27884dd13d1351627784dd0fbd350e08984be9a6f139c3fb499189e2137479089909a67080414b4d3185ae0a5a66ac25f02e203124c4cf211311243e4878f1712252efe5ca8bbb0a6a2efa669c4b9199b188c1804cbd9e422132425cf21109532ee14f80db1b9d239e15d85f686ab24ec2dc86210a8e0d544734cb99ace2392656c4ef09e223fa64dc1bf0a8132560d181cc98e7081474c4c7181ee3a0229fc5950a7d31be06a9018987b036c7b74c1f80a23e9a60cc4651f5d305606a8f069827067c7814c0988ba3bca600c4711dc527e62ca89f897f70acc7d04bdb806a3c025e8c0d71bb52f3622a8e2c978b00bc70d4bc1835e1e0a3a0c0350e812ef60d28144977306c47224bb781fe40425dac5931ec12ece15f8f869763013c7134b9f85d60d6a5cec2b71ae52e4e0208212970b0e242164b83848a185a5c0c5770cc92df630f851496f711cc15d80c496ab09c4157824a969715242dc4b4388de3c3a5a0c2f106751a0e3418001001a3bea566cacd04352c66317858e962b054c5e14b0b8c620cfa573c15900623bba568c46d057616fc2fa4665959a1992430c1d910c12b266b18840958f329457c4ac18c7a18e454a4a818b42166c2d28a80957727f42e78a0293f727ec6d746ef93f62c643778b1c93f734dc55d49f18b2616842cf89fa93df27cc4f889ee956f037477c4ab3835e04ba554c6331cc62a9e2ab802a893b078c24e4a9f820e14640be478388d614ae28b852a828703fc0a1477d8ab2108c2e1472980623e022f9c1db046117c62f880c30be51c5e13382908e0f010c04a453f8c6e193a284c2e30c490d062bb900e8097015c02a850900960d0429f9027157d14fe1f78057204e2f4a1a0c0570a12012c29f810907c606dc1a083e907de1c1c0c98c0900ae02f4058805b00b2126c3078b4317b6) (ReplayFast.packedGroup 6 0x3c640df825300ee0e045a582c50c8e34cc554507182d64154207894111ea210449885b31e2e173412989c50c5618bc178858911ca18fc49a506f85e21914319483190620dea21ec37506b507460e8843d146a103c7b74a2b89ce28aa796c2c51e59294e25184a114a541b60878812a0d31b7c36843c387860bfa7efc93b11b63f7c54c41d18cbe074243ec8331ce221f2833c049077d074621e81d1071210cc50a846d0862121c831840f20ce3c5453e506789e2103c78a903994ee18dc32844f589de16420e8c1d1087a103c27a8f1514fa29d44668fdf89e23e9e0f88d6289eb3c5449441d1887a074481c842e83a3074427a8f429e7b043c79e4f4f8a3e297a7a1c2d91fd13c06138835a9ce307c47e24e459ab629c25a5cf1716962a0a564c10d0f8528f6315862f0b1122061718e70887b220421e816b10d51d7e2e68616887b197c44089b5087a28f4440875f074e103c7228ac89d0315b41da8f429c8b29144608a4b13ce06fc27c8fdf0c320e042dc827b1ac52b264408918947b103c3af843d1102246452288c1147607c47e285b30b9a28f432f8a4a947b168c4f3848b0c2e3c044da48818cbe10f4440816b074e28f442e888d09de3d3c81981ef1591383e1788ab58c8e0cfa52ec1ef0ad928f651e811314ba3d8c4de4a5d9c8a28f651e865f128128f6740843d11020e9c48084f11c1e0bc46e489350a96191c55a863292fb191c51e488193be3e9c4ef88810ebe25f40b58a5d20d6419a82fc10f0f2d297632f883e92fb197c54648818ebe220452e8e8120be41a40f8897ca0d3197c46c505f8cbe2a1252ec75f110241a452e811320be41ae0f88f9494bb044c32f8f6314b941a63af8e811103220449d4f2d836e0e02440c8810cbe3cb2727c2dd1c9d3cb64a08e0f89e232e2440c8f5081e24c478b82f104a60d6c1ae8895037e3c6413e837e8c7f18fc707487983e23b2221ec16b087a21ac21e875f1416230403d8f191369212e020809c90630b1430b443d82d641543af8f2d108210f4418906910f20e24216846108da418c32f8881110e18dc32f888710961942834c1f120d2197c44350698ace187c42584b6887b05ac7969055087a0e24216846108da418c32f888d1e9f221431b8f4e887b1d7c0b58f2d13be419c2079069087a197c43e50698cbe217a833c65f106541960f88e3a887b3c5c21e839784fe3e521cac395072d418e81990618b1a08cc30b505d83de40ca796d05d0ebe3a0483081130cbe3cb403d8e2d13554186089905f8cbe38b4457505d8ebe2254207890d20a301ec21e4ff78082025a3afc65f0ebd222e17190188ebf05ac445886b11161d7c48c89b51f47271417082ff03de0a44780c2c50c4706fc1c043038c460c0a666c2d9052129a61628290948716547fb4a3d8456163a445c75f1116278616c8f00938b06fc1ad835d1e320dfc03b82c50525243e089890e8c47188c25e488b82d6222c4ef8a691271222e3af905102d6103c4ef89c510fa222c42f49c593c2271444589aa93c33914497890b111710f44458f9493bf13c4328861b096d222e0f7807705291d8616c81ef05211d7e82882631116197c666825302e6365c3af8a430ec228f47f389e109f237223afc40f0ebe2d2c51f475f881e2d2c2dc875f0c323f9c7ef89de999b333449d816b1f46222280cc1ef05fd3ebe23090189d332adc14b4d978a9615b410783891b3a10b2666c88b04a6103c2dc85431091243e66684bc9117094c207890f0cbe222a52cc4dd14b1222e6cb825302d6103c4458f171f5e13c4534c8871d3229a27d7cf171a862222445cd9702d6103c82e888b09e23eba82eca8514b2386c43c488b84a6222c82e8e9914b941760898f3ca0b711ec21c5059837e415e23d8540a0ab0e3c234842ca073118481c5053807a1032828c16b03a13c0610182908e7b0b8c252862483a31cf40e880c11e01413e4b38d6714f93d2e4e18d5b13793c1e178836b06b535ce2078f068e7b074439e81769a6326d46dd886a8e7b009c7a584328e2b0d6c0d6817683a313d40b88173083a10840e88d310e7a1c54827873a9a6337ac823904d05220a4c0ef844306b60b0430b41d189ea197c82880171ae61cec22181d08e770b6414941d18e7607442838d30a0a313d420e817102e61084824504f80ee3c62826cdeb0056412e0488292a09337ac1488293012207d401550479bd63dcc06250458c9218ca821cd6509920e2408c802aa0830e246e6503f8c76259281ec6450692197281dc389005540e623689fa8f3f1e7c427503789f240d627e87e2a0630e94285502781820dd280cc46d0c2d397627c84fd0fcd372e26483891cb90d561aa82530762372c519499d94be356c53a4991803200742dbc177018210ca1aac3b106aa16dc129840f133a264280bc06f049d0d562db8253081e0ec41aa4fab81f204923a8cf0f0b1916de2108253081e1d442db4f0380961d5a3a8c3a507621d423aac04b0ea91d467818f1700961d42781c04b0ea51bee0848e2c8b6f05cc13183b3005513d637d84f50b6e05f4012802704ee030c21945b7817e03042db4e27857229ce0d68372946728cc53c49bf9e0624e227ac4f50df629cc4df82531b97103c5be8dca9bfb042425c448d891a03124dfc9bf14e7098c6fe4a4f8046389a4dfc9bf1467103c7d549bf9466)) (q (ReplayFast.packedGroup 6 0x2882621cc4309f213944904c4391fe139c47d4c058a3e14e22a4c5490b9e16d23dbc7b70f6613a447d47b789f613943db4b4b9252147c4914ae9817609c2527c4fd09ce1eda510c90914422412519c91f1ada1efa510ce171ae2240a4ffc1931f66059c058802a938b27146918537188527162998531187d26fe6208d210a6a349a4d1c2f705f200aa4cec6510c7618e44a649918a3e1442497c0e3093523b615782708c3705ac30d48d187622e1241ac2f70aa218ca30dc61b07620e8c1d583b7106a284453e877913da197c23d8a55092610fc27280770a8206dc0c98119098a131c0b1802b102605142a88c0520de04dc4b34835906a24bc1d583b111da197c468851f094a139428889d8925f0eac50184e514d520d61d583b1106a24bc476865f11a323441d88a0e91db289c504841120b520d61d583b11532288432f88ed106924be28f8d5b0a7610444d681c30fe9241e5138a990822391230dc90707620e8c1d583b70e22186a468c4110dda10e423d8a068e23139c27c89ea8c37192c388861b0ef240e4468904e8c371044328861b0a291c46388905d1ac524ae27e88108e231c4432849079c26209a41ac8350a7123f627d8f3a91db11f423d89fe900f13f440348df8c8e08ac2a5858a91a30bc42a586470c66359411688b38b1e162c455c47107b122267e18a7a910f18b42c5460b8592182a422c281060920d628f8a6a9063136c3294111822228cc088893b022205ac44489cf1c5a042c41346b7910e273435b88d88e7711845c241858bf6185a088c65f030a0444439435584761632088c11106aa0614493840f1ab62482389c1f10acd0d560e88111108a0d547ca81f111b919ae24e835a822304440c28d728b6f3ab43284111830a044443945b388f614e2088c84503a2061408885b711a216cc5278a1507660e241d29041086611b429f866b11561c4c4d145b38a8e293c20785b31e2e1734129853f0e760ecc1c48445074a41042b18f950866168c0f781f101860304441829511651cee31884ab06b610cc1ae8487106116de0e885b706ab0d5439d45b790ae103c78b82530b6617340e88a4f106a136c220883106ba16dc1ad899105ee372a468c3551e8521160c28844912318dc31c8a669107009417b8aa906b6191c1ba4111830a05fc088842f0862030443ec02702ed04460e8887d030a103c7a5840f086a05fc1a781110b6f12ac25685b690fb06144228873871210c239dc4450e75216e317835a908b074420783b1133920ce7a8875d8712186602383bc830f168c327418583a205cc0b58185030e1d7430c8a2711ba274c35b888c8ebb07441d881848e3315440fc856c830f06140e883b1030d19fe5748650830f06140c381d102d605cc82a867f071210b4230846d20c620cc3288637110919fe0b58840830f07440b99055030a1d7433f8389085a11842369063108a3d440848187135a01ec458467f8cfe21147a883b70712042421681871b3a01dc0fd8718908b272c31b8f308ebb0e24216846d0eb920ce26d8f51076e04246ce83050aa2297238cc26305291c4631b8a1e8cff40cc0fd8d968c332e141db83891b3a0e5e2a881fb0ad906160e8816b0e2218640c2840f072e1c641d2867f1066216c0f8887d0b66165c2e688831c762114115877f9b36163233fc9d3081e12a421a834f022316cc78b82a71e3238b408481110992136c64d8f95019e07c47bc867f01011c661cb816b0e2218640c2871920d620ca38cc7110c32103c38c89ab20a222ba38cc16b0e2218643bf8184872f18645464185881e224c41f892f11e626fc0df839703091ade03d8f188cd708942c646198e22074435b87190c3219aa389c5a31ce119ae0e8816b0952103c389887f106a3c5c29f84db04a60ecc7ca8dcb03de19ac17b86fb844a155c0f64619874a18644e388b11ce2168c4d34619881e186437d8d630ca607c42d188b68c3312a471681090992136c32888d10c3206fc78c85b904fa0e0238cc1d102d61c4435b81730e3221fc41a84db10e520d66b181f110691c6638886b70e32223e3ec8d6d13791c660e8840f0e3216cc2e6875c90e73d443b0c04702491d760df8381058a2e1423086168e3312a40df8f191c5a0e0408484c909b6358c14088d08d6f05ac420871103a212a41a786b70e3223d2392c7b91ada246a38cc4a902e638b408484c909b60ecc1d28d670e323fd42d189008e331c9447e88df1b920bc4699892a8d6f17f4207875d1e3238b438c81090b663c5c2648b85054e136c2258a431f2a177c35b8f788ebb23b4828888e8e33241c03d88908e27012c1d287128e231d8420e81d102e205cc0b583550e221c6420787450eba411c38fc2f106d20d6a38cc41d084205c40b9816b1f461c648244711883a1084388871f20911c4620e842110e61c448244873883a1084393904d05ee27123b0c16b20e21d844e9888d0eff38b4085882c8ec341c40e8877f10e6103c3aec94f0eba0b8c129876105fd1bee26d86fb1ea121ce0e884a902d6103c5a58f1704a63e8c4238d6709ce21ca5a5c96d1f9a2d2c6b3477f8efe103c82a89c70b663c5c2e682530ec23f142ca8ef313951dfe254817302d61dfa699c64715512d2e08484db09911dfe178840f0efe3c5c129835b06ba0dec16282931e1a02dc5c2477f85e2103c3bf887f1f46) (ReplayFast.packedGroup 6 0x59c6ad80230e1a1d0c51081c31cfe0d6a6adc20503ee241c6b284c90736142a483c1f7040a00aa3bac647045615541e9858e8ecb35cc4e7816b120e13c43b28fdf0b22233483589288ecb241c72284f10ca616543b28d5b09461dd26adc81314ee070c3238d5a8ecb270c3ec87651f6d25ce6b389729c8b13c46b3859112cd38f61ba82c1057a1632483c9071469356e1be835d1ab535ce6b98dc9939e07445464d73939e35cc6e4816b128229f47de882c9b93273c6b98a9902d60bac53e8dc9062238760f78f949b9304247db882c9af320b46de89d29ae7273c52549619ace3ccc4b046798daa19e26b0cfc50c1209ec48e4d5b868a19aa6a4c2530b9a16d25a0c2dd0922185a574c34715d119ae178866b16812f861648be099330b8c71e49db8a3e276a574c12106192a5e23e854094f313cc508c10f19a5278e1a5865c93b713a429d49cf8cbe05ac4f189db139d278e4648e171199276e4ed868d0386204c4eece171021276e53d8e1714dd273e4e18e17137926c65a588f511121f0a49bcdbd103524960728192923b151c2da490988d6149a246c4dd14391216242848c9207016c742488383e20bfa3fbc5971ec11ef60878fcc8f130e4c1f047778fee276c27487dc83a305ac0e8461b81821252305cfad01de030c16f44ef81da073c181c0c10931074627783a70606192c0e884ef0c361e24305461b8c360c0c32581d109de182c3bc87591a921d8a3bac4b90ecb04241a2830c860713bc1d38777153213bc1818765124a1dd430547658cbe186c18187651212244c49b847d0f7a24742798c048eef220c277890303a21ddc305490386061d94494488389de0e9c30d88831ab6292a441c3030c36220c3b2891891070c0c2518765121a2d2c288476585d61d92305c2eb0422220c305856c8ecb0d2c794460b82ce3872277c9030c1613bc0e8861b0e961d92481c60b09de07444d8890313d926c67568d729207012c3b2c2eb02ce0844441856d074235e2305c4ef076a0e8430583030c36246427783b50742182c181892909ea0c0c480460b95d22e7c0d681670c16367c74083470042240a305c1fd0eca35e2277c61b0c16282c3058a110c16276427789ad141e1fd428f8889838614ea305c61b0c16222448347658eca240a483ce1714611fde27284fb0fed2226444860a920700ac51080bb06ea2e7a444cd491111182e30d89030c1626c2481c90313d9084608e82110621240e27784b70942295246dc9291232128c6e4890086070bf4181488989ea280a3fcc47d08f6278a3dbc4a50a3e36ca305c9dd0ff211ec47e430382d6186c46d8a970606273c3db860b12ce1f8651a82e320da0c02305c54b0c161f8420886ec8fc33d0c4ac460b944a10444444303952e236c181861b14f2284453d8a77119a270c23e85cf0c150c0e54b88db06060e9c30d83b50fc20e840b38163120618bc4d1856d11161cba481c3b515d20d6c1ba80bb12051f863f084a30b2213bc4aa8c9913f91f8652089b5118229246b089e686072a5c46d8907074e0ed430d87e1146a1de444183028fc31f846a285908fc3290452489e70b363d2a181c56d20de07bc24f8303096e043c27787e0952f197c4834a799c2e283c6a48a3091b7236c48347b7920e190c3db49cf920e190c2a5861b20de1edc0b38f070a9641bc30d8f4c8f6f152c1da87b691b7197c30d8a45139e236c54b8a79059239142c84d618b3635827a5cf4b118135861648d610c1211fc55d4f4b948226d452485cf059218227a1ca5d1c753c1e1ce84b293bf0abc1ad490392063732483c16b03a307444ef890714f939c6112858e9c8b39c47cb49df9c8a277c7834f1583ba23b2783c61b14693bce27b8f3c9c8b07447228ead89e21642738c53307013916722861b148a10447b74e458c36282a709c1c30701372627784b69b2f29f46b9c4f5141135c608787ea9ab73c545138411153135262518d70995b006c01483ba96fb00f41254ac788222df24ffc411087123de2a58f76910715442a78dcc8f6f0e8480f87b70ad920d627789528e031c0447f84ef122d1c0665684f911f107460b5861b03a20ed40b3812a83a31c041da83a70742186c57481d10e42268c6e689ff06b60c9c41a41d18e020e9c0e8872113fd07461d083b515d2149430d866103a21c041d38bbf0a063c1c47b861b07420ed457482f102ce12cc1ad83691e0e0e9c39081931b9a220c223900d028a0f743778ac70f6534ce6a68c570a6a354a41ac025096620d2621c9a306b52efe6a48711100613a45174ae98ff628865748dcc93ff186c1da83a70742268c6e680250aa212cc31986491d021fec0b181db06b6220c72b80c3120b0f642c647018a4a186c1d38503076a241400f80b101721c0409581cf0326111c5df874b0096043c37f4905876a0e846e680250742240e0fc8e8091ef06340e7848f08911ede0fc8dcc8ea728bc27289e48e9b18ec31b89708e93051419c461b87620e8c1db861b05d6048418881fd13fe37340b190248c370ec41d587490cbe124c0b583b70746186c292893f169623dc37e87b71a9613046e688350cb233f23a4c16b076e0eac1d183b112060bac090831103fa373402587490ea61d3c2088d5b0e99240e0b5890291ef11f423f88f69207186c1d583b118862d2c48185b31201240e4828903094a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ec482787c2906b288432840179436403c82e8017106a02cc0be8f0716cd20d641a8503002e403c82e8fb3172a421c76d8184972b140c2b6862f0c4e3b5c01e80470496064c1138184802f403c16e90731f6641e400b4503a066152c115909104123a8200bc017041215ac1208233047e0eec7a983870a062efc5b6cd0519de32bc5b68af919f2321422a83ef0aea03241518664802f0b5416e856d0c5e189c76b8017008e2194803819290cb2194062483594363d3480788351f7615ac0fc8f5305f63ebc3198635177e3c1c5b38b949f7715b431786271dae00f41a68250906b286c80782dd1f6640440f782090ad607e41208233047e20d41dd8f5305f60e1c73186490ade1634309850316da341467c8cef15f233ec0678fbaa0230b54819856d0c5e189c2a88ed7046200f480850918c8e163a41ac7011c7620d25cac651172940461a6824ca01f008c2a6856d041207e480783a31e063732395c721009638ec395500f804615342b6820914360eec1c3900f013239dc05980df01ba143484286ef177e051455c87eca01f008c2a68f531e9215b410483bb070e40440b5860f210e14340b181cf01ca1bbc5df88db8fda3c2446d89e7201e27b24a8c0e9049d20d64a888349c8b0edc722508f8bc617ac13b508d8c2a1844831508b816a3b6a844c1a302f9421e0c980f91f1106168038e3303094216023812aa08f0bd40be4fd9a08e274a560c17d017200aa510cac1144132966528ad31fb22ac2841c3c714e142062f185c49717410482b8fff03ba2e2a83fc54d2066178c82085c520fb2e743bf4fafa0823c92654cea5039d31966578cc504fa2db2630d0030c2d2d9e7a6851b1f5e2e125a8cb5119522d9c13f8c6496a32d4413d828116b92d465a8827d18c141ee1af88e4a0f30abc1395077855e0ad42e250758a9a40cc2f18f9b0b8941ce2a686111ea63d2282ed05d1e49186e059861aa0e3319c5b68281198941b60ee8274a0d70bac186505d8a9a3d4c820504f84ae3c826cbcab90dfd26062788980972b365c5254b8b818609ba55cd04f172a2ae40a98b8aa0b703d409d50578a9a17142e485e51ffd413e56d8acb02b22f3a56dc14d029e2b6a775c33f1dd60cea4a8c4f912a1413616085faa093315c58e8cdb181a1bd46504fb79f6e2372823c9a106be25e2820c54d1e9217240ee8f9699b33154693837919b12bae5758ad2a0733674015849501760612812c51b085a05a46ce4f098a4a3c22808c5e31e91254e5f58af9198a321437a8c3492a32544278895295cf2b9c61d4fdf8c8e3d2c3194be792f22a645138a7d08222f9a7e2c2751f2e3d224c0c4f913013f0e19f8fbd820618ca7dbca9904ae268257ac3e707ea2bd27d1c56d0c5e0c2a7cbc5c90bce09ba7bcc56d0c5e153c2a883111eef045c0154f6f85da0bbc0154e45874639127b0c74d0ca13d2e1798f4a9cef010c73b4f4b85ea00aa7a1c46509293c1e29281650a5a11cc232861696ff01445bf4e4582423912756c18f1ea139760e190568ff71fec72e86169d0b338c29b8c2e9ce3147c5184e5d9d8a09da722cfeb06220bb40154dc982420c4a589c2bb0ff609da3bccb130ef126be2ba8c9e8ea71d4c4d74db39aca00ac08c84c89ae7262c70389189ac3268479089409ab7024c2244835906a2572664cce5198a0de461a4cb986be1f2a3bbcd450eed2a9e4098a918a3e2042341c0530d052896503847b1449293e3228a4e94a303ec07e8632949f0bd419d4a478a9a21224e0c9c1136613d44d24a218c6e299a4e7c16b139e099c04982030529273e133854d0b9217142368ffe935f273c4d947538ea613843a984f70f9d1f36237840c8ea726bc27687cc89bf1d4c27984de9403291c41484e314d9273e4dd84e30fad137e3f584df101d25ce61c8cc906f233a24adc0b501660dd249cc223067d249e1c383dc9227093c01d824891c3165c54848cb8946294245fc2b306e9226e483830a913319443d4c63914dd1e1e2c985cf1ac11c2e27381d189fa2022011c70b004607443a1ca5f1ada206a39ec4f120211c2e6e4802380460be417b8631139e1cf43d4874309b6132408f87871cba13f41cd870b13451e1e3c38825005613ec1cd8a008e87008c39e874311320bc417082ff03e2226a44cc7430e7a273c3b288d88e871cf401182eb139e1d0c49c47a98e7a008c17882eb1ae61ea4278891312b6419445f47a980460bc46b9873d12e51d0e1788d6711c11cf63a1873d0a8e008c17887130f5222623a1c73d00460bc41758a4f19711cf64e787430a8e008c1788927113e231c320816b0e7a232a493d06b0e87008c17882eb139e1d0c0b58926936318b425588b291931554553472f8aae39c2011c0230e5e23242738a6a8f5313f427387a880471cbc46484fd09ce008c83587a89137359c44d48c980461cbc7d38f33119122667998d671131008e39789b10046293a4d8ca210046143c4d848bd89ce13c445e4a2182d61cbc403cf3714a91d960f883c28e5f1cbc4e78e1714e11d0e4e788e31242147c2528db30f811cbe4e7816b14f9008e3b28121061a0c44011872f02ce273c1a2820503ee1d0c6b38e170e5a356a3a1c4db09ce13f426487031ac91cbe011812102d60c343a1834502420c440b58167139e359c3978d5a8e87139c403402382420c4410281f7139e) (ReplayFast.packedGroup 6 0x2c661a282e91e512b8e76085c6954b30bc0a98be2954715d45908b6895432a8c5718aa104f62a92571c27d04fe2b8a576c62b16312b8637286ac95472a8c570828115d943f611582d921f7092c87cd00d052d43de01384af212b425428d50f5856606b406250f382e600aa878c54d004e099c7938eb508da05cc21550ef84ce1c5c14a90ed81c2025a875c1ff052143a62368e94a1cf145c6c9413d81ea04f210dc1d50435188631082fea1cb407c1e64e4b9c962f1a871c1d5053a0862870c08d052d437e2238f0ca1bb067482d50db81d60a5a86cc1dd1e0d435e088851aa1ab1f040f8881890d321a4087883e92672484087880e904320840878932a1a703840c950d181c6037420650cf8c8e0d0a866c5530b89432e1af8d5f06f643261298a68a18f022414b45098a8e1422862c35f06f52476162891ca1870cec19f81b11f860512559cab30a353a7e00d8e9ea1830f8c38850bf869a092285ec47308d63bfa63dc2a705460a6c63d4e2b8052008400d8c4290cb38ac7144037806e2192840c553210142ee1a28ed2a173178c77f4835857620d285bccdf0aea31f2532ca651042138c51f4b8188ba2e0285ac0c900c942ce15d8276a163118c1ef50af858217da815d02b02be054c5f550ad804a0492855ca51024942a60f4826ea14f11ac852c5171ffd05e60d6835702f12e3e0a98b8ea147143c0bb50a1871a0ef284fc5f70b1538ae71582caa13b0ef40138124a1370fec7515099870a11541e55097805e018a846c019211942560d78174a12706cc0a446af965a2c9c3578b2aa11b009c1de507f8052009c17d8e62938b053459748518f3a070c42849bf938a26fa83cc039025541ce07281cea0d311a41c783e0a09f3c4c1e59039801a004c6e947a58f4a1f640de88568f4b070c0df87a4a03f41a42ed45e188be1782808d00d048d403e02482129f470d2c1038fa2a0170bac3194fd3824237127ddc46b08552ba61748ae89f5f154c2c54f5b8852146a784cd5d049124762a3891d0ac93c1e024903a9e07110c7ad4efd8aee15cc6794ef9834603b46f64e9b831e05da71ac04d1c6930a60cf84cd20b5309615b80c4978f11541c283c891cf0fec758478d833e3a6a3bcc5bf11cd1dbe6148c2509aa2f1a3b1c54d0b891d66642831719c91d5e06980648097012c393cf370edd1bf62a98f2680971dbc393870f0dfa012c3c987570a02406c3b146fd8dfa1dbc05c80b100ae015438784e9039e2ae237ec0bd017214b43b78ef900961d5c77e8f030f261bf432f87790f1a3cd41d2840f0dda1d62781cf330edd3bf6274870e9df3007c77c44d982a63152253c0f5094e13625c6cbed171a2bea5cac45d03aa2e5277dc5bf08593b5e63f84d5190d38560a7814d15bd37d63178627067d379e26a8b6c923b24740f782530521365e32390910c5e0d0a6b0c267173d33e6793826710b531be2278c6e987b0a8461e4b8b829a2e2a5edc0cb17b532be0278de697cf066477e4b958aee37d41a04b8b832e416a5b6c15318de0fa46d086f70022000c77d4845908a0e02589c2d903fe0942560c2032065260601c806e91b71c647f3483581da382a1bfc2c906fd1d561728fca8e97043425c47378a963f4a380c2f505e6191c80f8fe68dff2ea457c814f17d5061605f80c10bed005e00b82070ada18bc1088f031ef1005e00b818509bf024c1018f7c830b005c1d88017076a14340c2801f00aa015c05880b90256073c3a58755009613c46cb4185802e0ed438c83a1005606142a5816907ba14345df88351e11061638c8017076a0e8401581690ada07bc37f81850e02137c7038980830b1bfc38c8185002e0ed41d0802b020e1cda3fdc23f1dad061638c8017076a1bfc1d0802b01f215b4286907f208211047ac8bbf030a236a3a7c2d50bce185a37fc16b0dfd1c8604584488dff005c1d083b507621fec390874b0eaa012c37f810f1c2a1d3a3fdc7191b99005e38c801704060b644f090330ada0a5c2a7854d0086022481c801f1b9a2c4c3fd49258a962416323822b1165219606e80988e5715b42a783ba830b1bbc037900d1249005e0c2903303de005c1d1854b076e1c644328db300b2016c848872a90cb005c0c283a3201e41fc1db88650e3213044828f0720492416807818520fe005c26084db07460edc38c854b15821cde08286330c6a19445ca41858e32005c78183b7074636cc4328017201e1cdc1db84c7195e064c0c280b51ac121964329033047e08cc0fc8017076e0e8c2a5900f17161844846858b120a1dfc02d846f0c6a191c6ce8db31e6a136c07f865106de2f9a432c865201e2e2c83c82dd002e0e8c1db8faf07b6125467c8119098e01bc37787571e962db40154faf876e0e8c05e8f4b16da02f41d183b70a1636ca7aac23906853b5e19c82330ada3a863178627067933e61db82dd1ac12db62a881f91443088c0f6486599f207bc395823f046609040fc8209201e2e2c83c82d505ba005c1d1886509b636ca432c72b0132219408c84c7201640ec5b648658e560264510900710c9358604c81930346073a67cc2d505ba005c2b683b70aa208c41a6806f04992e2e00b900f0e6f15342b683b703de07e45c5904119f21c840258e070e6d33e60b4903a995f02647aa8c6094433db45104b959f6e35825b3c5830c65288665287cb104e)) (q (ReplayFast.packedGroup 6 0x6548c28b3123062cec0d981a916462c5658a8b24a30b06d459d918388ae41a459a517987ea45e28c0c3e30882186a069c0d701a645fe5928ffb153945f67878b32a2f74494598517988a238d28bbcb391f22057c0d28b24a2df45dc8b78b3ca2ef117c8ba8b3b03663e428b7c2cf165245bc5918153224d45be1558195034a2c94068916f1db10b3e16781ab164545d622e845308b22ccc59b8b3522e710046cd516f87c60fbc1fa8b331d462cda735c4d507990b3e0d682ce90cb450c54e42cfa2862a740d18b2502a60b3a35ec56f0a511abe8b88b2c859f2cf48b886bd167e2a740688b31032a030405f8b2d053e0de443283151bde1b1435f83651cd60b3c1a782790bfa2e742fc85f70b0a16b459986af22de2f460d78b3a90cb2a745988379053e034488b8b270066219413c827b1656078c6b78d5d04e22ccc2b785bf1e162cd235eca9d01a22cc48b88b2d0c022f4435e91170ce238a4593517184722cba8b7c0d1032a0fbc26a845b0d060a7c1198b2ca23706b45984e87a2c62cca0a1c05b018a3e0c14c82bd05662cac5948b2d00e60764743821901a6405435681430d8e0fd475c8b370b5e446c59a516d8556112c2ef516b8b0a45a623883e0a2cf06c40a54acd87de15d45664e5b81d6396a8b2c23b22622cb28a1c23d165d3fee6c78b39007a2cf4072806f1b020ffc59b8ffb16653f26325850a9f7b0f8c1ef4e878aea15cc5998e87167d327615b8b2b00e60ac459682bf167e013c14c80db08a6180c7e4421f833a013c18b8c9d1bf637fc353800f043d3276004800b1939305603981d920290cc60cb8199059b2c8c1988b30815301cc2c28b3300a62cf406380b7016602d40548a9d01d203948a98b37164a2cb42278605053609ec8a18dce815316145998b3d0ade031c05b803307de0194785866d0cea2cd470280a90d7e2cb414d827b04b60b342d6860507122cdc2c1c441085902a60778b370152113c2298b330b0a2cfa054c0eb164a03bc59b80c701661a3c36480330ade01cc8b28b33182a1bcc008916701520a941538b31167e15f42c18fbd1646054c26a813916760c547494fbd8662052c0808fbca2cf01346f186e91646066459883311ed945960758b2501de2cdc05b853722c73c3c59c4dd79bae01928b0c52d1675457e0a991369cfb0a6c13d8e7d04b1457626a9136a2b71b248928d6f1aba2ccc2b783cd07de2cf28acc15f00d1455e2298b36a2ab2cbc11a8b26a2a7015407380c4a2a30d3c8a7c17f02e9453603982a51bf5392614e82a3165a3924595514b9f1e30f62278451166630f459d4f7b9cc63dea8a4c0591c520184593802d03b6398c0155147965e0ca459151458cbe142a8a1c195032e2c8c07f8144a2830f9c59e513f8aea2cf289ec19f1eda2c8a89dc0e51f1e2a748978033226544e60198f0aa26f052c591513381aa01927fdc0e500aa3fec1c28b35227244cc236913b0aea2ca415f80c5035244da89dd12f089e0f3426786b89ff73fec89ccb3f037244d27fdc0e5225e113c89983cb079215d426784cb16522c8c59d82bf034a11cc7fd513381ca01543688dd5226611cc89bc531167544d65968245165d44ce2988b3b0352031414c82bb057e2cac59481d90aea0862898c1b9167944be1f483e5153a363c59c512d84f60b32895cd81153944a63c48b32a24f068c592512586462cba891cd9b166534ee0398d3aa2433844595511f8aee11746fb86a70796004c1a0511d81b60aac1f48b808bb3110439d4143813e15cc43b86ad0d8e17642d685af166a050c50a45d98c0215cc14e85d89f5f0c541ba4dad8c0215cc14e805100e6002c5958dad04320d5c15c82790d5a09cc36385ad0bb5014614e80511ba6373c0e981d904f236c45954ed98ae638fc7d74143832a02ac0a1847722363e3c592819b1db1446e234805b0c0215cc14e8f83165621dc35686c70bb616b422090548db7090c597414381562cdc0dc8b330db644640a18b30a233068476cc51716751b6e1c784690c02285c21984350b5a120c75c86df0db5050e28b8b3b033e2c8c0a18b2e9c7f00040058ed88d0301d42268680987b06a4237852c9813067435ccbb71645148e5918f911c7d06e635c8c3d0ae20f9c1508603089e06e429183ca8373180c150857107ce113c0dc83cd0a471b4436f85de8373180c1508571089e06e437585de8373004c003800d0c060a8406d86b9059a09e42b883e7089e014c33886a70dc6019410c85ab153a2ca411b8b2704f62cac24e85ad18121b1c34481b90a46139c29d46b98ae20a84301844f0d721b9c2ef5115965a0a8406d83e917022ca488a9117846a2cba88acb2d167a15c41f4860301b62c9c0198065182a19d43508f370b55444e1478e76a22302240c950eb86163714022812693330b6487548b19396266c1af8970914f25b44e3835f1331228645888a106be229a65cc7c719721f622f9c5f304a1443e61a8ad302ae2f225c3c15702ba057c5c34e0181a23802886c8411009442e02483c0825b011c0964faf85561a027c0c5e31f5d2b2600883c890c706b41ad483b8f3a218c087883a90833e045648840930303a44c0510992be262c1af89b49327264c4b2835f1379441e0739105807a01ba881cf53077144060fc8f24a1ff006c01483be9e5308ac1274b69868a3712590c10b0cfd) (ReplayFast.packedGroup 6 0x2ca418b8e93166104ee013844b01e602ac07f8b230cda1a3c09d83d9014e100459c84cd22c145b65988f831655454e07f8b23003e029c8a9421f804e087c1f051539ca603bc5988e43062e2ca2746c35716551a5e0508d5d165601cc71a421f88060c5407f8b23014203cc01380250186112c237846908c611c41188b3b166a2cdc59f8b29033e01d48b186970d9a0f7459183e3043e3b6454e469781fe2c8c2378b3b004e13341ee83fd1671100e07f8b23014203cc0138403089611bc234846316762cd459b819f00ea458c6ff84cd16721a5c1fe83dc8d2f100c2378b3b01fe2c8c225819f08c62cdc8b180a108d22cd403a804f0d0e1b7c2388b3f0ade2cf42ff85de8807009c1ec80ff07c6454c6d0867308062a7434b8b291d1a2cb48b683fd1f2145b606980688bf7114c2fd4e8d814e3a341588e590bf51a5e2018a9d22a6368433986971baa0f8c050917722da2cb40518e8c88073fec2018405164a45bc59b516d87c602848b68064a2ef1d5c8b6c005042d454e07f8b2322a6067c3348b3a8287050c59f515381fe2c8c0798139043e2a747878f909ddb38fc6f2421f9ff6101410f8b249d1b03fc591804f014203cc0139153056a0ac415982af167e2ca45988b2b033a01cc7468dfb22c62cdc1ec8401167a15cc4308dd508061a5c54e8f911dd91a5634a8860a2a703fc59180a101e6007c05380c51622454c06380eb166e2a745928153032e04e46578da1000219cc031916b87ea2cf28a7d171165117ee2fd8b3ea27303ac59281530d553a363538e8d10c13b6676c8b3c9b4701a41f183d89773029c0a1c143167919a6053852c8b0f007c05380c722c603142338b368aff15cc59e437788ba459454e83e90cd20a8e2b88b3c815315fc2c386328143009414c82a306ee2cfc6d1823101422c8c080810316cd028614c801f014e02a41bb8b3f004a0a8c6d182310bda031459e85e30ade2ee459980ad01e602848959139153a0fbc8a7813702a60f345978b250da608d433b913b164d453e0538aaf22c144e67fd823d047603a40368b25165a2cdc4e2860507ce1fa2895c0a70f1a4582050c299003e029c0548377167e00941518da3046217b40628b3d0ade2ee459980ad01421a646d086d30ce6449c1f38e6b22c1449e59b8f8f01d22c9454e815307de01a26d1c2a322e22cb414f917a86ab2ccc11882330ade0d545938a9d22722cf25dcc2a30bf60ddc59f45fb804e45aa1bbc377054517d600f80e91ca902a615180a9167e0dde15086ae827f17d409f40a985460a6407980250152119c238847308da2cdc5998b3b166a0ddc1188315228203fc59184d50f1a17d66d18bc686ef0a8c0138019003e0ddc4d1810716cd0dde054856f08da2cd42398b3b08e22ccc151829901e60094053827716560a94598837717720c546098b2281530a8c14c801f004a029c06285fb04ee2cac14d8b2d0bea02a48aa45f585ba17d22fdc299003e0a8c01380191346041c2fd8b678afa2d9a151cb2905522cc414c80a706e60a8c59582a906ae2cc2724c2ab167e029c2338e488d73067c35c504f81fe029c0a24bfb8ae60aac10c86ad0d8e45b2010c025014e44dc2b78021044a2ca2010cbfb22c6074c01080a70556413c039807516562cd415781dd08d22c9c8a980c5153a03ac592821902a637743368e28a09f0aac229916303a6374a5fdc021033e065c0ce8b3b164a2cc42378bfa9cb3114c22e8b3716222cca701c153032e03cc001914f1c05382e2b785850de62cca5e8c453055a37ea58ac2b51c150c86068815f00c50b3e039827b1b9d029e1908b3722c6029c2288b3b059e2c5454e42cf86422cdc053844d166a2f44599904f167210146cd40a786422cdc0d18b25014e2cc40da911a814f0c8459b9163225645dc54e81a3164a029c8938b22814f0b3c5948321166e458c05381950552396210fc1551671029e1908b3722c62f4459982cf1652030403a80a7166a0e3c0d581ad035e2c8c5988b3b043e13341ec8405167145de0d18b2506422cdc8b18b152235458e06a80d922fd44ae2b78bd116660c8459b912b153a3fec5929163080a45be29b8b38a2c72f4459980c107bd44ae2b78bd1166603048b1912b07bd458e1679163165144ae8c08bd107fa2cca5e8c321166e2f4459181a5164a449e0d9911b8a6a2cea5e8d11b09aa2f4288dd11b06422cdc0d18b25089e03641678b29055244fc10f504fa24e0c8429b8b368def0f7c5994321a2562cf419080d1224d0c8637b82cf165206541908b330aea0fbc82791638552446a190c2cf16521bdc0ca9183166a01d48c3916322de45dc59f91851662462c59188ab004e0c84597518b85520c5c6f2856f1d1146160d381b1164a054c5915163a3062cd403a86f7018246148b151898c26126a8c2c2cf16522c5459d83f72309461e8c18b3500ea0b3c5948b1516761bdc1f1840122ee46160348671183e446a8c1c3fb1b3546061678b29032a06ac0d691829db30aac76c51738aa616fc2c546f781462c5459d8457166a46040518b151676116c59986f70cda115c59a806922e645da58ac2cf165206540d981b503522c8c58a8b30a307148c59846f79bba1a3c05682cf1652460c2b78219043a003c0d58b23062e2cc40d381b5164a2cec37b8457099a2cd46cd84011671460e05182cf1652))) (q (q (ReplayFast.packedGroup 6 0x3148b1844b08e211b42398b33166a2cec71b80750da237dc6ea8f0b00662c9c1198b2906ca2a740538c1f159a3ebc5984581870e00aa2bcc2a11bf50d961b2913489a70c5418b913686cb0d946c08b3686cb17ec02780a70a563fec59280a70a6a2cec34a8ffb164a065c36d8ffb164a14dc59c85351676034c59e8b2703aa0d945a18b3286cb113c2ba9014859f2cfc2368b3508e62cec8a0838500ea014c8b1844b042a076c0f18b2716560a6c1b282cf0d0e37ec30286b51bee096c1e483cb0b62134c2bc4365859a44f21a0cb2d0c0a034c2388469167e2cd41a081db03c62c9c7c68b2a868311a459a846f167611c459f80d3009e08c41668865066f0fd419b42cd833e0684166433780ea0a842258e35005a0e1c6ce433188de3a3a194c34106620c5459680d3009e029c8928b3106f20cdc597832906560c7c59191491c063ed219bc34106620c54069804f069e0bc41b286c30d8a19c46f79149066e2c8a1a0c153228d004e6ee86c90682004c7b8421f853a034c02780a70ce21a9c0349177043e3e42291cb23033a148a295c14516450dde203849486ab2a74157c0d1164a458c59b80a70d750a8e1f78f708337066c7d4421f862a052a10ec0ef162902be5e18b288147112c334404f81462ccc02780a188b6115459d8bc11669013e0578b29043e2cec0518b33014e013c8b180d305462cdc59680c322a60ad41578527167e2cac2bb8861205e0d52027c0a3166603fc59180af1652087c59d801f009e065c5928ffb0f062a7459f80a11e0a2cdc88e8b2d200e3e7a050c0b50186364c0b48c94809f02bc594804f062a087459880a3166644fc0578b29014234ec890404f81462ccc057804f165108760518b3301fe2c8c0578b29062e013e027821d167e17d489f80a1015e3794594421d809e02bc59480a3166602842bb8de5043e2cec00f80a700ea2cd423585171b520312027c21f1676029c061804f00ea14ac59a404f815e2ca407f8b23009e02846fd86a7043a2cfc15d8dd1165508760518b33014215dc10e40af843e2cec05782b716560afc59f807301420ac459680d301fe2c8c02782bd1662067434486d906aa030c053852686ab028c599850f0a2e2f3459a40af843e2cec083810501fe2c8c05080f3003e009405382a3015e0d5459f8b670bea11cc11880c5062a37fc0ce8b311b5205cc1b943558b02161c54e80a3166645c488a40af8b02087c59d82a301462ccc07f8b2301420d5409a80af167e161c54e8153164a1bcc59a807506ed02be07f8b2306aa04d409b821f16760a8c0518b33009e028407985f508e602bc6d0912a86ab160410f8b3b0546041c08280ff16460284079802506aa2a747fd8b25032e161c59f8b670bea08c418a8cae8b0f028c8b28b3286ab028c59980ff1646160410f8b3b0546028407980250d2e161c0cb819d164a2cc43798b350f062cfc0518b330b02087c59d82a3004a2cf489281b906aa2cb23c1c4731ccd1bce23590e68d2f087c59d80a70d2b01d43c18b348b0f013c65786891c4a0c543698007046215bc3794581843e2cec15180a3166603fc591804f0142007c0538b371e0a119459280c5032e149c28b8b3500ea1ba4336912716790a8e00f80a7018e458c0628465166d087e2c08b2901462ccc00f80a70b0e1a54063916301a62cdc5968b1505622cfc151821e8d2b028c59980f301fe2c8c2c3819f09aa02843b88dfe8b0f160459480ff1646067c0518b3309aa028418a9171165a2cbc069823d046a161c54e8b270066019433b86971c6a1b4c2b78d588b0f08f459e83ef1539160634a8b25182a2cb40518b330b0e2cfc2bb80ff16460284597858101a23c4a2c0c19f09aa160234acc15165a028c5998587167e15dc34a80ff1646029c4e28c13043e0c5418b836d16611a560518b3301fe2c8c07982af05662cac59883170d2a1e324e2c167182a2cb407580a7038d161e60a8b2d01fe2c8c0cf80a31666135405080f3014e0ad42c385f51bfe271418a8317164a2cc4075836d02ce071a2fac027004a01cc03a8b2b0bea2cd24e2cc15165a0ad42c380ff1646067c0518b3309aa028407986cd02a62714789c2451539368e2df90b29af715dc2c04c1581a6304e07f8b23033e028c59984d501422ece89f85808beb11b42df827702e610ca2c0cf1320720f3a2bdc4730a59087e0518b3301fe2c8c079801f014e031c8b180c5166e11942308b3b18262cd209dce6b1d262cea051c21f014604ec59444038c02177a09dc105020e02a2051c13b153a087c2b78403062a03fc5918027062e028c598809f033e04cc59d846f1c222cac43b8ddd0cda368a051c0ff1646100c18b8b310142087c2b780a30af60c5405383748af70acc15c8b2d1656034c69d413b880603fc5918bb30bf6029c10f80a301fe2c8c7fd8b25032e04ec2fa8b3722c62cbc1228b2d167a36b459f85810af636e209dc56f056608a415c8b2d16522cac0698c148147028c54e840301fe2c8c09d8bb396620c5c2fdd143165104ee0518a9d0896009c00f80a7027603141608b3f1af6455a09dc06d01d23ac459b84511675028e2258403062a03fc591801f004a029c0518f9102a645d45928b3f17662ca418b8b310582452c06240a38276028c22580271b4504ee201831501fe2c8c09d8b3708a6114459f8b3b0bf6) (ReplayFast.packedGroup 6 0x1461f991588043000c0638bb2800706e45998003004211bc35c8b3a804306e45998365153a000c8278b23033a2cc405180a700b6067c59d8d950285000e12c8b2b014606e4599805b0042000c594829d06ca2a74069804d014e0e1c0288dfb00ea2cd423480c505762cfc0ec856f1c7e0f8c6cd41d980062ca42bf878480a306e4599821f07b2087c0ec8b37014606e4599802100062ca4069847108d22cfc59a860300ea0f742b782b700a22cc212cc1d9166e028c0dc8b330042000c594829d06ca2a74069804d00e634ec7d88dfb0ade1b7c1c3821f1eb2402459a8b3f0b5e180c2ee421f86ca2a740108003165206e459983e307fa087a0ecc0a303722ccc02d802100062ca414e80d3014e118c0ec80c505762cac12c86bd1a7509660ec81b91666016c23180a7018a0b046048b3083b3096c0dc8b330586096459a8b3f03722ccc23180a700b6096c16582af1f062cac2d78003165207640518021053a013c43b86a50d5a37a436b86c704ba176c1a785fd092e10d420b82cd8a1e05f2165c259166a01d40dc8b3308c6028c02d802100062ca414e80d3014e0b2c69d82b722d90b2e0dc8b3304b60b0e2b790b0856f028c010800316520a74069804f014e134c6f242af9662118c05381a122c1096e59f81b91666028c010800316520a741b28a9d07c6100410f8b3d0dd618042b985de84b306e459990690006029c0dc8b3300b637b401082c5167e09641618b3101462ca414e8365153a034c027825b07c6376c291814b1db2191c88c91731429096e0dc912284b306e4599846301460d945dc8a9c8147028c12d8b368147096459d802100062ca414e80d306ca2a7482780a30a462cc40dc8b3300b6114c6ca8b3e84b706e4599825b167e11648c18b3484b7096459d802100062ca414e80d306ca2a7482780a30a462cc40dc8b3300b6365212cc02100062ca414e80d306ca2a7482780a30a462cc40dc8b3300b6029c228845f08ae2cdc59f8b35058237b2051c44b03722ccc02d80a722ea2cfc0518b3b08a2115c59b8b35080237b47ac85eb093506e602780a704b202ac0a281b882670c5402780a7026644da12cc365153a0084069800316520a7489f85f5167904d602780a7026a14aa0dcc02100062ca414e8365153a034c0dc856f167a02842fa41d781462cea0dccb230042000c594829d06ca2a74069804d03722cfc2bb845d1af61e146e98de50dd2001409b8708837306e459b802100062ca414e8365153a034c59e84670aea0fbc7178b3503ae2cac43b8ddd0cda01a47c88407045f110424a41d78c1e2b420dcc02100062ca414e8365153a034c1f4844f227e199209fc04d0dd237ec71a8e410cda1a9c0028069026e085a001c021058a0d9454e8003057e2cfc0dc8b37027e4454599413f845e000c15f8b3f004206e459b82bd16620adc595829901a60d9454e8b3d07ea075c1148b271eb204fa117c003057e2cfc01081b9166e0adc5958073057a2cc414c805901a60d9454e804f014e0f8c0eb8b2703b644c45998b3d04b22cec198856f045e052c591819d193909661b28a9d009e06848bc802d0b01075e039804d006609ec0eb80650cda19d470286bf04b609641aa82cb06c6174437441b980060adc59582bf167e00840698b3d0c02445c59386b10b5a16bc2ec8b34827f076c1b28a9d00060adc59582bf167e01640278b350b5e01240158387071a2ccc2e583ef0ae208a44fb400380b2029c0018b371bda2cd40dc813f166506e60018b3700b2029c72a413f80062cdc02c80a7027e394459d413f80062cdc02c8b3d00420d9454e80a7018a119c59f857105421ae4717400380b200841628365153a029c59e83f5018a0abc1a08b3303722cfc167847308da08c459d8b35062a0b348a384d5027e2f1c00186d30cee04ea157c365153a2cf401080d3009e029c1eb8b330b0a11bc2348b3f16762cd4115822502960abc19b43d78042029c0dc8b3f08e62cec29a81cf16490d5614d912c855f067c591402180422cb209dc3e92265008659e914f0042029c2b98575167e2ccc15a890280430d9454e802100ae016402d8b23055e2ca459983ef06aa0f5c398831716622cbc11f8b2703aa00cc032866d0d9237740098219167e02b409d43d780420d9454e805b16660fbc02c8b29055e0c541eb8b27047e2cba1ebc21b0066375a1aacb2f0042016c02c8aed047e0c4402540218b0e2cfc1b28a9d014e17ec0108b290b1a0aac2d88e47018a2cac1aa82b300e621dc59886a71bba19b41eb8069209e2c8c7c8819d062e45d477643d786ca2a741fb8b39168645d460f8b3a804317ec2c38b3f06ca2a740538e4300422ccc1198b27055e19a2010c2b1009e029c588846f07ae0f5459b8b3b0d0200b46ce822d00411a061b28a9d0562029c5888b3707ea17fc89986750d4216ac32585310a162ce22fdc5fb229d19a61b28a9d07de00cc225804f014e3c2c0328b350cda11ac3648b3b079a39ac8a3915c8bf7161c59f8365153a029c15585b11c8e2cac1aa88771bba19b42fd8b3308ba17d22fdcfbd06ca2a74034904f1f220e1c1fe83da8b630aac1b28a9d014e030c22585b10bea2ccc588846f08d22cdc59d8b350bfe0fd43408bfb034207645988b2b06ae3e6c0ea8b268beb0fbc33245b186ca0d522c3c365153a029c10e82b5166e)) (q (ReplayFast.packedGroup 6 0x3df2165c4ab12090b0e322865c856f178c37e42af8bce3afa150c1ff2175082e1058008853b18cc867810302890a6e013801d0249097612e810d021e20f212ec8670216245212dc4fd043509662308443085d087e2788a2a843713a42798a2e829f2fa45d3814f15ed086628f8a6e841b083440184dd101d085e178904682bb1bfc10b8b8902ba2b0a10bc15702a22ac2106c4f11a6d076631486310679075e5db850b0c8a0cf20eacf492142170a051c059014506e60778d8a828740ac887413f85de045c106413b84da3f9a09acca1062e3032099c4070991034e70e8296815f099c2e440ad8056156c13680a68157048c0248008814f10942e440a58416048c18840a1873e00aa02fc62f0c4e0cea02dc1291949014607c8e9a809f035c2bc4021856a3b2a006c9ef13f227c4502400b808640ea002c5f10bf211b42e4400381a2379a000c00100062ca40028b31053e1aba002c00300162ca2001cb2f00020aa459882ab167e000c0588e49166e0014592800d1d26446a006c001167a413c5918365153a001459281530006031c0068b271c5219b46ee82a9166202b405b8315064e0c7410d8acd0ade44a2006c001053a08fc59640058002000c0758b2d053e2cc414d8b2b05422cfc14e8b29015a413c5918365153a0014599800d0cda456c26a87831675003600180eb165a00145998001053a2ca489d9154800b000414f8b3105362cac1508b3f053a2ca48928d6e8003000c000914b00020d94002800301e2003459a80a123062cca006c45703ad001600680010156413c5918003018e02d41b28a9d014e03bc0758e59166e2c9459f8451000a054c59d8b291d262f0c598400d800202ac8278b230006031c1b28a9d062a0034594913900020c540068b29004211dc0018365187a03c2010d04f1646000c1b28a9d166e3e3c0778b250dea2cb2006c00306ca2a740028b371f1e03bc1948b24800b0284599845108a62cec59f8585066100060028b290002002e0018b2f0646256a004c2eb062100160538005164e075400180b5000200343368ddd042e0c540058e0500122cb473e91208017001459381d5001a19b46ee82170002000c0638365153a0134099800b0dd100360028b2706ca2a74019904f1646000c06380b700c23e440a98b251f1e04ec8be4005800602c4027800d00a219b400286ad0d4e3754369802100e601d459590d9166900861b28a9d0006413c5918153164a3e3c7c880c7009a37ec7fe813516762d0c59983e91d3a04ea002c003209e2c8c1b28a9d001a054c5928f8f00a219b4024800501d62cb40008f91018e086410b856f026604dc0108b3d166636b41c383fd20122cfa002c365153a000c058804f03a60014015813b070e2cca028c00106ca2a740068003018e01346ee800b0dd204cc6e88b2b06ae3a92005c07300162cac37c8216801b00245968001209e2c8c00180b506ca2a74053800d00a2067c0cb8b3b164a3e3c02d866d1bba017c599911d167e3a4c18a83731ba23a3202fc003016e02c40278049070e00ac0e982190ade3a3a02dc003209e2c8c0cb8b251f1e067c59d80c706ca2a74034912f07e62ccc5a18b3880a30024596904f1646000c06380b706ca2a7402686e91bf637845bf866d0d4e0014034821907c60f1c2b786f6801b413c5918003018e0d9454e8073014a2cac37c86aa801300048278b230006031c1b28a9d01d62c940cb86ab062a002403991208013413c591800301d62c940cb80ef166e031c05b8365153a0134374866d00d201441f48e868003413c5918003018e0d9454e8b31033a000459680eb164a054c05786af0003000c0638365153a01348278b23166206740008dfb0d4e1ba434d866d016e00245948317178637948bb813f0ade017c09d8e8f16650026004904f16462cc40ce8365153a00340168033164e076c00180b501620d9454e804f046215bc015903b070e2cd45998e2f16790036004904f16462cc40ce8365153a013400180c700021ba4336804f014e37848af8b2503723e3a000c0030162013c039807516562cd400090d9164d0006162836503de092c0018b310012016c5928f8f01da0d9454e80731656003400082c5209e2c8c0638d5d0ade034c0ab8b3d0c0a0fd4032866d0cea1b243508e0b0b56185c6b3873281a715bc1b28a9d001a000c0638e290cda1b243738e0b167e100c59e405b86ca2a74000904f1646067400180c7009e029c0a983791dde38a40bf866d02ea1b041a783668013413c5918b31033a000c06380b106ca2a74027831500b62ca4069807300ea00245958b3503c63c1c59381d91f1e2c940a9814283b3013c0398b2b03c601d459a800301623c1c593800900020c548278b23033a031c05b8365153a11dc8b880f102863e440dc866d0d1e3c3c599878d0de62cea0dcc365153a000c063916b00c9050e09c8dd91c51034e18a904f1646067400180c706ca2a7402686e90d36034c09fd04f1646067400180c706ca2a74026804f014e2cdc7c780ef164a2cb41bc8be722a23802069d04f164606741b28a9d0006031c058804f165e0c7c19580a3164e00cc8b58e348147076c7bd405ba09e2c8c598819d0006031c1b28a9d17860c548278b231662067400180c7016e0d9454e8f9102a62c947c780eb165a3c3c59983e9027e00040058ed50ead) (q (ReplayFast.packedGroup 6 0x12c51548578096215a48bc04b122d1ac602586b086b3012c1ac4cd78096393a2c0c04b0b0104ee025813a8a47012c291442f809610ba464c04b11910cc60258330855f012c157400b8096002a65fc04b1ef532d60258f06843b012c10e40a180960282656c04b21e932860258fde993b012c8794c9380963ce241ac04b1069310e0258c4298e7012c77c48db8096236a638c04b1ef131be0258dcc98b3012c81d4c53809636ca61ec04b1edd30be0258e44985b012c7a5448580961212483c04b120d268e02589a29853012c7404c278096372a612c04b20852aa60258aa8983f012c7f34c1580963fc2609c04b1c8d303e0258f829813012c6f54bfb809631ca5fbc04b1b292fce0258e5297cf012c72f40c580960312015c04b00552f360258d649787044422448fb9cea23ea5dcc113021a1eca5d9cbb706792e9671d8fcd03de04245cccf571e5a3d9a5c6c7351e4d2e2617484968b0f07c42c3491d81260a52304c91d0c112cb61cf80ad876602b24f4c04b02e63d1c21283570b02171c6ca848f1137021c224485b84ce216c0574793a0ee038416f476b86ae109405385c70aa63af20bccf4702d618b42128179014d1d6602584b11eb600aa056c04b077a05cc05647458c661cd60258e6e8e4f012c44d470f951227a2386d08903251c0e025811d1eed18ee0258add04ce02bc2e3862f10c6087205ecda118dd0156287842a80970154025834b0e4e1e4a05dc1ff1e5d02e61038f24816334bc64985751a31027e5968bf680b3027c031405580aa01643868f370e05015602a804a80af1d645f54055817202c40e780590e8a02f405c805700aa408c0e18bc901761dac26a852d171902ee02b80550286136c05d8f1d204102ee31d865080b340a43a280bb017202c402c805700aa0dd439a870f039e070c2ee8685062e2f225bfcbd90c5a3d1a5b6c4d5181d2d9e5968bf48e5b12a46b5463b8c7218ec3964b618b86172415d90a8967f34bc68f85af19692cf62a881db0ad9007e013801f16d231cc85d40039a1233cc22d8cf3187233fc5f7800315f92cee2ff860519b92ce659c8b6b01b62d8259cc0cd019e330a59bcc590a6e354259ac07b00012cce011817c96630ffc4934b2f987218146104b278b862c9a12dc639207d083612d820c965b2cb426a84cd1a252cb668a84cf1a4d2cae1e98a3c9653014c22e8df8964f37c41494b258c6612c625884af00551ab63568c209647113c229844d1a692c562a689450cc92c46057846d1e4d28066b48a00961702dc059852c8dff156c13285c480cb019437f803100012b76133829295b711b477d484d8166030424d4847908e2132568c51f13d52b360888f3495872b0c62885311a652b0e2998d329563343477e8c888f4309743d081130f7d2aae6a7860119ad2a9654a8a9b0b262a3254ec36f19c52a2638884e90fd52a061338762945718c425584ad120e3cba4f4c711101e13ec4f44a21899613345f94a158c5618bc2c547078e0e11224fcc2650ab628824fbc35f1b7927c6233849a905f033c41749ef88da10aa4e2c15515552106420910d10d6042c48c49458bde3bfa48bc3971fcd1ad60ec82bd0d69240e475884d0226262a006c00d1a09215e0fa82010055211e4238856905f10dc226882e90d30f8c03247c18f8221a4086810b122d1f0640187a302261f02470d07b11d5211e1af884690ef2e6470a8bd290cb2194613860118a5219630285ff185921866718cbf0c0633aa41dcdab1f9a2512154cba5185e05345f142a585520a9463b47d58faa06fc3d0478d9aba08c415f87628f0b04048b347838c5e18ac31881e91be242cc2c54779820a05ea3a5c64112f11cce21090f68e6306a40e7471588aa2b72340c0ef0d01008607780208e13032484b46ff805e42d237ec4611e051bde23687788deb054461446f180b230921aac19106a90d960c583648dcf038c86f46db85ea3f0a36cc6430b151b4600c8c708d8f054456d46c59b363a8c22445f38be6093a361c3fb1d511b0606f86f08d7f01146df46bd80860e2422283bc8d73145c6cc46b58c522c2a358c11f02322322357c3871bbd0c6e1af831a86b30d6482589a28d5b180c61d46ab9d1e1032353c22d03d90c6e173831a8d4b11cc2fb46a189421d2a34bc59718211a5615f824e8d1317446ae835a8d0f2a5454d85cf15311a165528af28d03119c8c4428980f60a2233ac5530aae09da17dc10105f519a651884f7102119962e485c30c430aec2fc460d898e134a2fdc345025117d67428ce4869f04dc1a745df84da07b22eecc1717aa054c57245d1857a08c22e5c1ad06e90d1e1a38ed28b6311f430645878c42159202fc05f0b15160673785c88aff102c1dc45798b42167c504452b889e2db2291c2f505e63f9a278c17502f606bc28d44d3808e39e41df449787260f6222fc01b004a049a217c025005232b474083be882f20ec20b810d02261eea20bc7fd02162442201c35f134d100613390f1139e1c521ebc685209a0d6a1b3c0f902ed0d9607c81a302ed0d5606f803f012d0d3e085816086830d1c6e243378f4a072c61a43319ede18ca195c5c9052a11b4800432993d6385c4f6400d801a2a0419485a30b3a29fa194ca811512157c54088e0864f00a4137827505761df218fc55b014d0c7613382948417047410542cf8402) (ReplayFast.packedGroup 6 0xa0e02080450325040e2a5901d070e22ca00fc103003e0eac14185a50b32040c00f83a3124a27f2141c4e70f521c943284103803e040c14e8f25040e246414184f7003e0a747928207020616da14ec10309ce007c18785990b4a138458c8911053a23e2270c01f16320c3c2cc8103126a0c3c08185a5003e139c14e88fa861f007c58c84e7020624fa141c103003e0a0c79282070f6a13843a9828389ce0a0c18788010b321ff2187c283003e040c28185990f76087c4058345040e0c3c2508dfc8a07139c41542838206139c00f86470456237c14e901d08e22e2414189150b4a23e2141c01f09ce0a7438084e7003e237c323822b203a11c45c487bf0207007c17e867f0b32226479281ef0206087c30e4103803e2264792820903de1c642a68849112219fc323822b11be36b480e8f0f21360e1c5068c2d120a328460086db164a0e9c2818103047e285c8678eb506ba094c45e8283157206dc1be89b4917b043c27b8bbb0c0a2e8a44cc8910cfe166444c821f14592266273801f0c8e152c115829d203a0e1c4824891900a19fc44c87539122007c79282090a9a2124323822b203a0e1c5068c2d1942040c1a1835d0f623e4c3ec42838c9622f41418752913319fc380889191223cac2cc880a8e03139c00f8899053b08ac380829c913316946d9467f9132139c33f84e091333bcc270c4e71002139c44c84e1101922662738898946f12c428d4a2d9e7a2902506d03313e31c64104802a853b152c323901d0b160f5414e40fd81fa421230ec61d0ca1223e28386aa8fff02d40618498853b191c0c290af053916767ba89f089cf007c27383ab0b3a192c106888e8eeb1b9c3ba459d89ce007c3258523206607bc10388f7093e083425b859c8c3b187431b82ff12691dd678680e118c116766b189188a070ffc11b901c812b02543ff8c6089cf007c32580170a06139c38887750b3a1fb44fe86371aed26e60df88508b3b16744429059143d26de26086328fbf3fdc14947b38dce185a3cbc56d0bf70edc64944e78a06192c00f80171f921c441d883b503961ecc1a285fb0f2e139c5db8ab889cf090c037823d048a3c9480184e68f67007c32580171f921c4419b47978f2e16743ce87fd0f76386c40547978f2e1ecc3ef8e1b0fb926361d0802a925b0e84614448f891e121c0624775939616744d34503803e191c819854b0092140c1d187751165140e00f8503003e152c1d08904925736d452847ef8f361fbc03d87aa9187335c125401f803e18dc4618d77103523be5858706803f230c00f8a829187007c2ca882309fa223e448865090f70e6c629481785b2099c7f447d189522aca3bac22d0ee91ee625486328eeb2f34650477189121244062476d84c60a421b4c36906d603123b4c4ed184d15e609185788ecf06bc29647438c5a1ac4264472797d2054c57b40878892146c04384b08cd30bc45d944ed808e1322273c6171b02092a1c9c04916f9068633484e109da201200fc1a11e6e248c00f83450726376a0d0c88f03420746273892a834307443a18f3310221dc43b685fd03411c2e254870a8343070c0d0433b81f205ea0e8c1d10b2a167c19d8f3714c5114623982b501890cee0e884510e4e167c40681bd04561c9432389b91642247c17483451cfe0cea393c1d10b3e1c9a228c1d108a2167c43787278e4a3cca228c1d10b3e1c942288f331371114600f81d10b3e1c942288a328e4b13f4273880c88a307442cf872503863ccc3b4876703433e9c29d854107020df40d0845119751c9679b880c8cff35b45164579823600aa159c33b05660cfa02fc64700bd0ace0d8814501ee371202fc2b3056a017a00fc64705d2007c1a2822b1dd5074652d81d10cfe16642d28b69217604245fd81210af228dc52b85991f8220522bcc7750af11c2e0248e8a8cff26dc0e8870b0cfe1c943938f371012070c54b8a0d07020b141648f5711851c9e0f78f371c0e26322bcc64b0af119fe2cc8dd1138e08ac178881b1b7a0d745db90ce83a3074443d87b90cfe29fc31b8d77102d19fe33f892d068a0e4a33fc67f102d074643f87b90b3207441a283931ba107463938f3703a11c9e477867f0fa107460e88d928727367c10282a105e2191c115833f0da21c9c464839321211ee643f8dd314b61ee41a2864704560ba419d835d1b7626de79b89b68f73375479b8dd711de1ee427e8d929bb708ac32382e91dee0cfa6ebc2e51f9620226eacf371319374e52d85991ba33cdc52b4dcd985a18ca52dcf3714b5372e1028d71a0d6275607c81268ff31fe44ea48ff9ae223fa6d4cda9141136fe21485c29b5325543878d669293048451584c88bdf25547e8857993ea15e450345ed8bda17bc06244039b52100c4a4497b84b61942201cda9080625ea6d9ce750fbd36b62f6900508d23bfa6d4c98306be25526cecbf5160a054c6204d9983d209d233fc10b09fa19fa1a7c1bd09d20d3a6cacbcd09911d8607c87609b2706fc64d8605070135ee1d9802a9adf03547854d6b9ea21324256870c9ad3147c29e4d658a3e3f5a4f9d03513e53566090906a9a9f0e1c5764d3b90663cd269bc24d1a5e092269ac24d220e0922697c0e700dd1a5615a8694859718b41654cdd9772417a5bdc45f0621012e0258b7a9313012c4c44b2580962c92258c04b09611afe02586be9457)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39e39980e705d6367c83585cb03ee081c08d8579017e030c0bb87a7073e14b469d47a78f4e0e5432a86608f4f14b479a44c38f0e130a0bdcb8f016622f2073c0e703ee08143d38027179a05ec62c90948f0f190c28540e786de1ccc3ef81cb06260c2c7f581230c6218ac1768bbb1b323894380878710522e3c07380b5187e40346c8870f16a2332445748299cda050a3c3ccb906de20a46c8878718b20e7c3e884930fe214946f0482999721f7c3d787a310521f5c0df837e9c4b131c1894e0b9bee22826f0caa71a45349e06184e08e671ccc0ff8d2718e137765c7900d01ce0a5a693c7331ebe0bbc175863105da3f840918e250f4d1f9e2018ce48e671ccc102820703ee1f9c6ee4c65a10242e42f1907c912f0c34315863120d632945c78241046e02d466480572152319444b46d18da2051a3f3c733040a07dc5e687a70ab237841cf865f1a4e2e3c12080e90c2e178c3f38e0a903340dc40c4e0b804e15647144d279bc2197c399820503ee1e9c1cf8559004e2f341038d2705d618cc28586492172178c419838f20c2186c0bb4d279bc2197c39981f7040a1e9c0138bcd0396382c0a38d268c7f28244fa89fd0c7e2552717cf970b8538a662c8f9703a9378639981f7040a1e9c2ac8027179a081c71482eb0c6637845c780b316161d640bb4de1804e15646f0842902e21d6429684730b85378601381cb02ee02fc4268e1d0bde190c2f945ef804e051c387850b028617bc1cf8de09c53009c712c17b1c17009c7054d2786de1c3c28581431972349a70ec0bf01660b7a70dc9b90fa51cce3998c709a4f14945538d268e670c2c18980fb1b3e0bb42bc873302f530fe1188d3696fb308c3028c3e94a7294c25c473388521f4230ec8ed093a093a2cfc733005516665be85990b3e2a0a10cc61d043138564bb821919cd382e21490949c0b2a647ca8a8c9bf714946fd4e0388461722700c46b0b8d37fe2e78a829bfb102c1274dfb9bda340a6fccdf711b9086e10d882c9bef22346d98ff9144d187653b85930c3929de53b8def8a3e299a6f6ca7d0a3e29c26f5c26f00092e3e01d806f00720c4a43bc87702b22e3a6f4cdd920b52ece0908bb293af281423e89d69bcf185412847e99c2a2b3a09acd29026a41223edc7e908fa1f6a6f2cf990b91378629287f1154e352a6edcddb15c91f9e324900a801b1c3c00647878f0e1f9a387cde10e1d1e9e61e87a68fe311ec23f87f09bc31c444074ddf88fe08626eec3b9077e0e243be80270ab2172415d826f024e41aa2f7c5ef0fd533d66ee85730aea33d26eecc7f0ae2322a6edcc7f07d2320a002c0050b89375e15d826e98af1cd42e24b1d98ae2c740a98c0c9bab011c1df4b47819203445a34ce799ce2fb418b8c869ba7009c00e81269ba300246dac04713a9355e1458f1495a32b444f64001806200bc0004abb9576281a3c3c7870fd11f9601d806f02460c4a33fc67f0fc935362638bb3873e2eca407c4fb09ca203a66dc3b109252aae5558d5719b6180c6a647e595fa33fc1f48cf289870bac83584c30c5e15542ab87a78af20c323c3c7e50f4e1e1c3f148158b3620526d9c82d1b2706f44464a61901e06f44384a2388f6288a10cc21914f52966076849892df0c2c18680451b19207640e896f026e298251cca59147129ae52284dd14d535b66d38cd48987130c3194c7198e20c4a65eccbd0ac52f765f88be90c062f72326cff30c9922f677888bc9ac7302486380c48ea72b043a9476d80520b6442b876c97672ecc186492b98b2356a400c92b024d1e863d28c56827f04fc3ba425d8f42097440047a9840e1ea266ecbb919ba20da65dc2b1046104fe492813f122d30be5e682632025214e1038c2e8f3f0a4414b8d5d20211e6e0e188528e971e6c0df879e80bf0ac402f45ef8c9617ba31cc6390e9514ae068852a81fb131407e478581da1cc2197c32f0f090cae19585c497030ba4875442f803610ba427c2ab17011e6e42781c30f3531c60238ec2887b218c21e4c61852e0a541688276985342cc2c64c279cc6307602383c097f708140238312977715e4483831297670ecc61e42b384560aca5d1cdcb1b3d2cee281865295572cec55541ed844a07b25c4c51d1fad2df6545859515250a3e1478f6896f7051c73684ad099107b613181ec85130b241444b218c521cbc5e64af397c6055c5794af588ce17da559c64914a129fe0d68e5694c7007c12d8f308fbf096c3ef4a5b873600aa52bc595116128b6307858c936f357414842cf811e0b3a4d6c40d07a60f024c2c085059d0c3e16c830f1331249656083a70ea50c3e6ae81ff061d245601380191886097c0b680c49223083432842118422081c63848fb93720df210fc21f0b2a1cf204ac041012922f6097830c8a070744281489982420c34448c3ad073630f2443c9ad06be2612405c887040a07dc40547fd8b1a41543fe488786160c4c08e8c3c90171c0c61e830c8ffb146c31488868fbf074432847dd89fa32e23dfc2571839172e2e582eb1b3e3c7c1ad47bb85da2dea3dac7710c2d1ea6638856d0c5e08423bac99903fe0b646ae90fa8ea70b641018775052d1c963ef82908e030e8c17685788cff2bd457b83ef19d918767a78a748b6f042c3ee45a582d227c2281c01f12f5139e2b589b689c302dc16f430f9d32092a14ec08d0891) (ReplayFast.packedGroup 6 0xe1c2c68a3d061608cc407850b199e34ac6948601153504862aa83871f0d00de1c38029006600e434080370d0a0b9c0908f5f03fe18ac1a8840b13c5048601b803900661a0434282e7004e00a460f889907120dbc13a817b13c618ac185830d03de051c08483070afa048420482410afe2a2c51c8b3f1bfe34943028cd08aff3e545354121824210322becd291a562fd40738d130ae22072183d109132632e427186a082f7009c0148037183e1a0401c80330d0a0b9c1c58899071215fc1a8817b060e19547314307860e15f40be81930a362c2c7d942e7804e00a460f88990fbe0dbc7ec868705ce07fc1a8840b0c991a163408027005200dc60f838d0fbe00cc7c38b2b061607bc702428f8ae615c464641218ffe1e9c2f9403786de00e434087df00660e343e2803710a63e8c7ec86870d0900de01c803307120e343e2838b003a009c1dc81211b923f842be8193006e3ecc14780b50be51f167c386608d4b3edc65b46858a1a2efc69546098b261822326c20d1a550b9e7ec864d05cd1a0601983d18ab20c9e1c485c2806700e4019880a85db14146c84033870e00ca16bc3d307a100ce01c80330fce0b5c32f860f08922ecc405839905da36a2189cfef096d0bb6806850d0ddd0b5e01c880b007200cc3f3866105ae17c46c88d4d0732141216bcbfb101600a4013838d073216640ff892b0d023d5a0c2c80b0ab20c9c701403385da197c1768fa30fce00e43e2889917f60f04730802907160e3401981ff0fa207fc321858f057e2d840c286a50a362cca019c2ed0f8a3e8c01c88990fce0dbc730814717f60f041c6838b00520f8c189830b021218ac32e84db0816101c1a8824d04a215bc15f883305ae210c2fb86a5200e146c3508685154e348c5838d1d1a2a34b463680331add210e13c84db06de17b42e4828d1086062c0bf868502ca06bc5538b07178a2dda421c1090d4120ce5b08f7505bd1f462f88665018637aa3e2c2ed1f461f9c01c8bfb07720ef4846812114560e347f0830d0c5615f40c98fb316c23dd234ac0b5016e17e22bed0072112399c28d42ed8afa3d7c0ff82ed0cc20b644cc908f1e1115f601c883312921f9c2be87d1108601ac01b84090d2a07dc10382410782225c3ef82751fb208341b787c5199e2dd413e8cb28d2b210c01c88330afa0dbc3f387d1081200dc4a483131122042411d87df1eda083402b8694912f15647174843807220cc2be87d10c1e10323e8c949002e0ee22bec039106625243f387d10afa01ac01b806d08120ad444881ef040e08dc1e0838d041a0dbc44b88431a3634846948a1316e9210e3998842912f00e44a4836f15da163c7b6830d0c6a015c08486510d29224601c8949041a1f141248b9d16a10ad615a82de8f8b0dbc4508d1b1a422dd421b88ba8afb1f9c20684e100421ffc3e28af504a23e642be85c88fa300e44198949177e124c3e886ef07722e3c1038f251ee9210e2b488a68d2b12fc4ae44e18d2a17e427085f2906700e428588990a0d20a611b867e8fcf00e41c4880a8fcb16fc13a47d186de1f9a3e4ca491dc629123e2c58d0042093a2e5c5e30bd6172a3d3c0ef05bd0f461c783d10cc91e7e1c78a3c8d4312fc884464d8fbe2a641548ff486a3094465d824c85cf265c4b58a8505ce0d422ccc5c91bae170a1a8c99706a2233a202c47f13ad0dfe52188b085df29c452586a111190aa62cc8aa484ef2bcc672403984ee1f241028d710f9200e432681ff0cbe32e43ec87a50f620dfc41540398f92081413b8d71007219343e4820703de072c13b836f0da20c34177865f028e0aa43e2840509d229ba368c20513a910164538bb5116100e632680390f9208140e582771b22275418682ef028e329411b840515d9087e10f864e8c9b193413b8dcb0f9119363d382770c9a32e41b7879e8c9b1f240ff836f040e072c13b87a70da2050c1068241046e332402b894b10861a844a644f79fb2442427b88471fb21ccc884810d0c991f2613b8c708f8b211c4c986a122111e9e13b85068f3f08346724733914e295c7ec470194be385c53a427784ee07dc01c8891061a17be1cd857884ef00e4448830a82f702fc70e85f281cf346c65985af1a5500e601c8f5f0c56039c3d3850501cf00e47af81ff05d6377458982ed1fc21ccc0e581230af2039c380839f02f617bc6c8879f05a243b413b82948bdf0e7c24985ee82f720cc3e840e78072131c7f0403981ce2e8c073817b00720c3431587a78cba1f1201cc7a700723b0c0938207004e0efa3e2cbbf066d1e9e1b781cb1cda050c65c877709871e94620417b8a0a039e39987df0396039c0bd906b0b9604247b680b50fca130c32f81430f4638b43eb44c385d6172c6cf80b50fca0b540fb84c30d12093a0bdc0e70e66072c1b787a70cbe05ec189830d040a0b841778c3d073e20a404e81470e1e225a0bdc11b01ce1e9c32f8733039605ec4c088bd120e0e7c3e487c4917b26046f347c98c36052c0a1417b8246046c08480e70f4e197c1b787330fbe072c0bd81f7060e241c5e68da9073e1f140a38e0b0286338c5c782410c2e33a480183f107ce3b84689417b81ce1e9c399817b11791f163ef87c90f8a0b9c41448bd8246046c084836f0fbe072c18582e1187a197c1cf88291c16050c76789be90531f7c65c87af0f920d4441247a7a28a)) (q (ReplayFast.packedGroup 6 0x5b40ea8a651d922a320eac74d043d05b616e800900660d2c0f7836700721d340b6853f1aee208a0b6c2dd001205b4425803304863db41a5850703a905b6019834b07a205b416e800903de045c17585e7087a16f401c8399120e041c3198635072a087c10d43958ca20d9e525831315190b76019810906960b746fc803306120f440b6811705d6179c21e85bf00723574245861104b50b7601c81ea84b7092c351844882db00e40198f6d0696072c5df850d05ba00241218ab9105a2efc7b04117822e05b410383ab1ba105b61e8811700660d2c0b683a507aa042400481f7040a08fc5e681330c2d05b6019834b02da1f7c08b83d104b600240f7823f0c2e122c5138a8d1f2a1ada12dc11700720bac1e880330612117c344857f0f0505b608b803900660f441a5816d03de0c240fb8205047e185c12d8bcd0265096e0f58a4b151a0c4c7648a6483d71d3410f865083ab072c3a5873d169a2ae43f7416d822e00246e880ab807200cc1a580ab0fb9045e01c82eb07a200cc0ea8117040e3c9438c825a822f00cc1a587df07a2045c11f861708ee28243ef882d11fa274a08bc033069605b41e881d500720bac12d87bb06ce092c16a843d03d600a4012801b022e19243dc41178fbe045a1b3cd5d0fcd096e344857f04b6230a0eac24317062604004416d87a200cc1b38205047e185c1ca8d7f0b86171c0ea873504d605b42474395840a05cc48387351b7d0d9e019834b00720bac00483671fd6048c62b873504da170c2bc864907290d9e16e8008822f05dc0608433022d08e612d836681771f5c0de8854807300cc1758f6d06961f7c11c803902d602ec283820d0a4a37b42be8c0a807308e401c8022847300cc1a58459047207fc16880090bde1f7c381423988b20f4401c82eb00660d2c35082390bd617a421e8f1f00121e0c08483a507ab1f7c6fc423988b20f4417580390d4216341e987df00660d2c1ea8309047e241c30b8173020e11dc099820d04710f56019834b00721f7c22c83d105d61a842c683d5001204243c183a511ba1f7c6fb478380120bac3dd825b13aa335c3c144598fbe00cc7b6834b0e1e142c3d3425b817e09c443141178a161c3c0e58f6d02ee14946f680b3193e351c6aa8c5518ea302c03782ab00ea11646f18b1a80730f4401990812172178c136803904b600242f78116847337b429c411780660f4485c85e30072096c08b823906961c0e7b68507041a1e9a08bc03307a242e42f1803904b600241c4811684b708fc11a86170b1a122c1e98d7d02e6241a11cc3d10072420413680090bde096c019834b122100e63f4803306960f442f190b90efe08e4840826d046a1c0c2868bbf0c2e118400480b905ba05ac08b8bc10efa0e3c6f68e33138200e466c47e980660d2c1e885e321721dfc840826d046a1c0c5df897a8e0700247f5812318b10b4613181ff05d610f41688290822f0bac0198309023a045c38187350fd1193617581ff04ce1c5c168843c815702ac00481730736241a055c4a901560bac019834b023619323f4c5df04da1f9e110843c8fbb0bac08d812302ee1cd4431826d0fa32f3482247c59be230a2177ca71105a292c27182ef10591e9e0e587a50afa2f3a3cfcf1f08791e0e035824a8e033cd40bb46a58d4a057c0aa8ac48d4b2b540ab8bca8d4308a424e843c8d2f3f644bd87dd1fb11a1e3d285408d0b131c16e46819eb23a242e1464d8e6a41122e5c0ef065a277c16f457f8186039c780457d94e220b409b89788aab132431489b089ef21dc3f48abc89c32c246228159175d0f46019834b0cc10c3679a8aa68617102c1a842ed89ee32e216ecdd31ba909de2a989451bc905ee77388ee8243341461c815517dd00e60b18e3c806f197c3244033807200cc40582eb1ebe008c01b83d081cf030c8134037806e197c01c803305d63db46cf820703ee07bc6ac80e70d1205ac292808b1c2a04846738965091a257a090ca77176a1c02073c037007200cc40582eb0c86398a01bc03305d63d7c01c80230cc200dc2e585e701ce058c15740e780da0b742f94037807200cc1758f5f1ab200dc32f82ed0d2a2e3c270408b9d2a0b04813403780660bac01c8f5f0046367c0fb880b0cc2172c34480370846183c30884490116244a01bc033007235646cf8207077100ce01c880b006600dc0bd812101ce07fc16c89991be20922073c03702f60e7432f803906de00cc0bd8037024200a413a827701ce1f7c5a08a8d07120e1c1cc8fb306162a542a285630ace15c46878cb116e616bc13f88d886170dbc35240e78fbe226401383d316560e242c6830b046e08340a3850701cd09de01b87df0cbe3f62090c01d004e00a42ac85c318ae10a40908f5f03fe0b641308b2b046209220bdc037006605ec13b8f5f13321e0c3ba4277807200dc32f80171b5200cc0bd87df1fb200a41b7827507120e1c1c68277060f2a3434b8a9484ef009c2c68a3d0b120c2c3c38237101e051c073c27701ce20920bdc55902f6170c7af879f0ee905ee00e80270052225c62b8429024309bc05f817c806f00cc01c80370efa04841d08bb3073205ec18682e715760c1c2d08597152505ee45888a702f6165c20142e785ce2a2a186c36f19d50c1e3e4877719790b9e6ff8a8682f7229c60888b0824300dc1cc80330fbe0dbc0908da91fb2) (ReplayFast.packedGroup 6 0x117a2abc2631c5514fe42b8d4f197d1436047811e89ff0dcc0ec44fd804a0bcc1118eea89f30b6456e44c393460acc21e44bf807a0efa25ec4591ecd12ee10981dd1d2105b60b685c2897308945c9445f82d21d6222cc0f92109108e3be85c504da00aa1d7c3af18dd100e68b857719210c4e1338717063a0d1c0488c4301ce0c4a1acc267068e33e4791861106b10f562a2888087a3099c21e43af84da310a14ec48f053905e621280af10b618b40bc434b85ee0d2a1cac55319410dfe2a281f10ac90d9e26484ed21390d2e2ad85de83db155c0f642ef8aae0bba1a3c5591c050d1600490be8683002474541ed85ee07b20bcc9e90ed605e219dc0c316290cae28e8ac28627038465643118ec23d42187c0af162210aa183cc59146d0c0e18183ab0c96083459d43038e222cea08fc019023e1c32177c2f30d4d0ba6021872a85bb0ebc1ce8c6e856709b463742a18756005a143c4731e910816133832a83ef264c20183c71161061e8778043063906161eb8c090c2d04fe05983028067398c019411d818210b2055cf592012171a050d06922d2171a01cc40f0dd900ce0f08ede801300cc055800905d2191c1594033807200cc00486450696367c0fb82eb20d603e465f403380720d2c7d18033014200241508ae90cbe19145b48347021204740f781f7030a202c32e85f109b6081409f87c9097612e425188cb14ea2ed4526413f8a4a343410c8d0a81430024050813f00720d2c1438186827f00e4322834b098e197208dc5012079028601c8341001100e60508009068a371415080330cc200e440580230efa108c307818f089100e60048345006642ec0fb8dc500721b42050c0a10066046c09f8009068a2da485d8109023a07dc106880b060e081625884210a3605940c78ee70891028601980a10237046c09f82ee83d70f1c3f5411b806607ac0fb820505ba046c2cf8033074a00241a2813f0e1e142c6fd4309a1062822168c7cd0d5502e61608a72806702ac09f80b900660ba458c8b6905a242ea183ca5314950b460f7810906120b4205cc0b901563f4c004428780660ba4322903d0a0225bc19f81ff0679075631381d514e5048e5178a3f078e279205cc0ab006602e416e81231f461914143880100322e02143c0ab0066048c16e84c72079048e09f80ab00660a8414382dc817302ac01982e90172048c16e8307061319146134307827e02e409182dd021207ac0f782d185a22a320c3c5052079048e09f80ab00660a8417482dd0246046c39a81870c8a0a1a16ec0ab05b90bb611182271bd50b766e2803281e301b407842d18ace187c2a284bd147d096e2ac83bc843f0d7c452421b8fe21f6a09fc13f16321f7a108c64704563e02103c2af0b8907fe1138a72834300ac2148580827f07ac0fb81ef027e002405581a1003e37142f78569206d07ae85d800883ab0b0415c85c48343068409f41878c66430c1118bcc82db11cc332413f8012045e00f865281570d1400440a1a062252201cc39f0af100260048039040e0f447928737027d002601c82070ada18bc1088033069600e438c8009040e3c9413a87df1fb20dbc0508dbd039622bc4e6897f01761efa050c7df105900e6019834b001200e43ef83d1014202ac12989991f6d0286019834b0fbe274a01cc0330696002434b80330696002405083d10072266412989d3015726846af8978814307444ce8d671b7a1f1a01cc0330696002434b8033069635e401c80330696028426d8949041902867b0800907a2420485c8b9d1e3a45ca01cc033069600241e8803901423f644e987a506f90286050874d01561ccc32740ab8e9a0dbc7b08fe50156193c2ca88fb139502ae0e5874b169213f43f740a1a10242e45ce91730c6a02846bb8cb8814342e405085e321022e742c68a1722e618d40e5836f0ca2136c1068f51075a1abc1ff8e6d0c2e1a94162837b1e6e1f3a050cda918ca0c1c3a68da9030e096c328403980660d2c01c80a1074a02ac00482ed043600cc1a583a50012141c0e5836f098502ae01c80a1074a07aa050c03306961c3c0048033069636a40508a8d00720dbc7ec850b0396310469480bb0b2e26e2050c033069636a405090c10b46002401c803306960dbc1bf850b1a51028612d896080730f4400490812172178c6328b9d084a122c50a874f1f320cec188400987a200e4050864d027e02841e881ff05b20a5c004818f01420f4401c830f01560e9405083d100721dd2055c0a103fe00241e882d9052e00fc168864d007200cc1a58dd3024e157455940a185d602ac10880ab00660bac1a581171e5e25240fb820518de398c26d816701420e6c31a8651105a274c5048e5d144d045e019834b041a0754019834b14962a3425f8109001207bc18940ab8072045c0b680b9015505b617583d7018603042bf846d08e61e7c01287010f7502ae08b803905d60f44019834b0bce10f42de816d0156087c0ea84f90c7d096e4f984ff1031087e1e8816d022e0bac2f3843d0b7a09b401c80330696096c10f8009050f04246fc425b80660d2c1e881170bce0bac21e85bd02da02ac0e585bf007235741298f6d0c22183c12d844903de0c241218077151a0a1c46a87af116a165c27b40ab85d610f4136803900660d2c0558009043f08143e841d580723d820b6c03900660d2c16e800903de))) (q (q (ReplayFast.packedGroup 6 0xcee0c980f920f106f60de8850866f06f43cd4273804609ca155c22b21220e1c66b839319410a6e14d82aa858300241a6429b8582077416e829a85ab05540ab8ade85370b5416081dd0536307c82081691afd0b5616081dd05ba3e6c2de86168583197c00b82ab83ba0024807429b804641b2109c1dd0012084a123ceb506763e62117c5cf0c11089e5408267076a0d1c62189a305820f4210bc1f10012238a009cf250b5a157c61d8f49042e004c61842179e920e24792876303ba01242a68217185a089a10bcf4908d20e243b18c3b0a9a157c61c822f07b230e461d83ab07f60ff46198c351b2217fc10b8617140108be2d68d5d0d0214a460b83e318660aac2b985ff08a6176c2d386e30dd5085e7a48f25042e30c423482331d1e3d242a6877f0db20eac1fe820d1869089e2348d9b20d20e9c3238b251ffd085e7a48c3b1e4a16b42af801388ba30e40098ad3046e305c1208c211d721bac88f83e307ce30cc0748461045d004e2b883ef0026169c30085ff184230cc1199113182e2d1c42740138ae2117437086e50d9219dc1e580070026305c11b823315a61d5c61041ff8d1e1b2426a845b15922aba0f5d0070d2a3b6c2fc41d795722e1c0eb86c702b62afa0ebcb87138a2ab2091c6a51b39027e510809e823f308c5ef815315dd02ee3ba8192808b1bbc73b81930077401c66a4033816a3b12006c11f0d6e00cc022803b02461c3c00680bb1bf61b440b584d3062a13b45db833914e63a9405f82d500de073c4a94123806640f201dd03d0e1e37ec091839119dd00ce022850b0066191427e8d350e1614fc17a8bb7156900ce0eb804503d6403428587010c8a34d4120803b01661c343cf82f115ba00ca0f5c50b0e1634d20ebc0450a16141432284fd0e022edc19c8df5067e06b483786db1b8637cc10b8f35196a091a022c045023f192c28587110f75011608f804505b2177c32f850b0e1e0b646628dfb0456075c05d82cf09a6088c0b58119184a07fc2bd8ead164d02ee387850b01760a6c1ee8cee83af37ec7a88ba90e521f02022c11f0cbe1c3c285822b008a08ec11b900d1a0a41c432888ce808b047c32f870f0a1637ec115822303d60e446778123008a319c3d7850b176e05ac755814282473d445d481d7024507ae285870f066d075e47f8821078e24ca05dc70f0a16072c61a80bb14c2070c0f589b8823f047c3bc822b001a40f40eb857f0c1a05fc1158493044e088c5db859f072205ac33f908d03fe29cc34282510e06215c18386a10af605945858abb039e2bfc6658ceb15ce2eb2342cbb70b3e1ee40b28edc8aff003481e86850396124c2bf8bb70722329433f87ec8aff249c2bf459f892614943e7814f205a377c568457f8396124c29287cf0afe2b4457d8bab02b230da0ebc22b001a089c111903d03ae167a3bcc23b0bbf08dc87c41d78c1a024c2828193073e177c0d18217076631bc0eb459f8456003481e8505073e072c11185df0a4a167a2efc00d0c8a177c25487cd1af515fe0e587a515d5047e115800d0446047c81e857f201a1f6c282800d0c8a00f484683bd00de31647318b0b1e6a0bc43bc457f8456003481e87dd0c1a088c807857e8fbb1f7414d86188fbb08ac11181cb0926249c846900f0cfe094470e81450f7332943f6411f8456003481e811f201a1ee43edc60d0faf064c3e8c1a320e51ee6115800d207a14141cf81cb023e40343228223007a3604260806f0056112458587cd084a167e3d28c39043230da08fc22b001a40f428287d10c1a191411582270afe047c2cf80230cd218b41ab80048e532ea45db87b917d61ca40ca8197033a30d4672816b19510036285800c8fa340f4342839f0396088c807903d0c8a08ac1ee8435096a089c111825105be03840778b0b0cfe0ecc260802b01e61f342ef8ad115f62eac61b815917562dbc3918c368f9f1494249821b154e33f23e6c2f51b6d1efe6e388a883af29cc0eb47bb803e34123dcc5251a062a9c5a5810f1ce228d23d7d0d50f5d1b4631486d08e532fac57c831502ba2ea439480f51f691e9e63f845b190d1e8e29285f115762b44685479f9e7e37cc149460390ca314462d860318551e0e4d289b31b0a26ea177c26305dd15ee18381650af51df61cb802b041e24b235ac3b7179913fe35a84fe8eeb068c76e43919d6e41a41ee83910a35026e3d787f302521f0404d8b350f451dae38c83b513191d8624784488b7b35d42de87e51f8909fe13f8ca68e9f15345ec474d82d22d2a39ec8150fc51cde32290330a9608ac80e86db070e27c20ffcbb71d4207fc6fa470b8c8a13f4807411f8c8a1c2c27e82131726047a399c645076e13041d18dcc8d4310a40b6845e81e308ac00486a11f1241e4126408d811a03c2395c6db00551c5e0c682928bdf0bcc2f7470d949e1d22381c049007a0942380c6450da318b431890c28d6f2edc1158e0f156a0ce405c8a148bbf12a42ef8f470c5e2edc19e8b2d1b851a9e1cf83b318a51a8617a80f70b01194645a859711a9193e1788f228c9b22dc0f889008c7f1a5415a4405880a288c502461f8eda00aa2f7c1f513f117a642b8c2e8bbf3d1c5ec80a71616168e0d7804a8b3f0ecc1a045959e8e10940b6458184562ad2022c045042515fe1268251044e15f616f8d8921a515e630a84488aef11cc30b456584ca) (ReplayFast.packedGroup 6 0x2f605e857f07c60d5402e840708120fec6428ae518fe0b0c5ea84cf0a4632042628b53031e1b9a291cae518fe32145ea84cf0aa203ac23084990cbe0832161c57f017a0d542038c85041a0b0c73640bd817a32146418537182e148c64381a90b4f03ac0e745a5990a14ae2988c828a47320c05e85311909013e075804f053e322c5fb8c7c824f2b9402e8e7a817b320c05e8c17024e14ac2918bd48a5715fc1fe8c7f08162b9429584d5190e149402e80f9035e05ac6e18749197231f2093c3551b6902f6641857f06aa0174075804708160ff45728c7f0316360c0938d8d190e03cc5ea84d5017a2aba2bfc57f06aa1ddc642457f86aa14122a8c05d088e11045a9855119010d562638c8506aa320c2b2c0eb0a6e14c460b83658e62321a1aac36501d6131c3618c8518fe15941f1839b19120d542ec8461093215fc22e80bf0536321c4c4859f8a66305a22ec5fd0b5a31fc07580c5055e0a646458cf508ba43922bfc4cf09962f5464381b31dcd0d562b2840915ca0d9407586c318fe131c6428c8106aa321c2bdc1af1dcd0d5602e84cb0a66154460b835516a515961b280eb0d86124c24a84671912197c2c68cf50a062a522a8c3ed098914a61f684cf098b392c38443c987d632221b2c0eb06ca305c2638c851b02111c1d2844115ca2d4c640802f079231fc2318af0879303ac1f6838508aa0c84299866d190e1b246c583c90cbe2a221b2c4410f0a131428d836482a3197c503405d80ba305c0d1815100ba3b7460b415180ba305c004824f1b1e00f4642852917aa05445cd8fab00ba305c6c78c8502a2062c5cd452981d601747188c1680bb03ac02e8ae50a522f540aa85508a53017457280eb0a522e6c0ad8551990a14fe205803d1a6e0904489452981ee388402e8ae5190e360426f405d80ba06dc0af8c8502b22e6c2ee85238012146607b822089bf14d4641410182022ef2197c199032e31f41978bd4885b14dc64140eb961610b46418c870a6a305c07280eb049d134e5db8bd489832b9463f849787de3222216c0e901de093a130c09302d210945ec86ff0b8e18b4317862704c210b465f829688d3094c7904453852e0a440478564866f0cdc3ea41bd837a386a216cd5b17ce146a215c42b1ece03e4101892c8857291c26f900708560e84216442b9ab603b4215442d8efa401c0b484328857356c1d3849a831321140c443dd8112436c888437b9c0e07bc1bd90c91d4d0f4612f8292872312141d4892a86533c8c133862f00090c462428d5a834305cc0d043058882124a17dc2fb106e2ee447c42fb99ba16dc42c409f813e2d9a159c7f508fa20aa14dc5171f750886263908483cb08840f2843c8517006c856422d80e63b1a102c3c5040a08ec1208cf518d232245ca8d0c840b2bfc2b88afc83fb00ac616893883b704a44208ba882db05b428d41c78a9a273c1338205014e061a09dc54d14ba381a09ac4cb09aa3032051c3e90001011625584ad095218c43168629200e072c260865f0fae35ac0b181cf1dba02d40518add026a10ac2e482b3075a125c0228328826b18a4255862d074a0ecc35388b3045a130a051c5f700461b640518296806f12ac314862d075622cc2568631014640ca019c033071200dc218842b1e4a11b482b861705160a6c6d3823f0f4a004a01bc65f006e1c3c1d5820c806f0e2401980370c2e2b6c09a846d085a16ec2b6865f02760eac0fe413b8ada012462183bb001215b40f7865f03b611643eb81c702760c120edc6170bc6197c4474135806600dc30b838908da10b42f185bb0ada41a45e0865f03b604d41d5850721a1071e4918a1d123104ee4818d731c0e248c73a8940826b00cc30b85bb0cbe005c4248fe4806f0e245e08135006e08cc0e385e320ea42043bf81730275071e216846d0ff900de09a83890b4a00da04dc20f03f600aa01bc2d9038e04d41c48311072200dc17d809b1eb10bee0978ef7071200cc04d905d085a1f7c32f8da705f5026e77b812f0012197c3088b41048208fc0e68ca50fbe026a1c8cef70ff50c4609a838906210d3607a86b28003000403141c7826a0e240e3831182e627c20e3c13503f20e2409a8f9b0c221d8c21680c1016e415432f8049046614645e08033005640940e380f901fe15ac1d582fb0fbe19f419c42fb848208fc652867f0fd504d616283890ada0c0c2a8865f05f60edc1508c93193a03fc09a89d306f60e040df884685f7197c1818a71041a287452541358c4e18bc7aa8ea0806f05bc4f840338e763c942308fff069a00cc01b82fb062232d407c8f250092117c2a6849102de1dc410390770de2002432284910756101c204816f01fe1dc41578fed192a04d2188d1010e7504d60eb820d0136007c09a42fb8a9a148c28c863283bf077c17d41db80923ecc7fb81fb08bd00de39d84611ffe00dc2a68f25009207e425881e0806f00cc248873b1e4a11847ff81db07f61cfc01b41db83b61e3465a908102de1bc2019c73b1e4a11847ff854d220612a40f0803303b61da418887870f190c46399850a80671cec2a68f2508c23ffc88184a903c200cc32281fd802e12a4285876903fa0c42019c73b071211842a68f251ffe440c25481e107b21cfc24a80ef01d200cc1c88648876b325c2668bd6872307e42f986590ed1078631981e1020a32d21a6c4612149)) (q (ReplayFast.packedGroup 6 0x2e6c02e80530cda19c43478bd1069a1be463e4053809e2b9406a80bd173600c402e8060809f005407582c2802b003c60b8015034a169a00acc7f001e305c0758bd5002a13541b2401580b2032c05e8b9b17aa03d40008c8118fe0e1422a8053001e305c03a80d7178e013c34886d70cf61c5420a850f0b5a03640bf818d16a600d403f80cd0106005463c827903a609544768c7681b3003c60b81a307c605dc00c8da4809f00046408c7f17aa032c06b838508aa0f3c05e8b9b01ea01740758aaf21ba321c63e8bf7009d035e05e8b9b01ea0004640838508aa017407586cb0d9e1b5c6d08415027a2abc86e8315190e31f45fb8e111fc501665ea8c7f0002320405e8b9b00ba2b9401880d7098201645e340d795ca032c5ea8c7f09aa321c24b800f182e06a405e8b9b006200046408c7f070a115402e80d719060354031866d0cee1b2436a86dd21321c5420a84830b9e143c7048c8a81af003c3c28c1680b31b3c3698da10cee016482d40cb97aa032c641843518fe03ac06b8b5301b22b942048f43190e067c0078c1701b22b946c78c85099e02f45cd80011902017482d86990da60f245e340d98002320402e80d90a52321206cc0011902017420385b7092e131206bc0cb1906003c60b818d0dcd032e21a80011902003c60b8021886e2d4c02186c0801f003c01084de814719e4209404f99ea3222010c0211b022b942ed8c88804300840d58355000232040078457017a2e6c02e80eb009a00c406880630cda1b2436a819b053203142338463191631fc1c28bc72132147c2ea84188043003c05e8b9b00ba2f546c08ae500620344031866d03fe1592007c0011902321c0078455089a31fc4738c82801f003c642802107c6321c75881268043013c645811518fa06640078c850002320403a80bd1736028c572803101a20c840be866f0ce60a7c152867b0d3e31e40108b530a6e0a3473b8c828147360406c4021833202f45cd805d0302028c5ed80d704f2008463c404f822a31f40cc800f190a321c0008c8100ea02f45cd805d0b9a0ab40278b53006a032c0c080a3032a05f44738c7f00a60e145948f11040a1a6c06b8c7882fb01340be4195809e2d4c051800f190a321c4738127879231fa027c00f190e03ac09383e3009e320c2328772824f045463e82ad0332003c6428001190201d405e8b9b024e2b94026803101a205f61b88320824f003c6428c8701d614dc6418465088e102424a4115990e06d407580d908ca303c63b800f190a000464088e718fe0e1464483eb17ee2fcc6458fe318f633d463c8f710c02407a06cc00f085a3212027cc8507c60f947588c7e801f321c075800f168631fc29f849715c9003e64380d9017a2e6c02e80eb0bba2b9401880d100c619bc33d800f08ca125421a84470afd003e02e80bd1736321c2ee8ae50062034403186770dba19b43388b4318fe320c0518b530086013c5ea8197035e003a027cc8701462d4c0218c8301b227ac5a18c7f0002320422a838500ba02f45cd85dd15ca00c406880630cda1b241e5863d0cee1b74338805309b601d40d9800f065e066463e80ff1eda0cd4731802b03a6129c331400f8002320422a83850d920f2c029807501d61ba414c804f018a31e42398c8b045a174c63b800f0905028e05e8b9b0302028a06cc3e3000232045a18c7f070a115402980bd1736017407584070816320c5728c8901b200c403181270cda1b241e58cf517ee31f40cc914d0b4631da04dc0eb0c0a17fc63c84511915025e2878432801f10d47d2400182fa02f45cd805d001e2d4c2dd8c7f012e320c05180cf0302305c6c78ae51bb6000433685bd17aa07fc1e6409786ee05f2007c38902fa02f45cd805d01d61114021809702fe06545728031001e0f8c2038c8301aa018c337868b01360f0425a84d30229026e07584451f660e5c005809b02fa003c1f18407190606542dd8c7f15ca035409386eb089e322402180eb088a025c2368169191633d443985ff0b5a175a04dc0eb088a3ecc1cb800b0086025c0b49000801f03ac222800f1906118424a400f81d611147d98043012e0e241dd86bd0abe12d405e8b9b032a2b94018817f02fa16ec63f827900ba0fa406a80630cde1a2c333811501e6003c04d81f318b90656075853f02fb06545a9817d190e11ac28b900082fb16940ca8b530dce03ac0ca8b5302fa321c642818d0b3d05f62218517035e0a6c12c8027003a15640be80991c123c9a0cac195182e06c42ef43cd8de6321a0cac40f079a06542ef43cd817a15446428c830de614d20d8c5331909065657280c9190a3204295851d190a02f45cd8ae50062017407584610882125424c83e300c619b4364868f0dea2f542ec86c318fe1e9c64484cb08ba0f340ca81b119ea1a0c63e85bf0549176e1f78565a13631fa29ac531190d028e64180a30aca3212051cc83019e02f45cd803500ba177457280a319023e147c540a38bba2b9464180cf017a01dc02e85bb18fe376c051866d0a6a16ec63f84db0bb614ea29acc830a6a177e5e08c8689a703d426945dd81d614fa2edc05d0a6a07fc60b8bd50b7b03fc5de45bb87fa366a1bbc44106ed16de0758ea91e863b5a1bbc46101d60dda2bfc74116a515461c4803d08121c12291c50f1afd035e06b8e4c858700f416143559b022b92161c3ff00dd) (ReplayFast.packedGroup 6 0x354088841b035e149a132c2db21c109862a690f104ce3ad448b8f5284b70a3c20141fb8d6a07ec177425980122462038c071195d095e0388dce84ab329441642198a9625f446f854b0c8e0f4c2c286db141907160e5814282ef039c774411b83fe31ba08bca55022e27b40e283ab04aa270c08d8967001224a4292825704b223344098137069e0c6c2748875132a0eb47b6887b181630340bb821884b3045c4f681c5075629d40048929023641944b34257900e197c53e41c5902628d400481c51251095600489290236259c4038a7d022e27b428087e08237201c53e811713da095408d8a34822f096453e82571ace045c4b342599026270c32f8a7b04ae070c7394257902613ac52a425584aa002449442559026071680d8a5481eb09f41408c5e80fb01c40cb80f517161b3434886930cf61a7403e82c70389089e6bf9062843b37b46518a94809f071c0f782ff05c20ec4027840083a30cfc15e833c80e301c403ac50303a2194a038c0711e361d1a038c71b00e21e52039d069019501c6038865f0f1e1c74142874680e301c403a825880e301d412b8255043a058c484825504ae01c4039822706ae3fa45af8b571dba196c5a2853316b9089e2ab816704ae0954113892b0092011c05d8f56844f110410ec42b089218ec12d407584aa10ac12b816504b601d40388073084a09842248b5b0576119c41a821d04ca0314585822684b701d403987811e2e1e2a12ac65f04a909663bd807500e614547a0873884af197c049825580ea01c43c7843b0eb508e6133885b14fe171a116c62d095a12a42558213061e1434015422788a60a0c22f40cf90be06fc4d540a3870e1862040c0cf086e028c040421f9b1e01bc06e8192842f387c14b42138052156c13285c513de1722107ce070f85074e58e82d503a508166608cdf06f230c20ffc557004507ce31c8a7083db139427487ec83a72b3c0af8bd2836b0efc021829683671f0c6d587ca8363249c37741ab95962c6c26a8b0c8233164c2cb8a0681f7009408c80fb0471068629e81b7032601dc21f419b80920d020ccc3490012065608d800c831f1d9c7a3417d83de358a0bdc4730ecd018e31b806282f300943b6417783ea07b209eca33127904b62a6825a824f156416b4115948e2492016c95513ea00b408a406593d63cdc504402d824e0bc4322903d005a3c942738504805b0d2439b865f027a05e40968279027a15b432f83490e6e2aec2f8903d09b60bf40168a1b085604a4096813d0cbe0d2481e84db0e6e2aec2f8856d04f200b450d842b05fa05ea016cc93125a00b40218047007a124c5b88aff1a0201946a187f8825b04f432f83490e6e2aec2f882fd004605e40bb812d02f70bec5d641798f2e05de0b987a2827b197c1a48a070c8a080c335835d134e3e4c45b4127824e045209dc719069219142a68a471e4a01fc39b82ed048e0e243954127a07a136c1a48127140e269c39b89fd02761fb40e18a970762276209dc98305ca1c644f3813b140615244c383011c0e095c42e810903de22dc5cc82e918c1049e32f811586062822075c7190406278416c8c6121661eca057c54d015e32d411390f081c30da432740d986921cda06bc2d307a1013e02781c6819b13dc19284e0817b227c10f88ae80cb032470c80648107020c44f40ad815a140441640ad94c620c204dd07f0c31025668f8bf916122de468b85291a5102462548f4c810f0da43ef407f809215b2031c63d14e1014e0318053073e0ec41d280ad02d6002456680bd035e05ea029c06302d6014c2128087012239dc47740538cbe002406b8171019a014c00d83a9008611242bc8477091e0e4c38f82290d1218c403f851d0135014e06680d702e20024031816b02e604b43b5865f01d6112438386a301be038405a80b70c2e400c464805301b200a417b822518861bec21e8095062a0aac1928f0f041a127c0eb90490a0612dc40140d980c6035c0b580eb0e0e05cc05b80d881d705cc3b5848b090e0efc01480d98ece0c1a066c0d700c605cc3b5816b093a036410980eb091610bc066830681d7112438386a301c2092a06cc49d0036012401e8b5481af002405e40d58d720442048c425012205c4224826b091d03360b8806302d605ea065ccf51561025605e806302d6025438340bd817a044204ac06302d6256c848809516162f0a05ec42508421ae2043c42501222dfc0b8826d0c1e021c157409b9e8e435a048c425063e171c0d081710bce0abc247889a8107085c4b5407f977e14e2031c0630ece0b640318473090e185a031c06302e6146c257807f0122187a03fc171089215e41e8848e80c705e4004811080c3097c1c8405d8c363b9a02cc4090be5014e351824f09720942027c54d015e07ec10790f1085200aa01fc03f01f2063c092404d88d22472010c08f052500561958b371a65003e85b8ce880030004640800f182e005402683fb1906013c21a8020809f01740278ae5009a0f8c05e8b9b006200541fd8c8301aa018c33b86dd000232042268c8900a632140078c17090614c464381a90135014e02683fd0029013600a838707b222ac4938bb7002a11bc643909b1906112c2b78bd5009a013c57280d519160004640807518ee3f8c1538ffd0dbe1782026c01508de321c5ea819f009e2b9406a8c8b009a00046408075017a)))) (q (q (q (ReplayFast.packedGroup 6 0xa7e03a8940853b01d444f429b80ea25d2147c07510a90a3603a888c850f01d4449428580ea2a62141c075107d09de03a887084df165c016422786ae389a0b4c169022d0866254811683ab0e7c0ea40ab856e099c070805d068e02ac20f85e5090e11d2107c2f104ce0384431871f0bca1ed2030c16302ce024c7f4821700c108261a388568407146c08b41fb86ba0ebc45341898376042c0c441df82d6045a0eac3b318dd071617881fb11ed063e49f882b14de05be80d8a4882db398c30c404d9c0e07bc026415d80ea26ea09dc36f0162264c458851f194503fe16081c48107020c0f885611932231a05cce17124102a64a082e51341029e1608db3039630da048c5c10f89021e2ba8c1a80e7276c4dd405d8c9e099c0708bf71c01012e3628463125d00ce2858c52803f07e410182092172178c6328c591b3605cc113400f822e01cc025800f0a9a01742e1801f0066198200fcf250a9a01742e281dd0b86109c15c854d00fe29cc3b3801e80bb153403f805d0e3212c404385e51dd2007c05c4087a1d205b202ec05d073a012c2a6807f1e4a021c01985e71d6a077464e8a4704dd021e02e839d001e153403f8f250e3221242588c9d048e37ac15f80870c920782043cbb70671017638c805d0a9a01fc3ac80a70ecd017602580910a9a017428d8f2503c2003c324804b004a024402e851b0a9a01fc00f8f2503c2021c07f81d50671021e2a6878d0666212401982ec80bb1534340802d00963c94043823700ba19fa043c54d00fe02a40438f650d2a405a043c0a700963ba401980868153291c02580250a9a17142e180a91b6200ca054c54d00fe1a0401684930cfe2c2c03740a7884e0a1a043cf491d6a18840b78b0b055d012e2a6807f1e4a0e84212874f014e0aec0ee84b100563d1c0b7817308e6012c2cc829d0cc901ce08b807315823c940548087074627c40b98c65001e1982054c54d00fe3c941d0842504ee1c6464e40878a9a02447a98f490a3606bc58585ec80e7045c2a6807f1e4a0e7410c87191092236c03980870b1a433411481731f31021e00785e30cc101ce258800903de0ff41ff80871dc230044d181df02ba01ca043c4b1219a021c05489a31739021e866824f02e63e6a01cccf3026a3422007c039001e153403f871900123c940f7839d193a01ce10787ca801f153403f87190962291c32f8f2500720e7464e800f048e190c0f0400f8a9a01fc38c84b100720e7464e865f02760dbc7b6800f148e05b4141906914ce37ac458907721161e3466f8be31bfa133c66440398a9a01fc38c84b1148e197c01680870b2a05b4340849318b219fc03780b502e637aa007c54d00fe1c64258865f001e01cc04385950071021e2a6807f0e3212c432f86431b2236b40168f25031e040c7878493105101ce3ec800f0e3200242a6807f0756236c4da8073020a021a039c8f12036299a01cc16d139200e44d4400f8cbe153403f8719096215bc0b6856f20d20a0c21384290a9a01fc38c84b1148e197c03990e90bf2327415f813b1972003a141c4270852153432f807f0e3212c42b78595148e0a0c83480730d2a07ac8748d870bf2188404c8c9d017e0afc09d81490002003c6fe88a115460482039c56f0a9a01cc2e2878d20de2e72141c56f0cbe153403f8f25005a1a04249867f00de08dc34a8072832b0d240ca42818b3600b2135c4fb0059097e4e7801684b7150c2b141c7837e3a5c1f8853c8383193c187836b10f90546004893081b7036c0e085408233245430f40658ae2299a016c25f02a2046418a8065005a157c0cc41518012071c4804119934e002403281511202255417182ff1202096c42e826b023227d44aa8ba50c9909ae480825b10ba04644fa895505c6276423e82ff1f9a07bc3268109219609ac4c141c7838e1fb2135c1a102d62b4208cc95505c6046480c903284b7096c4aa411993fa1fb408c828112aa002448082e3134e09ac50180650cbe281c2a482ff04a607bc5348e1285030c540048901050200b2135c26b13ea0a06032865f1fb6281a135ca47023309ac08c855f00122404792888b005909ae03281190cbe281c4d388b7059209ac00489551202096c42e8023218a260a135c55f062a00240168900823327d4032825f023222da12fc009120104661bf865f0231096e7e787ec838f29e44f341158112023c32783691622059c39a40af872e002408a80af038d01ce0398f48836b419c0da421d89962db2058c09f14ce096c058420d961e2ffc0a98c4c830b069c45f40eb802e03aa08ac01713c20b641018df10689021e2a586431649005e0438017035e2b044f082d90406097c14b81150aee061208ac4651ac61b9a043c62f1091005e00b8848803f05cc1834017803e045400f80170cbe1d4c16c82030762014c13582650a160a5c64a86e7002a140c3c18ded19b1007e2a78397059e31ba00bc08701ce030405b862d0222197c28d821d041a005c0e6850b0e1e0a0400f87a0850337b46d98c54841b11c4316851b01ce152c1818a951bda0eac10685071a0634f46a98323135d08760888087043a118c4fd421d8cbe11d42448487002e1d4a043c62f0a96189c3168111072e0f5c3c4865f0a36021c6048617043a0da4071856b052d08763ef821c810f0f5c059836b010e0876344821c84d70ec45df40d580a6) (ReplayFast.packedGroup 6 0x2240118086811316343098392810f00cc07081f321720a141678009042a021a019c0f70012038407f8215045208ac11281510c5618d4019838921720a141a28271087a021e09680750a8e021c389808882a3038407f822501ee426c019860f071a162207fd09b145a038207bc0e1080e0eb41fd80f710f6089451640f787560e940a880e1075a0fec590800900ea12241cd8407081211dc0fa813305d21764108873f044a00ac07b80ff065507d602a90b9050a05e62a3856713fe014a0a8c40901c20b640a8824b04a208ac160415181c20eb41fd8b21075601d41cd8407081207bc42b81f510f604cc07b832b03963e540a1828504220b0208cc3c305da0a1c7b5828281c305440708199055103860048151053e0c8c16380e1025a0b5403a8407075a151408c87130591046643d800902f20bbc1b240e182a20b1c004829f06460c9414680eb05aa01d41d6839b0912124407082ad10f23ee416482bd00820462070c009053e0b1c07082ff866a0af2075c28d001211dc1d880eb057e3dac16440e1853e09bc244849101c221e416440e181c2033a177c87b0bde0d12075ca4701d50ba63b3820282a3197c0a841fb92b6039c24d415182a211dc4e88a6f105613a479d41998756336a0a8c151033207ec2c9903d12e107ee0cc815103f60eac81e896c83f706640a885fd0502124c1d8903d12d106660a885fd0a020a040e08493076206644b441518bfa054414081c109260ec45414151862a17f41d28407075a0eac1cd813f0ffe0dd40a88593143e002449a82e903f622c41a9899a85d32a3c3768fcd08220424144c219099107ee4e585fd09860ca444288d703e20a220a8c151138e0e942fe87ff062a04fc1ba8937114e206c7e7887f18a607ec0ff42db840e04dc5fe823315950b5e4e88a6f133e25dc1af809e85ab0c8c137807485a7098467f41a9835214ba153c46100a90a9628f82b880cf0f8c033406987c601a2150c3e3061d0a761f183ca84ff0f8c169402d87f200b213ec3e7005909ee240802c84cb0f94016426187d200b2123c3ed005908d61fa802c84670fbc016422387e200b210ec3eb0059084e23f802c841f0fcc016420d87ee00b2103c4eb005907961e3802c8383168401641b18a1e12ca0c3c50f0861045e20e811682e7109408b416582ca045a0b8c171022d05ae214811682bb05cc08b4081889a020207dc17301f504560f18114815f197c057413588c2160a096c65f0541045611181e4821b410412340f5821a0caa02ec05d01ea2d6413d8b6481eb03d413f40df80120a7a066c0411ac102f606680df017a300a06fc5710269033610e8c03099a350205ec3b5099a15cc69f40ab836200b2050c2e505c60a92044c2a705ca0a7405e8318810f0b5416b8287163e0ba202ecc5f169e09f4631405385da07c417740518012034a020c0530082002406782c680830d5c840832302ba0dac0208add063a0b6c604823300ba081c15785590b8e0284213831f194501061ab80530156057408a818701be010458580511e6a05cc214861e80a3014c1ab80ab02ba045406f8b0b016e061c0208ab705e20dac840832301120d74109831f00a207046d782550c4e08d43c482551b2a04b40568325041a021c066415d86ae014c05580e712b613e406f816b1ffe08e206fcff7030d02ae8408323074a037c016815d015607bc05787f700e9037e16d8f7280a70d5c0298ccc811b11ec016405380a60d5c046826121020c8c03a854501bd02360f78009050a005c046411185fe0a7a046cf9500e9014e004835700a63fa430a811080a7014c142801700ea151c04680df83de159a046c3571999014e029808909160b640468617041e29fa029c02d00a6037c08b415d84ca02ac18940df86ba13d4698408985b202240d38ca881130dc403a81a701122b74149828504a6151c0e780ed02b9022606f81a70112073a06fc1a7039a03b406f437186e2072c12fc7a904bd0dc60d386bb1d06185a06fc0df05262b741298009050a005c03a854702bb1d7c2da4111902e03546ad40cf81d60a1403a834501a609dc2a38111005a057427280ce84ef1474566831e8223034c19f827702210cfe26d8889015909de25484ed073605cc30f41c7850a03ac03a8f7f1f2905760ae8277038e158a088c31f0572045c19f8284819f14ec2d980ce81a703ac1428075068a014c292811101a61b9c7ca81ef05b2151c30b8d490521034e2bc80d2868b0d14049837100a614940888579042e07521b8c34506d30af4026829e86cb1a5c14f837b05790d5615c82851faa077a1a2c29f068a02a415e82ff03de0b642348290868f070c1954345850a0ae40b58117063e0cfe2528511057d03ae15080ea866b1d54195433383760caa03ac075151902e603a80b8815301d4054408380ea020a197c0751b25029e03a80a680e701d4039425580ea0952195c075105907ce03a81f2819f01d406740bd80ea02f2192c0751b650c8e03a8a94861301d4184432180ea101218fc0751bd90c3e03a85a8860f01d43c8430380ea29b217dc07512ad0bbe03a88b885db01d448542e980ea23ca16bc07511d10b5603a88e285a701d42d542c980ea2372163c07513a50b0e03a8a9a857f01d451342bd80ea268215cc07514e10ab603a8978855701d452542a780ea2292152c075128d)) (q (ReplayFast.packedGroup 6 0x40c03dc28d05920afc03d8f19058d029e16480a700e9041e85c840f20a1040e0838103059201d42c380de820f01cc1d2821d04fa1a1a082c009053e0b0c87e81ef0785040e00b82bd00120a7c0818335051d040e1e2801702060c8c004829f00e60e94082835d0d2e0ae4146822b1b2e0cac098810b0376081c0b0410580120dec14f410380e60e9418440ff819e42f43b340f59dca33f2069c76702e6033e10c8202815f0ae415f832f010e13a42a040ad843203fa052c17302ca121439080c4810b02fc6e0408182e61122039c2ab091a0ae202ec1070361013e0278daa805b0794140802c80a3070465e404f8212086414484db015a0c8421c840f1712080a025c04b09250106020823304fa2bda020c2d315f90086317862b0b1611c457640178cc2014400b8075009e0a142a38041004209e414682c7064a017410c80cf05d62e7c052825304c6057401585b91c5a3c641c1840f006a02047ee820280bb0aac163802100ba0a32028c02100a20a3416382ab00bb03d471640518cc20174027805080bb1984020805d05e20d6c129804f050a2b1c15f405d8012008414f805d053e005c03a804f050a151c33080d300e6033c4de405d80ba0412027c661008200841338cf91e460be4042804f0166082416c8724809f33e42f282af1812013c56e408584ce1844148404f84ce0d6c17c885b01660214851816b1345005e06f82fd020612d402780af0082193c00b410380420a3448782aa809f0aac004829f009e0b0c1428021051a0b1c17e810305e20714191854904a60d6c1ae833306f9040e14f8021051a040c7e5832a820b3f34156405d80ba0aaa081c2e3055903fe07c84f1023a04ba07bc02505ee077443190a281d7229c1738d191a4a099469540d78f861f2c65c8e0c81ab3e5414240cd9f8e01d205cc30102120684264833f0119029e0f880de8113002404440a1804a00a42ad80a0811301d40448765053d0286015826d18ae17242368054811300841644073894a264464c82fa8043022403a802100e60afc3308041056e0a142a381df01420a7c5cf82531f7d028614282fd068a0282010c0a7050a008406680411e4633e417085e50bce058c0be81108043022403982bf0586021c154826702ce181c2d885cd058a00845c6407380e61982053c323011201d405382bf00e608bc16140a78b5a0d52050c2ab09460a94288408984be1982043c47d0585020e3ce8dbb0fa501ce049865f0082035c1ac81ff00e6059c105892b02c6123a039c65f00820d6406a809301ae058c3b0405d853e044c1464037806e312c628823315b100de01b826104fa2b7a01bcad7046a313a00fcbe9029a30ca00ec0370a96190c31983a3020a283200cc019003a197c0cc401d803200cc00e8ae90329007600c8033003a01cc07086431b02426c02e80c3016e030423390051f0e23243588133211a059c21a8447090e073c33a8f6705be007a02ec0190066007403980e1010623243588133211a111c32f8cd50325007e0a4813301e6059c1b6859d096a066c02e88a1003e021c04488ad113a228c18d88c48113070430087bf188d021e3d681c10f55020e00c801d00e60384321858f03ce197c041405d954208cc02e4083810e020c319408787360e7c2494083820a00aa039c0e10032190c5e6909b0e5d00ce00e80e100660fec590803300320384099801d07f6190c32f83a50736020c2a9807281070cc485540738ffe2bd47c380f9119100ce84d8019006635b4426801d00e6428c01280f91b2a3604029865b186208cc56940738066213439683051dce080a029c74b03820cda019c65f0031007e08f8b6318461c8c5d0401d80320eb41d9865f0925006600e8019003e124c1d98441033201d40e080e108ee426c1818b2103da0ba46028302803f0fec1d680e116420ae400c801d074a3eb41fd839b075a101c20480e1003e00cc2ec82e880670e9460c82030ed20e5411282c1049d007e1d28a59027e11dc297801f050a0e541d2813f0a3e0cac0a484e9181613640d5401f874a27fc15f401d81c2118c233858d0456118c0608019033201d41958d81003a131c354801f03820a6c16d8302803f0e6c060801d0d52131c0238d8101c2118c233858d044a314c043401d9b020cac070846308ce1634060801d003e0eb40a481d71b4e089443d401f8032038424982250766365200ec4070a15006607b803300e6007c00c803d008e007405b80c102960cac28581c903ad007600f83b700ea0ecc00e803301ee038430d84951dce2614004847703ea0864101840f023210e4029401f810600cc07b861b003e02248468174811300cc075401f810603dc30d8ee701c2426c59080330dce002423b808900ea40cc00f827700e600cc05340898012157c8468e9f18b242e41018285038e05e2041c073001203841d88441090e01d485c82850a8e426c59087670406159c04480d305721294041829e811307cc05c80a10c4a129415c40878656072c1608143098e0952039c0e1042203dc01982cb010e02241cf8c2d090e1764115864721361d9c482858d040623242f5848f02820d0c1ae832506560df403940898456191c84d810315da423455440878456426c044403381ee0384019801d07660b3c0968087045603fa096c5d9054e077c632408780660b3c07090b92136) (ReplayFast.packedGroup 6 0x47405b80ab01c600a475283db023602cc0128145024e43fc18280e101a20132093c0ab00520094093811913e2038479281350099049e014801b00d230b459e8342823f221c4ac411d816e00a41ec8112809f013c08e8b0f04ca2c6a08ec20f04c234f208dc0ed01ca02dc01483d9022602aa08cc1f9085d044e033872e822326f44b1880d13ee263a080cd45221103d60e189bc81e3352c0aa8c06802f1b6400b4045808a005a06cc0d9002d034681e801681932e5c00b40c7a0de005a05ccd91002d02a632b801680f3195400b40698c8a005a033c643002d01062808016806b197400b40318cb6005a013c0db10cd007e1d7811a802318641444007802e004400f80270062001a013c02700f1001e0038cb9153900c6205903c8023007c0138009000e1f0c57b8035062a004467e8041006230cc0688bb703be01a45f487cb0cda0b94347834d060100c6008801f004e00bc67e804102d200d418a8af7000e2ef45f4807d174e00c41a68dd900cd01f60048220802300447328c328023005c00f8085006a197c18a8027005e140457b8cff000e002406880690cda1b24347807d01e239e47118f5d1d762fa46808ced032e04e400882a280fb0c545d38bb717622fa201ac027000e00d40bb8ce3197201e60ef8040806b007c01a8ced004e00bc57b8007001233f402081690442051c5d38be90062067c26a8de900cd01060e587a5186500d600f802707fa00be00b8d910cba1034168862920d2080a00fc01f19f600bc676821d19fd00be49380171b22007e282802f003e33b47ce8ba7000e0104806803d220a363c6978b6b018e2c2c6198cc3006a060467e845b10462edc0f2807d17d100be00b8f9d0cbe33fc013801d017233b4020900d1b1e1f5c0298c32804f001c54880f4803f366c0038eb7061a33f2003c02f1866001c00f8077029d001e0178c33034a007c57b8007028a009c80383d900f100be004801f15ee057c0ac8727005e33ea003c01f15ee001c05480c917d2055c1fe8cfa8193005c84590071cd2396c3228f2902021e22054c01f18662edc39340078012007c57b840d000e30cc0ac8727005f14645d34007802e33b467f80070ae234042b7865f03d5001e00b801f081a14040648ced19fe2bdc017855f05421b8437286c90cee044414e8007015221a45b580d1031a30ca088c017003e103428080c9005e0e9c676845b08aa33f48538cf68193002400f8af7039604a46198159174d00be00f840d00122bdc0178be90a322e9c0ac8c33200e422c7338e69177a396c67e81691e5237ba017c01702fe007c206850100122bdc0988153029e30cc0c88e7910722dac21a80c9005e3b44054401f8222102c08887d1176e007c7ce8ba68223005c3e88c3319f605540ad8be9174e40f4736410b84262892083c9a304c60d6a05cceb1017104160e1821304d61502081c2130a8103fe066893f124623d43e180ff074a243423e84e9193503fe49187c3040e033449f82130d0d037e07280aa81b7036c4af8a31100a0d3c12c40db936a06fc00b8349001204a40e58841172103561a480168113097404440cd8cbe005a057c1f111a60f5444e405d80ba077a054c0c910d1029e570827e803b007400b409583821cf203cc04100f233ca044c00903960cdc0948b90810f2fc468584cd1a0d01ee68385331a1501e611a8cec80ef062c0e540758be2049c8b4407389d2147c62a406383da33ba027cd391a96091c58b404d83a632e404a4017858e013c0268017057e0ae414681ed011a326a00bc0730756005a026c073009a005c0b485fb0ada01cc00b83a3009a05a44f88016809f005c1d88072809b0ae415284a50a25005e026807305720afc03a832500c6021c16180891ad20b2400b8009057a02bc027829e80c701cc03d82c9002e0af403a828d0572013415f8e1704320b1c31182c5064a0df41b08363060e029c0318f1900ee01e40c1810902660a2430b84db07fa085c14985410396368c4178c4880f709e403a804d00f502260858075858e022415e8075009a0afc15c830701520d8c1b080cd07020cac2748f3b01b62a5c23c80df0eca095a066c347058d02a61958dbd058d029e163804d00ea029c15c82bf03da0234004829f0a820c9404480a90579029e08180cd011203fc16a80750382013415f82c9014e0b0c146810701a90336066810381fe0b5403a81c1002e041434b40ff81fe0a9403180750ac60ae40f684d681ff01d407f8017014e15a207fc07501fe040c0888c1106450446031821121721a5c1b78d9b1a2d03fe026807500e60c8415f8c111fea10e41918285081e03fa081c0751fea0a1205ccd9b019d02a61e1837b014d0136004804d002e02a414f404d81be0134163828d1b7601cc15c83a503da013419282bd051a0c1c16380a904f219842fe836306c214ec3118c9b0a4209ec12b40a980ea1d94164404d81be022417e8075057a02a402688830591018e081808901be044403182fd06d1018e081808900c61a5c08983530559018e15c80730206044406f82fd0cc20d14108811100e6040c06f82fd068a0b1c039832300c601d42a28111020608b406f811305ca0afc26880b88227040c04482bc8223040c04480cd857a0b2406680de8207040c00b8009053e0bfc146410b858e0024146832b03761a340c4813c8207))) (q (q (ReplayFast.packedGroup 6 0xe402c8d0280732a4401c86fd040501665f68cf1099e204201cc3fb10462a4410184610882030c7d6829300b1004602b8001000e102400884b5019a034400980b9001202fc059813f0be60b7c25e8f6d0286076c3e18039121e1e6201cc4dd002300040038011017203340358d0500ea00e4032407581c228c2035c0570002001c00980b9019a01ac51883a501c2306461c85331a1101ae00080070026004405c80cd007201ac52080630af63422035c5331872019652080639492164c51d403980ae00d431480d10002001c00880cd074a04cc276813f18321abc35480190071015e06880570172272c02b89bd03ca00040038057137a02e4858806280af015c4ad8001000e039c06440578002001c05c90b10026015c1028cc9043a25ca02bc001000e3604000800701de019400980110172033401a8629109a06e402b8149028602545488d0880cb02e449380cd01722a4c53781ed03ca33ba017c0ff1079000606680d108ee00bc032806b002602e400a89bf01ce3a5403a80010ae601ec61d407586de04542e8406b81a211dc0bb802f002617d2032c02f019a034405c8a931eda01940bb80bd19d217fc6754065819a02e404e80d11526299c0178065010e01d4045809e80cb004c05c80cd00ca17fc090406588ee207c2ff8014805f004c05c802f1dca01946f78d030a6e30da032c02f1dca034423b80130022019403588a70b260052035c09d06ba00d431580d1017203340354065805e0d7404e80350c56034405c80cd00ca01ae1ad8d5d00d60ffc747824f1f42349a035c0d10172357423b8011019a0024829840d00da030c06585f1057608e425d82df049101967728a6f1972147c2748d02805f0d7404e80350c5618a406884770172033401783ff00ca080c7b6806b0162030c1ad82d68187357437b80ca816300d4314820308ee00bc036835d0c5603440098011002a11f430285931432229c08b835b02e2304c663406b81a211dc04e80350c5200bc1ff80651eda080c1c4806d00d60d7431580cd002602e453388b1002a2a4c1ad81df02ba18140de8c590ede09a408382de80cb033405c80bd00ca33bc68280b11a0d01960689093019a02e405e8013018614dc6188c3b1792133c03240c38a6e30e205ec0851eb9027605c8927013a088c1328cf2813b02e44938cef04fa341204cc4ad095617a4011408d92b638e2009d08b200e004c03fc0ed1311004e05c801300ab02ac0729104802702e401a8629200e399c03f80d11cd203340f5805500261aac04683ff0275023611b823b136d01fe803908b0406068c63990730d5602aa038cd9b1d6e080a02bc84d1dce126c230820280ab034401a862b0026015405c835b034635748398fa080ab256c0738c15030a1c5c64a4013a00e02e484580d1019a36242f980e51311004601a86270e3201fc02a8057073a004463781ca8023034401a8057019a02e43138849074e016400383ab00fe002400880750c7e1a542068099067602243d28b2e8023034402b80cd017200d43138849074e016400383ab0e3218ac02a868900fe15b4004801112b6039c19680991d1e421c0658089037a1ab2008c0d1006a18ac02a8057019a02e43138849074e01647b68719183e03cc3448001073a0eac03f856d00120b741ad809d011205740ed801120d2061c06581bd002500460038f490c3a09c46ab8b310532218459c8bdd0d5a2c8c0aa819d0021015e38c80b901a200d431580550d1203340388f6d017a023442681af0346015a05ec0d1006a18ac02a80b90e321a243138849019a18fc34a8912811b02e401a80550c4e01fc4248719019a023404b8d6d01be073204bc023064e31ba046c0d1006a18ac02a871901721a243138849019a023405b8d271225023606880350c5601540388f6d0e3202e434486271092033429680570b96254424d4057924e00d4313856d000e02ac120805704fa005202bc205137a07b46a080571a7e325c2b9897080e302e406680d103f602ac4ad910480b31ffc305805880ab03441b780b9019a01541d583b1124e06640038071011a047a02ac0350c4e212438c80d10172033402a85f104ea025c05e8993091a442205ec36f001200d4313856d03de33ac6558ce10b5e24ec7038e3b1285025e06680b900aa17c4068836f20d21764003809719be33a467580b18bfe15c45494097932622c488484dd1a0e33bc2b88d0480ab03441b780350c4e21242b6871901720334007810d1bd60e2483485230186015400383a700e204040fb8cee80e3337c1328ce4809b0dbc04b401b809a006c1078265160101365818d11048e3482014c8e111e9006e58282611a25004618b8070800b00140268029023212fa002c009000a0a241458005009a03a408d80d1005202dc1ec8113016602d429685f912b6077c067801b0022034c07589bf116209bc00a4097816222c44c980bd1945006e014802513e23c9446840058e323a7c05b804d01d202cc297802907b2037405a80250892025c0028243028a044c068823d069617e409d4005816e00a402680e91d3e0374224809707b2006c0128735016e02cc29780b5017200d42fc800500d2108c0f1814b0275013638c811d009a02dc05990ff1d3e02ac07780e3088214b4067821701a200a400d89a3016602d4012843d214609b4139404d819a) (ReplayFast.packedGroup 6 0x323c6908d2918d6333c689857521c61814053402d80ee03341d6839b000e00b40f58289200e072c1d280cd09de00c40d381a5003e06a400380030d56000409d4031819a0e942779073081900b61cd8007200e0f82000c23d0001009e054800080430914000401384860002008c0310001003e28f804e8017019c77a4007800200c403381cb200e422c00380cd00161d0c03b84c9008a12ac047809318a608b4112909e8017001c56080090022000c046800b001e39e460e400fa116401c0e5800700060234008800b001e0f744c4400f80022b041218201135a0ee2005cac12116072c03380931ab60e2400580bb1eae3fa40da81a300c22a7c33a81e080170024023800f00162472008d007211601fa005ce7900ce002c095400f8002019c11f820110ae3fa4005c01f0cea2942003c00b039601dc003400d89d2248a005c0cd036e002c4da8a490d1a2302005c0031cd20024066908b1b1206dc005800d0f621a34415400d801a003c3de8922801f13cc80d8137127e2f8444a400d91ca406c4b2400b80121f6447a901b1379001e264818d0089000e06a80018002000c066801104563ca4126805f176e0ce42c08e0f05ea285457680211d4a3e6c15a8ec1071e215a000c0010816000c008800901b20032001cbb700220004009840b019a01040078003071607641ae8007035a017427f40078012072c044805b1fb6020a001c0110026000420583fd080e0334020800f001200b4003908b010a000c01382e105e60bd41788221194a1f0c00580890b26105c180400b859a064c0058202804f004403481d0800f00b400880010026102c020800f0abe01a40198027000e0e2401a83a9185a0cf40fe816706e500d61e0910b008602ec1284027802600042058041019a003c00481cb0112016c01a4007806600b400880010026102c03480cd001e157c0139007194a064c021800706220d042be8250800f00040098407000e033415940278002004c0208011080e01a4066800f0abe14b406282030e423984166802705e2031c33481e71cc615741138ae280670004009804100121162016c01100d200b417a81ad067900b600880690026000420584fd017e0304059807d005a0944024802b073200ca016c001002601040088069019a102c27e807d001e0024016800b0176072c0448ca5006b3f6c411402d8166004c06680bf05be000420580c10bf20ff420380410ece080c0168d5b006726240008407000e102c0668ca5056500b60038009039602246528003152217fc6854027802201a477582f101663a943a44013801e157c013400f8002003c28280130059003e01980cd001e20ac0668001008200240b7893e801f00cc00780010082015c402400f805a00cc0668009006a23d449a81c3001e17c449d85cf1876072c7328d0b0e9a236a007c0090002010448c84db0b22003a01ac0010082033480d80350002010426d83a7001e35945054035936a070c00084db0be21f2468685410c0a384a019c00109b600244088923006628445184033937a20440668a6f00020104082402d8002136c0048027008200b44048a291422246a016c001004e0104004881b1476406c49840278022002400640119eda0044013802d0ad60e744f8800100f236e2016c0010a0a0044009c0cd0025009e0089033005a1c641a880271a6900b6008903300021c6418540138762004a013c231016a4412008c0350066009c008802d038601640f2805112da09bc61c803919e5016601a80cd004e00b40e1800109b6040c537402d902200d4019800109b6033441582130059015e26d8a1c80a3079409b8be5179200e680383de806b00cc00480350f86248c49888e5026e2fbc2c980cd127d00d60008041006600d4402881b0f8e204425083d4806b000402080390002010401a901b12bd00d60008041006604dc80d8bef019a018a019c0330022208a019c027002225c453381c3001224d409b831b069e2f244cd88851cca2fb428f81de804f26f43ec894f0022002409b8001139623d43db901b136a010410c81e500e22f92008c001001200440208027006a00cc47a40358012009c01a80010022010401c805112be406c47240518386000402081371792422c0e58e65200e02345f68be30a3e0294028901b22122e9401140518012077c0144039801228c449187bd12c9009e01a8011007211dc00480010f86010406687c71022201440d864109423d8c2848841104e385c2a980810816024c3c98026807300e400040358022000400480cd008200d401cc407000d00d60c782b308fa2434505901b141d00ce4de901b1369004606680110027124c08580068023019c0008013006a00cc04986c5022600446ad81d5098e024405d8fe8802300d400980110067000406683b3006601bc0138d2705be3b34158875080670ecc00080cd016a131c10f857d004f00241278251044a403a009c0cd0002136c00480390066004c0138a1d123e350c4374013819a00cc00084db0026271c2a081bf10fd00ce0038d6d00a2015c3a5803280af07043d28c3880a335b419b8033806630e201cc21303960cdc61c827d046a30c4569900d0d8900d628280008027000426d805101b621aa008c0cd0002002401d860d1ecd000602b80350c5203440008007002602e4066840907f6004477381490286)) (q (ReplayFast.packedGroup 5 0x440168b7b00120e9406680150512042400781b30246000401089bd038631145be81108003048c2748013004200041ff8030801f00440668003000a0e945bd802d000e002c00a80050016000c004802900220a240848219001e0eb401380f91e8a1d1200ac36f1dca0052007c0030016001c0028011005a2dec1d2800f1dca0334008836f002b26fc65c8993023e01cc28f80f1038611f44e8400f819a00141d2800b000e0e6c1d68011005a0024001802704320a2408480ad01f200fc629816501ae1afc0f481e7052a003c693852d170a033a007c009004e033412583ff0e5e17c40668011001e20ec49f400f9556180c27480f48017002c0008013000a0e6c1d68011001e0d2c01a400f800a002c1ff80010042004c1cd83ad0012009c0668011001e0054264849f0c5a163c2f88c2f0132001c0028011005a00241d58003019a005c545802f015e0f0a00bc603037a3f6c3a54015804e03f4015812503d20a44011400f800a002c036802100260eb41d28011004a365443d80fb1e1a0a5a005c007000a0e6c1d680110006009c206800b01ce3a3c00784c9134603e4554400f8022001c002840d0006002c0738e8f07360eb41d280cd0c5a12b410c802b014204548578016801700141cd83ad00120334008801f1f560a242648d9501ee1cb408381151c3a092a003c00507360eb4008802d00062dec1d28027019a04fc60c87ff1b0200641ba81d3000e32e400f8c430e5a07a426480f914b5001e6968c450a6634a2002c00700163604002400b800e40340008011124e1b1400e80a30aa9001600380130042403414b8001000600445bd8027019a441401e80b5016e256c5858005179a3acc005804d002a003c1d18f2504e2310a00ac0110ed21122007c011019a001c8828005007a2f340098021201a0a5c00483bd06ce0e3404b4007800600445bd80070012009c0668033003a00e400a8041006e006c0eb81d3013605b40298a3d02f6033400881df001e00ea00dc041019a004410d801b009e010c548875d0511006e0208009000600440bb8ee50036086465c81df06cd0106001801116f603346cd804104363ac4021c011019e2a446a88d4b041a2c5a020c0070022028c0eb403b94be070453740158072000c019801d00222dec0038009019a0e7c01d8eaf0d8a0054020803f03ad010640d81c1105500ee01c83b3019a00441cf8033003a001c01380370e5e1a9c0158d950e96014c12d8a50807300cc01380cd00961cbc066849300220e7c1d98035805603e46ca4033800600445bd8007019a02ac42684931dce038422081d313ba033a003c0cd0022001c01d80548063) (q (ReplayFast.packedGroup 2 0x4402848d1021000e004800300020014003810f12be28c442089b50636262c27481c310da077a003c001000e0014006884111ea248c0e1831b10da077c475400780062392002c009000a000448c8fc1124500160008fcd000a000c4af4005800a138c66940059f9a000c4b240018006002c1b78007000a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30140 : (runProg 6 (evenMask 217) (s30140,get4 s30140 0) p30140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h77 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30140 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4865 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),Z5703,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1849,(R Z7276 u116 116),Z1849,Z1849⟩,Z2885⟩,⟨⟨Z270,Z5047,Z270,Z270⟩,⟨Z1088,Z5855,Z1088,Z1088⟩,⟨(R u48 Z2048 48),(R Z7591 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3382⟩,⟨⟨(R u65 Z427 65),(R (R Z5362 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6849,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2282,(R Z7762 u28 28),Z2282,Z2282⟩,(R Z4010 u76 76)⟩,⟨⟨Z663,Z5522,Z663,Z663⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7020 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2656,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4896 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z944 84),(R (R Z5749 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1902,(R Z7434 u28 28),Z1902,Z1902⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z305 7),(R (R Z5221 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z6717,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z7628 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3489⟩,⟨⟨Z485,(R Z5388 u107 107),Z485,Z485⟩,⟨Z1370,(R Z6881 u116 116),Z1370,Z1370⟩,⟨(R u48 Z2406 48),Z7787,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z4266⟩,⟨⟨(R u7 Z725 7),(R (R Z5586 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1744 98),Z7119,(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2678,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4951 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R (R Z5782 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u98 Z1951 98),Z7457,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z5276 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z6751,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u98 Z2164 98),(R Z7690 u28 28),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3606⟩,⟨⟨Z531,(R (R Z5417 u63 63) u127 127),Z531,Z531⟩,⟨Z1392,Z6910,Z1392,Z1392⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z7829,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,(R Z4450 u96 96)⟩,⟨⟨(R u48 Z776 48),(R Z5630 u96 96),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u98 Z1763 98),(R Z7168 u116 116),(R u98 Z1763 98),(R u98 Z1763 98)⟩,Z2764,(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5015,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1053,(R Z5807 u107 107),Z1053,Z1053⟩,⟨(R u71 Z2007 71),Z7508,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩,⟨⟨(R u71 Z363 71),Z5323,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z6794,Z1235,Z1235⟩,⟨Z2245,(R Z7735 u28 28),Z2245,Z2245⟩,Z3793⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5475 u107 107),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1555,(R Z6982 u28 28),Z1555,Z1555⟩,Z2564,Z4574⟩,⟨⟨(R u65 Z847 65),Z5668,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),Z7244,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2851 u63 63),(R Z4841 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4870 u76 76) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z906 84),(R (R Z5707 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u98 Z1857 98),(R Z7285 u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z287,(R (R Z5053 u63 63) u127 127),Z287,Z287⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5860,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2062,(R (R Z7595 u28 28) u116 116),Z2062,Z2062⟩,Z3390⟩,⟨⟨Z440,Z5369,Z440,Z440⟩,⟨Z1328,(R Z6854 u116 116),Z1328,Z1328⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z7766 u28 28) u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,(R Z4030 u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5547,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z7043 u28 28),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R Z2660 u116 116),(R (R Z4718 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4901 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),(R Z5755 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1914,Z7441,Z1914,Z1914⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z314 7),(R Z5241 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z6727,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z7639,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3503⟩,⟨⟨(R Z489 u76 76),(R (R Z5396 u63 63) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1375,Z6888,Z1375,Z1375⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7792 u116 116),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,(R Z4318 u96 96)⟩,⟨⟨(R u71 Z740 71),(R Z5603 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1751 98),(R Z7133 u28 28),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R Z2690 u20 20),(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4973,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5787 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7468,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,Z6759,Z1197,Z1197⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7695 u28 28) u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3642⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5431 u96 96),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u84 Z1429 84),Z6937,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2518 57),(R Z7838 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4470⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5644 u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1787,(R Z7192 u28 28),Z1787,Z1787⟩,(R (R Z2770 u118 118) u125 125),(R Z4824 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5019,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1060,(R Z5812 u107 107),Z1060,Z1060⟩,⟨(R u71 Z2016 71),(R (R Z7529 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3322⟩,⟨⟨(R u71 Z367 71),Z5338,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),Z6815,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u48 Z2249 48),(R (R Z7739 u28 28) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3818⟩,⟨⟨(R u77 Z632 77),Z5494,(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1590,(R Z6994 u28 28),Z1590,Z1590⟩,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R Z4611 u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z5678 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z7252 u28 28),Z1825,Z1825⟩,Z2857,(R Z4846 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z910,(R (R Z5731 u63 63) u127 127),Z910,Z910⟩,⟨Z1879,(R Z7290 u116 116),Z1879,Z1879⟩,(R u128 Z2913 128)⟩,⟨⟨Z292,Z5202,Z292,Z292⟩,⟨(R (R Z1124 u94 94) u118 118),Z5866,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2075,(R Z7603 u116 116),Z2075,Z2075⟩,Z3424⟩,⟨⟨Z457,Z5377,Z457,Z457⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6867 u116 116),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7777,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4058⟩,⟨⟨Z689,(R Z5557 u107 107),Z689,Z689⟩,⟨(R u65 Z1700 65),(R Z7072 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2664 u116 116),(R (R Z4729 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4933,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R (R (R Z5760 u63 63) u107 107) u127 127),Z969,Z969⟩,⟨(R Z1922 u69 69),(R Z7446 u28 28),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z6738 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z7653,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3519⟩,⟨⟨Z493,(R (R Z5407 u63 63) u127 127),Z493,Z493⟩,⟨Z1384,Z6892,Z1384,Z1384⟩,⟨(R u48 Z2459 48),Z7819,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z4350⟩,⟨⟨(R u71 Z748 71),(R Z5609 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1755 98),Z7153,(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2738,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4986 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5793 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z7481 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z339 7),(R (R Z5302 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),Z6780,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2200,Z7704,Z2200,Z2200⟩,Z3649⟩,⟨⟨Z550,Z5444,Z550,Z550⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6955,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R Z7846 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4490⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z5651 u63 63) u96 96) u127 127),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1792,Z7199,Z1792,Z1792⟩,Z2828,(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u69 69),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2022 71),Z7548,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3353⟩,⟨⟨Z386,(R Z5347 u96 96),Z386,Z386⟩,⟨(R u121 Z1274 121),Z6835,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2254 48),(R Z7751 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3825⟩,⟨⟨(R u77 Z641 77),(R (R Z5502 u63 63) u127 127),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7000 u28 28),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2619,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨Z882,Z5695,Z882,Z882⟩,⟨Z1835,(R Z7256 u28 28),Z1835,Z1835⟩,(R Z2872 u127 127),(R Z4856 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4892 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R (R Z5742 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z7416,Z1897,Z1897⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z296 u69 69),(R Z5213 u107 107),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1129,(R (R Z5871 u63 63) u127 127),Z1129,Z1129⟩,⟨(R Z2080 u112 112),Z7615,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3430⟩,⟨⟨Z473,(R (R Z5381 u63 63) u127 127),Z473,Z473⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6876 u116 116),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u77 Z2339 77),Z7781,(R u77 Z2339 77),(R u77 Z2339 77)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),(R (R Z5576 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1739 98),(R Z7080 u116 116),(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2671,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4946,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),Z5775,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R Z7451 u28 28) u116 116),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z327 71),Z5266,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z6744,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7667,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3545⟩,⟨⟨Z514,Z5413,Z514,Z514⟩,⟨Z1388,Z6897,Z1388,Z1388⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z7824,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u48 Z768 48),(R (R Z5622 u96 96) u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u98 Z1759 98),(R Z7161 u116 116),(R u98 Z1759 98),(R u98 Z1759 98)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z5803 u107 107),Z1044,Z1044⟩,⟨(R u7 Z1993 7),(R Z7486 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3107⟩,⟨⟨(R u7 Z343 7),Z5308,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1221 84),Z6788,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2212 u171 171),Z7727,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3670⟩,⟨⟨Z557,(R (R Z5463 u63 63) u127 127),Z557,Z557⟩,⟨(R u77 Z1490 77),Z6975,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R u121 Z2550 121),(R Z7852 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R Z4550 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z5662 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),Z7224,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2847 u63 63),(R (R (R (R Z4837 u63 63) u76 76) u96 96) u127 127)⟩⟩,⟨⟨⟨Z265,Z5043,Z265,Z265⟩,⟨Z1076,(R (R Z5834 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u48 Z2032 48),(R Z7578 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3372⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z5353,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u121 Z1280 121),(R Z6844 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2259 48),(R Z7755 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z5508 u63 63) u127 127),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1614,(R Z7007 u116 116),Z1614,Z1614⟩,(R Z2635 u179 179),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u84 Z894 84),Z5699,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1839 u34 34) u164 164),(R Z7263 u116 116),(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,(R Z2876 u127 127),(R Z4860 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4866 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R (R Z5704 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1851,Z7277,Z1851,Z1851⟩,Z2888⟩,⟨⟨Z272,Z5049,Z272,Z272⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5856 u63 63) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2053,(R Z7592 u28 28),Z2053,Z2053⟩,Z3385⟩,⟨⟨(R u65 Z428 65),(R Z5364 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6851,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7763 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R Z5531 u63 63) u127 127),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1659,Z7021,Z1659,Z1659⟩,Z2657,Z4702⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),Z5750,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1903,Z7435,Z1903,Z1903⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z306 7),Z5232,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z6719,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z7630 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3498⟩,⟨⟨Z486,(R (R (R Z5389 u63 63) u107 107) u127 127),Z486,Z486⟩,⟨Z1372,Z6884,Z1372,Z1372⟩,⟨(R u48 Z2408 48),Z7788,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z4274⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z5593 u96 96),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u98 Z1746 98),Z7124,(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z2680,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4953 u96 96),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z1010 84),Z5784,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1954,Z7458,Z1954,Z1954⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z332 71),(R Z5279 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1177,(R Z6754 u28 28),Z1177,Z1177⟩,⟨Z2166,(R Z7692 u28 28),Z2166,Z2166⟩,Z3609⟩,⟨⟨(R Z540 u76 76),Z5427,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1393,(R Z6915 u116 116),Z1393,Z1393⟩,⟨Z2507,(R Z7830 u116 116),Z2507,Z2507⟩,(R Z4462 u96 96)⟩,⟨⟨(R u48 Z777 48),(R (R (R Z5631 u63 63) u96 96) u127 127),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u98 Z1764 98),(R Z7170 u116 116),(R u98 Z1764 98),(R u98 Z1764 98)⟩,(R (R Z2766 u118 118) u125 125),(R (R (R Z4798 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z163,Z5016,Z163,Z163⟩,⟨Z1054,(R Z5808 u107 107),Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z7515,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3317⟩,⟨⟨(R u71 Z364 71),Z5325,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),Z6795,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2246,(R Z7736 u28 28),Z2246,Z2246⟩,Z3795⟩,⟨⟨(R u77 Z628 77),(R Z5478 u107 107),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1556,Z6983,Z1556,Z1556⟩,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),Z5669,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z7248 u28 28),Z1818,Z1818⟩,Z2852,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4871 u76 76) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,(R (R Z5716 u63 63) u127 127),Z907,Z907⟩,⟨(R u98 Z1859 98),Z7287,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z288,(R (R Z5055 u63 63) u127 127),Z288,Z288⟩,⟨Z1103,(R (R Z5861 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2068,(R Z7596 u28 28),Z2068,Z2068⟩,Z3413⟩,⟨⟨Z452,Z5371,Z452,Z452⟩,⟨(R (R Z1336 u94 94) u122 122),Z6864,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z7767 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,(R Z4034 u76 76)⟩,⟨⟨(R u77 Z679 77),(R (R Z5550 u63 63) u127 127),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z7049,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R Z2661 u116 116),(R (R Z4719 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4902 u63 63) u76 76) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z952 84),(R Z5756 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1919 u69 69),(R Z7442 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z315 7),(R Z5242 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z6731,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z7643 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3505⟩,⟨⟨(R Z490 u76 76),Z5403,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1376,Z6889,Z1376,Z1376⟩,⟨(R (R Z2451 u112 112) u127 127),Z7793,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z4322⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z5606 u96 96),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u98 Z1752 98),(R Z7134 u28 28),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2691 u20 20),(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z88,Z4975,Z88,Z88⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5788 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,Z7469,Z1977,Z1977⟩,Z3071⟩,⟨⟨(R u7 Z336 7),Z5290,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),Z6760,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2194,(R Z7696 u28 28),Z2194,Z2194⟩,Z3644⟩,⟨⟨(R Z545 u107 107),(R Z5433 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1435 84),Z6939,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2535 121),Z7843,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4474⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z5646 u63 63) u96 96) u127 127),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1788,Z7193,Z1788,Z1788⟩,(R Z2771 u125 125),(R (R (R Z4825 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5020 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1064,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1064,Z1064⟩,⟨(R u71 Z2018 71),Z7535,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326⟩,⟨⟨(R u71 Z368 71),(R (R Z5339 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),(R Z6816 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2251,(R Z7740 u28 28),Z2251,Z2251⟩,Z3821⟩,⟨⟨(R u77 Z635 77),Z5497,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1591,(R Z6996 u28 28),Z1591,Z1591⟩,(R u98 Z2596 98),(R Z4614 u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,(R Z7253 u28 28),Z1826,Z1826⟩,Z2858,(R Z4847 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,Z5738,Z915,Z915⟩,⟨Z1893,(R Z7292 u116 116),Z1893,Z1893⟩,Z2914⟩,⟨⟨Z293,Z5206,Z293,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5867 u63 63) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2077 u112 112),Z7604,(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3425⟩,⟨⟨Z459,Z5378,Z459,Z459⟩,⟨(R (R Z1340 u94 94) u122 122),Z6870,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z7778,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,Z4074⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5558 u63 63) u107 107) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z7075,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2667,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4935,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),Z5764,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1923 u69 69),(R Z7448 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z320 71),Z5253,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z6741,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),Z7656,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3521⟩,⟨⟨Z499,Z5410,Z499,Z499⟩,⟨Z1385,Z6894,Z1385,Z1385⟩,⟨(R u48 Z2461 48),(R Z7821 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4359⟩,⟨⟨(R u71 Z749 71),(R Z5615 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1756 98),Z7154,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4787 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4988 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5794 u107 107),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z7482,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z340 7),Z5304,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,(R Z6783 u28 28),Z1212,Z1212⟩,⟨Z2206,Z7713,Z2206,Z2206⟩,Z3651⟩,⟨⟨Z551,Z5452,Z551,Z551⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R Z6961 u28 28),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2544 121),(R Z7849 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4498⟩,⟨⟨Z811,(R (R (R Z5652 u63 63) u96 96) u127 127),Z811,Z811⟩,⟨Z1794,(R Z7200 u116 116),Z1794,Z1794⟩,Z2832,(R (R Z4833 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u69 69),Z5824,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2023 71),(R Z7550 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3355⟩,⟨⟨Z387,(R Z5350 u96 96),Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z6839 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2255 48),(R (R Z7752 u28 28) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3854⟩,⟨⟨(R u77 Z644 77),(R (R Z5505 u63 63) u127 127),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7002,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2620,Z4626⟩,⟨⟨(R Z887 u20 20),Z5696,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1836,Z7258,Z1836,Z1836⟩,(R Z2873 u127 127),(R Z4857 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z5744,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1898,Z7420,Z1898,Z1898⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z297 u69 69),Z5218,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u7 Z1132 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u112 112),(R Z7616 u116 116),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3469⟩,⟨⟨Z476,(R Z5384 u107 107),Z476,Z476⟩,⟨(R (R Z1364 u28 28) u155 155),Z6878,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7783,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),(R (R Z5580 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1740 98),(R Z7097 u28 28),(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2672,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4947,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7452 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z5267 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z6745,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),Z7668,(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,Z3546⟩,⟨⟨Z515,(R (R Z5414 u63 63) u127 127),Z515,Z515⟩,⟨Z1389,Z6898,Z1389,Z1389⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z7825 u116 116),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,(R Z4422 u96 96)⟩,⟨⟨Z770,(R (R Z5623 u96 96) u107 107),Z770,Z770⟩,⟨(R u98 Z1760 98),Z7163,(R u98 Z1760 98),(R u98 Z1760 98)⟩,Z2757,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5000,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,(R Z5804 u107 107),Z1046,Z1046⟩,⟨(R u7 Z1995 7),(R Z7488 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u128 Z3116 128)⟩,⟨⟨(R u7 Z344 7),(R (R Z5309 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,Z6789,Z1224,Z1224⟩,⟨Z2242,(R Z7728 u116 116),Z2242,Z2242⟩,Z3694⟩,⟨⟨Z559,Z5469,Z559,Z559⟩,⟨(R (R Z1495 u94 94) u125 125),Z6976,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2551 121),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5663 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z7225 u116 116),Z1814,Z1814⟩,Z2848,(R Z4838 u76 76)⟩⟩,⟨⟨⟨Z267,Z5044,Z267,Z267⟩,⟨Z1077,(R (R Z5836 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u48 Z2041 48),Z7587,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3373⟩,⟨⟨(R u65 Z421 65),(R Z5354 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,(R Z6845 u28 28),Z1282,Z1282⟩,⟨(R u48 Z2260 48),(R Z7759 u28 28),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3986 u76 76)⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z5509 u96 96),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7016,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2651,(R (R Z4647 u63 63) u127 127)⟩,⟨⟨Z897,Z5700,Z897,Z897⟩,⟨(R u98 Z1845 98),Z7273,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2877 u127 127),(R Z4862 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),Z5705,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1853,Z7283,Z1853,Z1853⟩,Z2897⟩,⟨⟨Z285,(R (R Z5050 u63 63) u127 127),Z285,Z285⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5858,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2057,(R Z7593 u28 28),Z2057,Z2057⟩,Z3386⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5365,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6852,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z7764 u28 28) u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,(R Z4018 u76 76)⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R Z5541 u63 63) u127 127),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),(R Z7032 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2658,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4899 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R (R Z5751 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1905,Z7437,Z1905,Z1905⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z308 7),Z5233,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z6720,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z7631,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3500⟩,⟨⟨(R Z487 u76 76),Z5393,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1373,Z6886,Z1373,Z1373⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7790,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z4290⟩,⟨⟨(R u71 Z736 71),(R Z5596 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1749 98),(R Z7128 u28 28),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2683,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4964,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),(R (R Z5785 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u98 Z1957 98),(R Z7459 u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5282 u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1182,Z6755,Z1182,Z1182⟩,⟨(R u98 Z2171 98),(R Z7693 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3611⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5428,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u84 Z1422 84),Z6934,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2509 57),Z7831,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R (R Z4466 u63 63) u96 96) u127 127)⟩,⟨⟨Z779,(R Z5641 u96 96),Z779,Z779⟩,⟨Z1765,(R Z7172 u116 116),Z1765,Z1765⟩,(R (R Z2767 u118 118) u125 125),(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5017,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1056,(R Z5809 u107 107),Z1056,Z1056⟩,⟨(R u71 Z2012 71),Z7518,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3318⟩,⟨⟨(R u71 Z365 71),(R (R Z5326 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R Z6808 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2247 48),(R Z7737 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3799⟩,⟨⟨(R u77 Z629 77),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1574,Z6985,Z1574,Z1574⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4602 u107 107)⟩,⟨⟨(R u65 Z851 65),Z5670,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z7250 u28 28),Z1823,Z1823⟩,Z2854,(R Z4844 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4873 u76 76) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z908,(R Z5719 u107 107),Z908,Z908⟩,⟨(R Z1869 u116 116),(R Z7288 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z289,(R (R Z5056 u63 63) u127 127),Z289,Z289⟩,⟨Z1105,(R (R Z5862 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2069,Z7598,Z2069,Z2069⟩,Z3415⟩,⟨⟨Z453,(R (R Z5372 u63 63) u127 127),Z453,Z453⟩,⟨(R (R Z1337 u94 94) u122 122),Z6865,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z7768 u28 28) u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u77 Z680 77),(R Z5553 u107 107),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z7050,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R Z2662 u116 116),(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4903 u63 63) u76 76) u127 127),Z35,Z35⟩,⟨Z958,(R Z5758 u107 107),Z958,Z958⟩,⟨(R Z1920 u69 69),Z7443,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z316 7),(R Z5244 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z6733,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z7645 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3506⟩,⟨⟨Z491,Z5405,Z491,Z491⟩,⟨Z1377,Z6890,Z1377,Z1377⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7794 u116 116),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,(R Z4334 u107 107)⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u98 Z1753 98),(R Z7136 u28 28),(R u98 Z1753 98),(R u98 Z1753 98)⟩,Z2719,(R Z4781 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4978 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5791 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1981 7),Z7471,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z337 7),(R (R Z5291 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u20 20),Z6761,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2196,Z7698,Z2196,Z2196⟩,Z3645⟩,⟨⟨Z547,(R (R Z5434 u96 96) u107 107),Z547,Z547⟩,⟨(R (R Z1443 u76 76) u96 96),Z6942,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u121 Z2538 121),(R Z7844 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4478 u107 107)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5648 u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1790,Z7195,Z1790,Z1790⟩,Z2825,(R (R Z4828 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5025 u107 107),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1067,(R Z5814 u107 107),Z1067,Z1067⟩,⟨(R u71 Z2019 71),Z7536,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351⟩,⟨⟨(R u71 Z369 71),(R Z5341 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),Z6818,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,(R Z7749 u28 28),Z2252,Z2252⟩,Z3823⟩,⟨⟨(R u77 Z637 77),(R (R Z5498 u63 63) u127 127),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1600 u96 96),(R Z6997 u28 28),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z4617 u63 63) u107 107) u127 127)⟩,⟨⟨Z859,(R (R Z5686 u63 63) u127 127),Z859,Z859⟩,⟨Z1827,(R Z7254 u28 28),Z1827,Z1827⟩,Z2863,(R (R (R Z4848 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4889 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5740,Z917,Z917⟩,⟨Z1894,Z7404,Z1894,Z1894⟩,(R u128 Z2924 128)⟩,⟨⟨(R Z294 u69 69),(R (R Z5207 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5868 u63 63) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2078 u112 112),Z7613,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3427⟩,⟨⟨Z462,Z5379,Z462,Z462⟩,⟨Z1341,Z6874,Z1341,Z1341⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z7779,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,Z4082⟩,⟨⟨Z705,(R (R Z5565 u63 63) u127 127),Z705,Z705⟩,⟨(R u65 Z1703 65),Z7078,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2668,(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4936 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),(R (R Z5767 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,(R Z7449 u28 28),Z1924,Z1924⟩,Z3018⟩,⟨⟨(R u71 Z321 71),Z5256,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z6742,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R Z7658 u116 116),Z2136,Z2136⟩,Z3524⟩,⟨⟨Z500,(R (R Z5411 u63 63) u127 127),Z500,Z500⟩,⟨Z1386,Z6895,Z1386,Z1386⟩,⟨(R u48 Z2463 48),Z7822,(R u48 Z2463 48),(R u48 Z2463 48)⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5616 u63 63) u96 96) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1757 98),Z7155,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4789 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4989 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1030,Z1030⟩,⟨(R u7 Z1990 7),Z7483,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u128 Z3103 128)⟩,⟨⟨(R u7 Z341 7),Z5305,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1215 84),Z6784,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2207,Z7714,Z2207,Z2207⟩,Z3661⟩,⟨⟨Z553,(R (R Z5453 u63 63) u127 127),Z553,Z553⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),Z6964,(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),Z7850,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4506⟩,⟨⟨(R u1 Z814 1),Z5653,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z7217 u28 28),Z1797,Z1797⟩,Z2838,(R (R Z4835 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5035 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u69 69),(R (R Z5827 u63 63) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2024,Z7561,Z2024,Z2024⟩,Z3357⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5351 u63 63) u96 96) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z6841 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z7753 u28 28),Z2256,Z2256⟩,Z3866⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5506,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7005,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2623,Z4634⟩,⟨⟨(R u84 Z891 84),(R (R Z5697 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1837,Z7261,Z1837,Z1837⟩,Z2874,(R (R (R Z4858 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4894 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),Z5745,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,Z7425,Z1899,Z1899⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z298 u69 69),Z5219,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1135 7),Z6713,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u112 112),Z7624,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3471⟩,⟨⟨Z483,(R Z5386 u107 107),Z483,Z483⟩,⟨Z1368,(R Z6879 u116 116),Z1368,Z1368⟩,⟨Z2401,Z7784,Z2401,Z2401⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),(R (R Z5583 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1741 98),(R Z7105 u116 116),(R u98 Z1741 98),(R u98 Z1741 98)⟩,Z2674,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4949,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z1004 84),Z5779,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z7454,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z329 71),(R Z5268 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R Z6746 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R Z7671 u116 116),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,Z3547⟩,⟨⟨Z517,Z5415,Z517,Z517⟩,⟨Z1390,(R Z6899 u116 116),Z1390,Z1390⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z7827,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,(R Z4430 u96 96)⟩,⟨⟨(R u48 Z771 48),(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u98 Z1761 98),(R Z7165 u116 116),(R u98 Z1761 98),(R u98 Z1761 98)⟩,Z2758,(R Z4795 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5001 u63 63) u127 127),Z141,Z141⟩,⟨Z1049,(R Z5805 u107 107),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R Z7491 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u71 Z361 71),(R (R Z5312 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1227 84),Z6790,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u48 Z2243 48),Z7729,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3696⟩,⟨⟨Z561,Z5471,Z561,Z561⟩,⟨Z1553,Z6978,Z1553,Z1553⟩,Z2556,Z4566⟩,⟨⟨(R u65 Z843 65),Z5664,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),(R Z7238 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2849 u63 63),(R Z4839 u76 76)⟩⟩,⟨⟨⟨Z268,Z5045,Z268,Z268⟩,⟨Z1079,(R (R Z5837 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u48 Z2044 48),(R Z7588 u28 28),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3375⟩,⟨⟨(R u65 Z422 65),Z5357,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R (R Z6846 u28 28) u116 116),Z1288,Z1288⟩,⟨(R u48 Z2261 48),(R Z7760 u28 28),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R Z5512 u96 96) u107 107),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7017,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2652,Z4674⟩,⟨⟨Z899,(R (R Z5701 u63 63) u127 127),Z899,Z899⟩,⟨(R u98 Z1846 98),Z7274,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2878,(R Z4863 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4868 u76 76) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z905 84),(R (R Z5706 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u98 Z1855 98),Z7284,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z286,Z5052,Z286,Z286⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5859 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2059,(R Z7594 u28 28),Z2059,Z2059⟩,Z3388⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5367,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1322,Z6853,Z1322,Z1322⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7765 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,(R Z4026 u76 76)⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5545,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z7038,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2659,Z4714⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4900 u63 63) u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R (R Z5752 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,Z7439,Z1911,Z1911⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z5234 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),Z6724,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),Z7636,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3501⟩,⟨⟨(R Z488 u76 76),Z5395,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1374,Z6887,Z1374,Z1374⟩,⟨(R (R Z2449 u107 107) u112 112),Z7791,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5597 u63 63) u96 96) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1750 98),(R Z7132 u28 28),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R Z2689 u20 20),(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4965 u63 63) u127 127),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z1017 84),Z5786,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u98 Z1963 98),Z7460,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u121 Z3059 121)⟩,⟨⟨Z334,(R Z5283 u107 107),Z334,Z334⟩,⟨Z1184,Z6757,Z1184,Z1184⟩,⟨(R u98 Z2177 98),(R Z7694 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3613⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5429,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1424,(R Z6936 u28 28),Z1424,Z1424⟩,⟨(R u57 Z2512 57),Z7837,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R (R Z4467 u63 63) u96 96) u127 127)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z5642 u63 63) u96 96) u127 127),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1773,Z7191,Z1773,Z1773⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4812 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5018,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1058,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1058,Z1058⟩,⟨(R u71 Z2013 71),(R Z7527 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3319⟩,⟨⟨(R u71 Z366 71),Z5334,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z6814,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2248 48),(R Z7738 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3800⟩,⟨⟨(R u77 Z631 77),(R (R Z5487 u63 63) u127 127),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R Z1577 u63 63),Z6988,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z4609 u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R Z5671 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1824,(R Z7251 u28 28),Z1824,Z1824⟩,Z2855,(R Z4845 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4874 u76 76) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R (R (R Z5724 u63 63) u107 107) u127 127),Z909,Z909⟩,⟨Z1871,Z7289,Z1871,Z1871⟩,(R u128 Z2912 128)⟩,⟨⟨Z290,(R Z5195 u96 96),Z290,Z290⟩,⟨Z1114,(R (R Z5865 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2072,Z7601,Z2072,Z2072⟩,Z3422⟩,⟨⟨Z456,Z5376,Z456,Z456⟩,⟨(R Z1338 u122 122),Z6866,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2295,Z7776,Z2295,Z2295⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨(R u77 Z683 77),(R Z5556 u107 107),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u65 Z1698 65),(R Z7051 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2663 u116 116),(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4932,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R Z5759 u107 107),Z961,Z961⟩,⟨(R Z1921 u69 69),(R Z7444 u28 28),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z317 7),(R Z5245 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z6735,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z7648 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3517⟩,⟨⟨(R Z492 u76 76),Z5406,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1379,(R Z6891 u28 28),Z1379,Z1379⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7796 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4338⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R Z5608 u96 96) u107 107),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u98 Z1754 98),(R Z7143 u116 116),(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2735,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4985 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5792 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z7472 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z338 7),Z5301,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),(R Z6762 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2198,Z7701,Z2198,Z2198⟩,Z3647⟩,⟨⟨Z548,(R (R (R Z5442 u63 63) u96 96) u127 127),Z548,Z548⟩,⟨Z1447,Z6952,Z1447,Z1447⟩,⟨(R u121 Z2541 121),Z7845,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4482⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z5649 u63 63) u96 96) u127 127),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1791,Z7198,Z1791,Z1791⟩,Z2826,(R (R (R Z4829 u76 76) u96 96) u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5026 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1070 u69 69),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2021 71),Z7547,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3352⟩,⟨⟨(R u71 Z370 71),(R Z5346 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),Z6830,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2253 48),(R Z7750 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3824⟩,⟨⟨(R u77 Z638 77),Z5499,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6998 u28 28),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2613,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨Z864,Z5693,Z864,Z864⟩,⟨Z1828,(R (R Z7255 u28 28) u116 116),Z1828,Z1828⟩,Z2864,(R Z4853 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4891 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),Z5741,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,(R Z7413 u28 28),Z1895,Z1895⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨(R Z295 u69 69),(R Z5209 u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5870 u63 63) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2079,Z7614,Z2079,Z2079⟩,Z3428⟩,⟨⟨Z472,Z5380,Z472,Z472⟩,⟨Z1358,Z6875,Z1358,Z1358⟩,⟨(R u77 Z2336 77),(R Z7780 u116 116),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z4102⟩,⟨⟨(R u7 Z710 7),Z5575,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z7079,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2669,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4940,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),Z5774,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,(R Z7450 u28 28),Z1928,Z1928⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z5257 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z6743,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z7659,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,Z3525⟩,⟨⟨Z503,Z5412,Z503,Z503⟩,⟨Z1387,Z6896,Z1387,Z1387⟩,⟨(R u48 Z2472 48),Z7823,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z4374⟩,⟨⟨Z758,(R (R Z5619 u96 96) u107 107),Z758,Z758⟩,⟨(R u98 Z1758 98),(R Z7156 u116 116),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4790 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4990 u63 63) u96 96) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5802 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z7484 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u128 Z3104 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z5306 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1220 84),Z6786,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2210 u171 171),Z7723,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3663⟩,⟨⟨Z555,Z5462,Z555,Z555⟩,⟨(R u77 Z1487 77),(R Z6972 u28 28),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2548 121),(R Z7851 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),Z5661,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,Z7220,Z1803,Z1803⟩,(R Z2846 u63 63),(R (R Z4836 u76 76) u96 96)⟩⟩,⟨⟨⟨Z247,Z5042,Z247,Z247⟩,⟨(R Z1075 u69 69),(R (R Z5831 u63 63) u127 127),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2030,(R Z7568 u28 28),Z2030,Z2030⟩,Z3359⟩,⟨⟨(R u65 Z415 65),Z5352,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z6843 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2258,(R Z7754 u28 28),Z2258,Z2258⟩,Z3868⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R (R Z5507 u63 63) u127 127),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R Z1605 u127 127),Z7006,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2632,Z4642⟩,⟨⟨(R u84 Z892 84),Z5698,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1838,Z7262,Z1838,Z1838⟩,(R Z2875 u127 127),(R (R Z4859 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4895 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z5746 u63 63) u127 127),Z943,Z943⟩,⟨Z1900,Z7427,Z1900,Z1900⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z304 7),Z5220,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),Z6714,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z7627,Z2083,Z2083⟩,Z3472⟩,⟨⟨Z484,(R Z5387 u107 107),Z484,Z484⟩,⟨Z1369,Z6880,Z1369,Z1369⟩,⟨(R u48 Z2402 48),(R Z7785 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,(R Z4262 u96 96)⟩,⟨⟨(R u7 Z723 7),(R (R Z5585 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1743 98),(R Z7116 u116 116),(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2677,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4950,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),Z5781,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z7456,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z330 71),Z5273,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z6749,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z7688 u28 28),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,Z3550⟩,⟨⟨Z519,(R (R Z5416 u63 63) u127 127),Z519,Z519⟩,⟨Z1391,Z6900,Z1391,Z1391⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),(R Z7828 u116 116),(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,(R (R Z4434 u96 96) u107 107)⟩,⟨⟨(R u48 Z774 48),(R Z5628 u96 96),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u98 Z1762 98),Z7167,(R u98 Z1762 98),(R u98 Z1762 98)⟩,Z2761,(R Z4796 u76 76)⟩⟩,⟨⟨⟨Z156,Z5010,Z156,Z156⟩,⟨Z1051,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z7505,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u71 Z362 71),Z5321,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1232 u96 96),(R Z6791 u116 116),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2244,(R Z7734 u28 28),Z2244,Z2244⟩,Z3756⟩,⟨⟨Z564,(R (R Z5472 u63 63) u127 127),Z564,Z564⟩,⟨Z1554,Z6979,Z1554,Z1554⟩,Z2560,Z4570⟩,⟨⟨(R u65 Z845 65),Z5667,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u107 107),Z7239,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z2850 u63 63),(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨Z269,(R (R Z5046 u63 63) u127 127),Z269,Z269⟩,⟨Z1082,Z5854,Z1082,Z1082⟩,⟨(R u48 Z2047 48),(R Z7590 u28 28),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3378⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5361,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6847 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2262,(R (R Z7761 u28 28) u116 116),Z2262,Z2262⟩,(R Z4002 u76 76)⟩,⟨⟨Z652,(R Z5519 u96 96),Z652,Z652⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7018,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2655,(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R u84 Z901 84),Z5702,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u98 Z1848 98),Z7275,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2884,(R Z4864 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30140 ok30140)
