import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s32424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954868679756480523) (lf 57349) (lf 57349)) (node (lf 11611185315) (lf 9150611983537613340730) (lf 11611185315) (lf 11611185315)) (node (lf 8338874188302428700867) (lf 1103500666968145956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 7305766430581369323562) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155085) (lf 16107266160) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8412724223781565628506) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 138003206307928) (lf 15906480269) (lf 15906480269)) (lf 9445854497302812229816)) (node (node (lf 1220629) (lf 8265006130714777223212) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 138004682096648) (lf 12148170899) (lf 12148170899)) (node (lf 6376022039) (lf 101165136265224) (lf 6376022039) (lf 6376022039)) (lf 3211553)) (node (node (lf 120956816359564) (lf 8486340043499488362550) (lf 120956816359564) (lf 120956816359564)) (node (lf 105015911276715) (lf 1130511268676403222) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177917086) (lf 8191075027137100775446) (lf 122610177917086) (lf 122610177917086)) (lf 864785690750451723))) (node (node (node (lf 1597573) (lf 1116998269764829248) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 119859653066816) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15369543813) (lf 1130512369261789222) (lf 15369543813) (lf 15369543813)) (node (lf 1080995317645164718) (lf 1071978769453793374) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046286980775231620) (lf 7822239228152575868956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 9150612004428334268512) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 134702925938750) (lf 16040714443) (lf 16040714443)) (lf 901214)) (node (node (lf 14295670933) (lf 9150611975841031946284) (lf 14295670933) (lf 14295670933)) (node (lf 9002839869819446395028) (lf 1130507969470382092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885013) (lf 855775192826560520) (lf 16711885013) (lf 16711885013)) (lf 3309867)) (node (node (lf 12819095703) (lf 8265096208204882935862) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405487) (lf 16845832218) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504023779) (lf 101166210138138) (lf 15504023779) (lf 15504023779)) (lf 864790093830291508))) (node (node (node (lf 4630585349) (lf 1117009265149542484) (lf 4630585349) (lf 4630585349)) (node (lf 101166882275492) (lf 8265096220299510841420) (lf 101166882275492) (lf 101166882275492)) (node (lf 14497136836) (lf 1130514568553513002) (lf 14497136836) (lf 14497136836)) (lf 2056437)) (node (node (lf 1695883) (lf 116558702215196) (lf 1695883) (lf 1695883)) (node (lf 62125695672337) (lf 137998104625160) (lf 62125695672337) (lf 62125695672337)) (node (lf 1974417) (lf 1130525565549002822) (lf 1974417) (lf 1974417)) (lf 3252619)) (node (node (lf 14563942551) (lf 105565196386356) (lf 14563942551) (lf 14563942551)) (node (lf 7010591510958326464662) (lf 1130494775867523092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967399051466) (lf 1071965570347876360) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3195211)) (node (node (lf 12953329823) (lf 125356540198966) (lf 12953329823) (lf 12953329823)) (node (lf 4362584096) (lf 1130494776672829472) (lf 4362584096) (lf 4362584096)) (node (lf 1099004218327990436) (lf 1071967769371164698) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 837769590141796363))) (node (node (node (lf 1237127) (lf 15033171979) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 9150566961834990714964) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 1130514568956166192) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007269)) (node (node (lf 11879456909) (lf 131951865233436) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 16443179016) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 134705073422430) (lf 46734814781461) (lf 46734814781461)) (lf 3211535)) (node (node (lf 85232590831888008332066826) (lf 8486529193584326639668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 1130534358286712852) (lf 12953526453) (lf 12953526453)) (node (lf 6510338127) (lf 8191020978444014092300) (lf 6510338127) (lf 6510338127)) (lf 3219847)) (node (node (lf 3422871587) (lf 9150449853951027707962) (lf 3422871587) (lf 3422871587)) (node (lf 1597507) (lf 1130525562998865952) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 101166210678822) (lf 131407143297191) (lf 131407143297191)) (lf 1116992772206690358)))) (node (node (node (node (lf 548869) (lf 1008911878707740736) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 136351925076026) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940561512599404548) (lf 1103512761596231716) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676909) (lf 8191210149419573297200) (lf 15906676909) (lf 15906676909))) (node (node (lf 80999653353768227677749252) (lf 16644137080) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 9150593986731289870426) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 16845832296) (lf 5302214727) (lf 5302214727)) (lf 2056379)) (node (node (lf 10182981059645083369476) (lf 8265096202707324796972) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824099) (lf 134699569856524) (lf 12550824099) (lf 12550824099)) (node (lf 48384015122454) (lf 972859988789870600) (lf 48384015122454) (lf 48384015122454)) (lf 3178789)) (node (node (lf 2214846487) (lf 7822284278442500816950) (lf 2214846487) (lf 2214846487)) (node (lf 137451504287914) (lf 1103500666028621846) (lf 137451504287914) (lf 137451504287914)) (node (lf 53332622901280) (lf 909828289865531414) (lf 53332622901280) (lf 53332622901280)) (lf 1008900883859898412))) (node (node (node (lf 1597575) (lf 13690830859) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 8486511185782886891584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 1130525563401519142) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974385) (lf 8191327250706466537534) (lf 1974385) (lf 1974385))) (node (node (lf 647185) (lf 100066027552796) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (node (lf 1695949) (lf 1103490773510832196) (lf 1695949) (lf 1695949)) (lf 17249018097)) (node (node (lf 117110136283269) (lf 136350985551916) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680295) (lf 1103492968776024076) (lf 34638307680295) (lf 34638307680295)) (node (lf 2040025) (lf 855777391849848840) (lf 2040025) (lf 2040025)) (lf 3260721)) (node (node (lf 1318945) (lf 8855392018564662329398) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 134703462531098) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 855777391849848858) (lf 15504007331) (lf 15504007331)) (lf 1008905281637974068))) (node (node (node (lf 10000375941) (lf 14630469639) (lf 10000375941) (lf 10000375941)) (node (lf 12349472934) (lf 123158993305676) (lf 12349472934) (lf 12349472934)) (node (lf 99739700883462732043010058) (lf 134701583761450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056439)) (node (node (lf 1433759) (lf 119857237147676) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491191824) (lf 16441884680) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 696403) (lf 1130534361642156102) (lf 696403) (lf 696403)) (lf 3178761)) (node (node (lf 14564139157) (lf 8265096207105371308084) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651826838) (lf 138001058529300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853205) (lf 666609712409772044) (lf 14832853205) (lf 14832853205)) (lf 3342667)) (node (node (lf 12953329821) (lf 8855473083357955145782) (lf 12953329821) (lf 12953329821)) (node (lf 106115691389089) (lf 134702523744288) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273482279) (lf 8191246169420499304480) (lf 57731273482279) (lf 57731273482279)) (lf 954863185621057590))) (node (node (node (lf 1188959098322862084) (lf 1117015861950873696) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 8855446078252865290324) (lf 1417261) (lf 1417261)) (node (lf 5167988748) (lf 134701986414640) (lf 5167988748) (lf 5167988748)) (lf 16712130743)) (node (node (lf 1450129) (lf 98967589650476) (lf 1450129) (lf 1450129)) (node (lf 132504104607889) (lf 134703328296968) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734747664404) (lf 134706147213416) (lf 46734747664404) (lf 46734747664404)) (lf 3326223)) (node (node (lf 18143888236565) (lf 126455917625396) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581241) (lf 1130493676490096662) (lf 1581241) (lf 1581241)) (node (lf 6510338079) (lf 101164465209356) (lf 6510338079) (lf 6510338079)) (lf 918820090991050763)) (node (node (lf 11208532131) (lf 8486457139288823463994) (lf 11208532131) (lf 11208532131)) (node (lf 6644359235) (lf 1130494776941264932) (lf 6644359235) (lf 6644359235)) (node (lf 1071983720075411622) (lf 7453376409769309945894) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 981886982677020730)))) (node (node (node (node (lf 286739) (lf 1026926277485690944) (lf 286739) (lf 286739)) (node (lf 12148056197) (lf 8265096213702441074752) (lf 12148056197) (lf 12148056197)) (node (lf 15369543875) (lf 1103478676869480486) (lf 15369543875) (lf 15369543875)) (node (lf 7584211047) (lf 999903583229689918) (lf 7584211047) (lf 7584211047))) (node (node (lf 112710479126669) (lf 8855211860285916020764) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 1130511271360757822) (lf 7449731143) (lf 7449731143)) (lf 2105589)) (node (node (lf 99516339626131) (lf 9150539918246993887276) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557179428) (lf 1103472078054785036) (lf 3557179428) (lf 3557179428)) (node (lf 8120901717) (lf 93461307146248) (lf 8120901717) (lf 8120901717)) (lf 3227943)) (node (node (lf 4228112411) (lf 8486367065097252634678) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 137998776467478) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321377) (lf 7969849206241004863510) (lf 15101321377) (lf 15101321377)) (lf 11543863340))) (node (node (node (lf 1335443) (lf 1008922873824018516) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 125357211287616) (lf 15503581351) (lf 15503581351)) (node (lf 13893165251) (lf 1130534359494672422) (lf 13893165251) (lf 13893165251)) (node (lf 17248952559) (lf 972886378143219782) (lf 17248952559) (lf 17248952559))) (node (node (lf 81605370723245044590002182) (lf 102265050841116) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 131956697071716) (lf 12819226791) (lf 12819226791)) (node (lf 16175079631) (lf 1130525565414785092) (lf 16175079631) (lf 16175079631)) (lf 17248952513)) (node (node (lf 10671546515) (lf 8855256909476329340980) (lf 10671546515) (lf 10671546515)) (node (lf 34088551858214) (lf 1130525561656688652) (lf 34088551858214) (lf 34088551858214)) (node (lf 50033349713947) (lf 104465953177608) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 53330676293661) (lf 119858981978166) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299327646) (lf 134705073340442) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 55531981545509) (lf 111063023042586) (lf 55531981545509) (lf 55531981545509)) (lf 1035926879670681652))) (node (node (node (lf 13221666949) (lf 1080983766665396314) (lf 13221666949) (lf 13221666949)) (node (lf 32438747488291) (lf 8855464088253328293964) (lf 32438747488291) (lf 32438747488291)) (node (lf 113813212455107) (lf 134702523875376) (lf 113813212455107) (lf 113813212455107)) (lf 2056419)) (node (node (lf 1187857) (lf 8855446047466539712540) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 134701180551176) (lf 12953460911) (lf 12953460911)) (node (lf 680003) (lf 134703731245130) (lf 680003) (lf 680003)) (lf 3293449)) (node (node (lf 118759605059732) (lf 8855392017465150701620) (lf 118759605059732) (lf 118759605059732)) (node (lf 12416639157) (lf 1103490770289606676) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 6272559594774731063308) (lf 15101305037) (lf 15101305037)) (lf 3342697)) (node (node (lf 123708011454621) (lf 9150666024534118629430) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 1103489671583268896) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808365607) (lf 8191210142822503530532) (lf 61029808365607) (lf 61029808365607)) (lf 1008906378532012043))) (node (node (node (lf 1138699) (lf 15301959780) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 8855464092651374805076) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738507) (lf 134702926594110) (lf 14832738507) (lf 14832738507)) (lf 8121024600)) (node (node (lf 1812127763) (lf 7822239236948668891180) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 134703730999304) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 855760899175186440) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277079)) (node (node (lf 17594132414484) (lf 136351522422836) (lf 17594132414484) (lf 17594132414484)) (node (lf 1531963) (lf 1130496975025029142) (lf 1531963) (lf 1531963)) (node (lf 6376087583) (lf 1071957875780075532) (lf 6376087583) (lf 6376087583)) (lf 1035913685531148316)) (node (node (lf 11476983971) (lf 8486484160886587736122) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 138001058660388) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 8781559997477323096102) (lf 62129454243941) (lf 62129454243941)) (lf 12483354682)))) (node (node (node (node (lf 1106053) (lf 12886040640) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 8855392024062220468288) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295867589) (lf 1130507971215212582) (lf 14295867589) (lf 14295867589)) (node (lf 13503521126143398363182) (lf 1071965575314260038) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 6346382602072256233604) (lf 98966515908636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (node (lf 1827023) (lf 1103500668712976446) (lf 1827023) (lf 1827023)) (lf 2007261)) (node (node (lf 12147990677) (lf 123156845821996) (lf 12147990677) (lf 12147990677)) (node (lf 99517816152213) (lf 1103478675124649996) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 122052099129352) (lf 15101272277) (lf 15101272277)) (lf 3162411)) (node (node (lf 6375858207) (lf 112162400469046) (lf 6375858207) (lf 6375858207)) (node (lf 4228341815) (lf 137999715434522) (lf 4228341815) (lf 4228341815)) (node (lf 9445746397716005191840) (lf 8191327228716233981974) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 819754097288069172))) (node (node (node (lf 1089541) (lf 14228217940) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 8855473088855513284672) (lf 11879637157) (lf 11879637157)) (node (lf 1630405) (lf 1103486373719425066) (lf 1630405) (lf 1630405)) (node (lf 811059) (lf 1071967769371410506) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 9150449837458353291292) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 136354877866086) (lf 1450033) (lf 1450033)) (node (lf 16175079629) (lf 1103492972668338246) (lf 16175079629) (lf 16175079629)) (lf 3187075)) (node (node (lf 10805764245) (lf 102266661453876) (lf 10805764245) (lf 10805764245)) (node (lf 101717107859607) (lf 1130485979774369812) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033282596890) (lf 999903577189629960) (lf 50033282596890) (lf 50033282596890)) (lf 3227975)) (node (node (lf 10625756967207516225552) (lf 8486511180285328752694) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1581121) (lf 138004682096666) (lf 1581121) (lf 1581121)) (node (lf 55531914428452) (lf 999903577189629978) (lf 55531914428452) (lf 55531914428452)) (lf 1080962875676033076))) (node (node (node (lf 73735) (lf 1026943869403299936) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 136353133035596) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8043708269824413548682) (lf 1103489672657010736) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859763)) (node (node (lf 2214731785) (lf 8855464061865049227292) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 134701583253512) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1103503968992739416) (lf 14698569923) (lf 14698569923)) (lf 3244301)) (node (node (lf 50031738724379) (lf 8486511179185817124916) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515703) (lf 1103503964429336596) (lf 1515703) (lf 1515703)) (node (lf 14832738461) (lf 7231790286609372577804) (lf 14832738461) (lf 14832738461)) (lf 3309935)) (node (node (lf 1335331) (lf 8265006138411358617658) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 1103492970118201376) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143526567) (lf 855785095410728998) (lf 131407143526567) (lf 131407143526567)) (lf 1035927978913873974))) (node (node (node (lf 614411) (lf 15436177510) (lf 614411) (lf 614411)) (node (lf 26391299260428) (lf 9150621005030519259220) (lf 26391299260428) (lf 26391299260428)) (node (lf 130305886871693) (lf 138001998348358) (lf 130305886871693) (lf 130305886871693)) (lf 141303956299993)) (node (node (lf 14161191059) (lf 7084387488397454164012) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 138003608223752) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834291348) (lf 82465117093896) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244315)) (node (node (lf 88521223348365) (lf 7822257256844736544822) (lf 88521223348365) (lf 88521223348365)) (node (lf 34088820293674) (lf 138001058545686) (lf 34088820293674) (lf 34088820293674)) (node (lf 1008928926708908190) (lf 8191093040436098662420) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1116978477548142603)) (node (node (lf 1351717) (lf 8412724206189379584058) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 1103490771363348516) (lf 14161600707) (lf 14161600707)) (node (lf 1621357445551800420) (lf 8781650069469870669862) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 1080966174479351866))))) (node (node (node (node (node (lf 90117) (lf 981890277923356679) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 126456320278586) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 1103503965503078436) (lf 1613893) (lf 1613893)) (node (lf 16175177933) (lf 8781505956480817807402) (lf 16175177933) (lf 16175177933))) (node (node (lf 24740957921293) (lf 16643981319) (lf 24740957921293) (lf 24740957921293)) (node (lf 792728653582860428) (lf 8486511200076538052698) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886822541) (lf 134705074077790) (lf 130305886822541) (lf 130305886822541)) (lf 1121531563521802424)) (node (node (lf 46732801187861) (lf 105564659515436) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 1103463281961631756) (lf 12550856883) (lf 12550856883)) (node (lf 5570617367) (lf 855766396733407240) (lf 5570617367) (lf 5570617367)) (lf 3244321)) (node (node (lf 990879889489035404) (lf 102266795671606) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1126004372998078634) (lf 1103490770423824406) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 7305658333195195957270) (lf 1843297) (lf 1843297)) (lf 864785695783780396))) (node (node (node (lf 1138823) (lf 1116998268757737483) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 8855419045659984740416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 1130514568285077542) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436039342) (lf 130854232637544) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 139271) (lf 8043600157037493141532) (lf 139271) (lf 139271)) (node (lf 11879702699) (lf 126458870415456) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 138001460822078) (lf 14966972615) (lf 14966972615)) (lf 901182)) (node (node (lf 99516339626117) (lf 126455380754476) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 1103489670241091596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950553) (lf 891803990382395400) (lf 16711950553) (lf 16711950553)) (lf 3178801)) (node (node (lf 14966579351) (lf 8412670160794827784246) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405471) (lf 134702925594650) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789635) (lf 855775192826560538) (lf 15369789635) (lf 15369789635)) (lf 954862086109429812))) (node (node (node (lf 2483134469) (lf 1008926169741606923) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 116561923440716) (lf 101166882275492) (lf 101166882275492)) (node (lf 1663051) (lf 1103500667370799146) (lf 1663051) (lf 1663051)) (lf 2007267)) (node (node (lf 1302663) (lf 8855392004271011168284) (lf 1302663) (lf 1302663)) (node (lf 62126769446929) (lf 134700106678280) (lf 62126769446929) (lf 62126769446929)) (node (lf 16175079569) (lf 134703462809670) (lf 16175079569) (lf 16175079569)) (lf 3293443)) (node (node (lf 14564139159) (lf 9150449850652492824628) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651925158) (lf 1103475377126588436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241098) (lf 999910174259494920) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3244363)) (node (node (lf 15100813471) (lf 8855464076158700388406) (lf 15100813471) (lf 15100813471)) (node (lf 35738289045536) (lf 1130496975696117792) (lf 35738289045536) (lf 35738289045536)) (node (lf 9003074083391570215076) (lf 999917870841004058) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 837769595577647158))) (node (node (node (lf 1368199) (lf 15033524320) (lf 1368199) (lf 1368199)) (node (lf 837765199746654346) (lf 8412724220483030745172) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1679437) (lf 1103500667773452336) (lf 1679437) (lf 1679437)) (lf 2007253)) (node (node (lf 1187981) (lf 136349911810076) (lf 1187981) (lf 1187981)) (node (lf 12953460881) (lf 16845832200) (lf 12953460881) (lf 12953460881)) (node (lf 48933972254741) (lf 138003608305758) (lf 48933972254741) (lf 48933972254741)) (lf 3244303)) (node (node (lf 85232590957989897477251082) (lf 125356405981236) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515701) (lf 137998775828502) (lf 1515701) (lf 1515701)) (node (lf 794719) (lf 666609717644263436) (lf 794719) (lf 794719)) (lf 136348502523915)) (node (node (lf 6644097059) (lf 112162668904506) (lf 6644097059) (lf 6644097059)) (node (lf 4765294659) (lf 134700912672800) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1071957877524906022) (lf 135805189808295) (lf 135805189808295)) (lf 1116992772475125814)))) (node (node (node (node (lf 286727) (lf 1008911876090232843) (lf 286727) (lf 286727)) (node (lf 12148121765) (lf 9150666026733141884986) (lf 12148121765) (lf 12148121765)) (node (lf 11953940565911115702276) (lf 1130534359360454692) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906480301) (lf 891817192172601406) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000833945388945089052676) (lf 1117024658043895920) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 8486529214475047567450) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 134706147819630) (lf 6375989323) (lf 6375989323)) (lf 2105595)) (node (node (lf 10537312403) (lf 8412670155297269645356) (lf 10537312403) (lf 10537312403)) (node (lf 12550824083) (lf 137998104739852) (lf 12550824083) (lf 12550824083)) (node (lf 51682550005782) (lf 999881586956746760) (lf 51682550005782) (lf 51682550005782)) (lf 3195173)) (node (node (lf 4228128799) (lf 8043645207327418089526) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 1103503964563554326) (lf 1564735) (lf 1564735)) (node (lf 6510329888) (lf 972878684648833046) (lf 6510329888) (lf 6510329888)) (lf 1026915282369413164))) (node (node (node (lf 1204363) (lf 13691347020) (lf 1204363) (lf 1204363)) (node (lf 12282290339) (lf 123158187999296) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172895966150788) (lf 134701315325990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856913457) (lf 8781650082664010203198) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 647175) (lf 8855256896282189807644) (lf 647175) (lf 647175)) (node (lf 11745452199) (lf 9150666047623862812768) (lf 11745452199) (lf 11745452199)) (node (lf 16174932173) (lf 1130514570298343492) (lf 16174932173) (lf 16174932173)) (lf 17249018081)) (node (node (lf 7822230220957683957892) (lf 9150666019036560490540) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680279) (lf 1130514566540247052) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 909820588183601160) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 35736342749213) (lf 9150539923744552026166) (lf 35736342749213) (lf 35736342749213)) (node (lf 105015911309471) (lf 138001997414426) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 1071950177184858138) (lf 1876069) (lf 1876069)) (lf 1008905281906409524))) (node (node (node (lf 11074117765) (lf 14630838362) (lf 11074117765) (lf 11074117765)) (node (lf 12349472932) (lf 9150593979034708475980) (lf 12349472932) (lf 12349472932)) (node (lf 12175202411205714526218) (lf 138000118644778) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2023651)) (node (node (lf 1695903) (lf 8855419025868775440412) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333678096) (lf 16844537864) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107603027) (lf 1103500669518282826) (lf 6107603027) (lf 6107603027)) (lf 3211529)) (node (node (lf 14564139169) (lf 8412670159695316156468) (lf 14564139169) (lf 14564139169)) (node (lf 9076653868811560468630) (lf 1103486372243030036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 5903624713299868942348) (lf 14832853197) (lf 14832853197)) (lf 3277145)) (node (node (lf 15100813469) (lf 9150620988537844842550) (lf 15100813469) (lf 15100813469)) (node (lf 106115691323553) (lf 138001058627616) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616135) (lf 8191327234213792120864) (lf 61029942616135) (lf 61029942616135)) (lf 981884780365135879))) (node (node (node (lf 1188959098322862084) (lf 1117015860944044043) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 9150593983432754987092) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336164282380) (lf 138000521297968) (lf 42336164282380) (lf 42336164282380)) (lf 16577781943)) (node (node (lf 1204243) (lf 8855247897879028072492) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 138001863180296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48384216432660) (lf 138004682096744) (lf 48384216432660) (lf 48384216432660)) (lf 3195157)) (node (node (lf 18143888236557) (lf 8855473082258443518004) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 1103473178237517846) (lf 16711688377) (lf 16711688377)) (node (lf 6376087631) (lf 1071933684510310412) (lf 6376087631) (lf 6376087631)) (lf 954848892238331932)) (node (node (lf 11476967587) (lf 116560715481146) (lf 11476967587) (lf 11476967587)) (node (lf 5570650179) (lf 1130496975964553252) (lf 5570650179) (lf 5570650179)) (node (lf 1108012517094375590) (lf 7969885243834116915238) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1026922978950807610)))) (node (node (node (node (lf 548883) (lf 1035933476472012864) (lf 548883) (lf 548883)) (node (lf 15369412773) (lf 8412670166292385923136) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289283) (lf 1130500274633703462) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584211023) (lf 972886383511928902) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 9150359765465805717532) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 8855473103149164445786) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1103490773108179006) (lf 7449862223) (lf 7449862223)) (lf 2105581)) (node (node (lf 117108525670547) (lf 119858310889516) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557179412) (lf 1130493675819008012) (lf 3557179412) (lf 3557179412)) (node (lf 8120967257) (lf 104457765601288) (lf 8120967257) (lf 8120967257)) (lf 3260711)) (node (node (lf 6375596059) (lf 105565330604086) (lf 6375596059) (lf 6375596059)) (node (lf 4362592311) (lf 1130534358420930582) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490593) (lf 8191210135125922136086) (lf 141302345490593) (lf 141302345490593)) (lf 1116987273641295879))) (node (node (node (lf 1597587) (lf 1026937272333533268) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 8855464081656258527296) (lf 15503646887) (lf 15503646887)) (node (lf 15503777987) (lf 1130500274902138922) (lf 15503777987) (lf 15503777987)) (node (lf 16175194289) (lf 8781623065464292442182) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187979) (lf 8043645193033766928412) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (node (lf 1843405) (lf 134703328591940) (lf 1843405) (lf 1843405)) (lf 17248821441)) (node (node (lf 12282159251) (lf 7084387492795500675124) (lf 12282159251) (lf 12282159251)) (node (lf 34088551858198) (lf 134699570495500) (lf 34088551858198) (lf 34088551858198)) (node (lf 51683154083914) (lf 108863999754248) (lf 51683154083914) (lf 51683154083914)) (lf 3195205)) (node (node (lf 10625612834976808796176) (lf 8855419040162426601526) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 864796144299262110) (lf 138003608223770) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139018789) (lf 122058139484186) (lf 57731139018789) (lf 57731139018789)) (lf 12080701492))) (node (node (node (lf 13221798021) (lf 1117012562409111559) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 9150611993433217990732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416455883) (lf 138001058758704) (lf 120410416455883) (lf 120410416455883)) (lf 2056403)) (node (node (lf 1140957193) (lf 9150593952646429409308) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 137999715434504) (lf 16174686383) (lf 16174686383)) (node (lf 14698586323) (lf 138002266128458) (lf 14698586323) (lf 14698586323)) (lf 3326217)) (node (node (lf 118759605141654) (lf 9150539922645040398388) (lf 118759605141654) (lf 118759605141654)) (node (lf 12953526455) (lf 1130512368053829652) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 6493920523659648335884) (lf 15101304989) (lf 15101304989)) (lf 3211631)) (node (node (lf 12953329809) (lf 7527136375461634375738) (lf 12953329809) (lf 12953329809)) (node (lf 141300197695649) (lf 1130511269347491872) (lf 141300197695649) (lf 141300197695649)) (node (lf 56631493189671) (lf 8781505953182282924068) (lf 56631493189671) (lf 56631493189671)) (lf 1008906381418037302))) (node (node (node (lf 106507) (lf 1117018060974129252) (lf 106507) (lf 106507)) (node (lf 26391299309604) (lf 9150611997831264501844) (lf 26391299309604) (lf 26391299309604)) (node (lf 13758980237) (lf 138001461477438) (lf 13758980237) (lf 13758980237)) (lf 991336)) (node (node (lf 3422773267) (lf 8264961094718503436332) (lf 3422773267) (lf 3422773267)) (node (lf 3959873587) (lf 138002265882632) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 999876089398525960) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293463)) (node (node (lf 17594132414476) (lf 9150666023434607001652) (lf 17594132414476) (lf 17594132414476)) (node (lf 34638576115739) (lf 1103478675795738646) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025195727) (lf 7231979437793722482700) (lf 123710025195727) (lf 123710025195727)) (lf 10469212171)) (node (node (lf 12013887651) (lf 119859250413626) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1103486373316771876) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 8191327237512327004198) (lf 66527500755045) (lf 66527500755045)) (lf 12482723851)))) (node (node (node (node (lf 1138821) (lf 1080969472745799744) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 9150539929242110165056) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369609413) (lf 1103489671985922086) (lf 15369609413) (lf 15369609413)) (node (lf 132507192058031) (lf 999917876880851032) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7526974222789667537028) (lf 8855247889082935050268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8486529217773582450784) (lf 7449468971) (lf 7449468971)) (node (lf 1958095) (lf 1130522266477199422) (lf 1958095) (lf 1958095)) (lf 1941725)) (node (node (lf 14295474325) (lf 9150593961442522431532) (lf 14295474325) (lf 14295474325)) (node (lf 101716973625493) (lf 1130500272888872972) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272277) (lf 999887084514967560) (lf 15101272277) (lf 15101272277)) (lf 3195179)) (node (node (lf 10805829783) (lf 8855355989767643299894) (lf 10805829783) (lf 10805829783)) (node (lf 4228341791) (lf 137999849668634) (lf 4228341791) (lf 4228341791)) (node (lf 1859683) (lf 972859989864153110) (lf 1859683) (lf 1859683)) (lf 837768490630152203))) (node (node (node (lf 872488965) (lf 1080980467862077524) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 131954281152576) (lf 12416508069) (lf 12416508069)) (node (lf 14564253893) (lf 1130507971483648042) (lf 14564253893) (lf 14564253893)) (node (lf 679987) (lf 1071975465952804952) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 112160655638556) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 9150666050922397696102) (lf 62126769446959) (lf 62126769446959)) (node (lf 16174915729) (lf 1130514570432561222) (lf 16174915729) (lf 16174915729)) (lf 3195139)) (node (node (lf 12416376981) (lf 7822284277342989189172) (lf 12416376981) (lf 12416376981)) (node (lf 105015642742935) (lf 1103472078591655956) (lf 105015642742935) (lf 105015642742935)) (node (lf 423388398255423514) (lf 1071961172301299720) (lf 423388398255423514) (lf 423388398255423514)) (lf 3293511)) (node (node (lf 10805829789) (lf 123157516910646) (lf 10805829789) (lf 10805829789)) (node (lf 35738356162593) (lf 1103472079396962336) (lf 35738356162593) (lf 35738356162593)) (node (lf 57181383196708) (lf 1071961172301299738) (lf 57181383196708) (lf 57181383196708)) (lf 1116991672695062580))) (node (node (node (lf 188423) (lf 1026943867054456843) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 9150666036628746534988) (lf 102816082665643) (lf 102816082665643)) (node (lf 927853687049044106) (lf 1103490772168654896) (lf 927853687049044106) (lf 927853687049044106)) (lf 1728691)) (node (node (lf 3288473609) (lf 9150611967044938924060) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 138000118136840) (lf 16174686381) (lf 16174686381)) (node (lf 14698569875) (lf 1130525566756962392) (lf 14698569875) (lf 14698569875)) (lf 3260685)) (node (node (lf 50031738740763) (lf 123157382692916) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 1130525562193559572) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (lf 3342703)) (node (node (lf 2617548835) (lf 8412580091001303466042) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231119008) (lf 1130514567882424352) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 127008828350631) (lf 891813892429758502) (lf 127008828350631) (lf 127008828350631)) (lf 1035927979182309430))) (node (node (node (lf 1155211) (lf 1117019160485757030) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 131955623329876) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738501) (lf 134703731900490) (lf 14832738501) (lf 14832738501)) (lf 141303956054201)) (node (node (lf 12013723795) (lf 8043618180232095678508) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 16442523656) (lf 12282405043) (lf 12282405043)) (node (lf 6376071239) (lf 720658405899026440) (lf 6376071239) (lf 6376071239)) (lf 3277083)) (node (node (lf 87971467526284) (lf 8043618185729653817398) (lf 87971467526284) (lf 87971467526284)) (node (lf 34088820293658) (lf 1103486372377247766) (lf 34088820293658) (lf 34088820293658)) (node (lf 123160269373598) (lf 101165136298006) (lf 123160269373598) (lf 123160269373598)) (lf 810742500255236140)) (node (node (lf 55528894341157) (lf 123157785346106) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 1130512369127571492) (lf 15235342531) (lf 15235342531)) (node (lf 1621361843598311524) (lf 855785095679164458) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 1116994971229945914))))) (node (node (node (node (node (lf 155653) (lf 981890277923356683) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 9150620990736868098106) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 1130525563267301412) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 8781541985277836836906) (lf 16175177901) (lf 16175177901))) (node (node (lf 42333143932933) (lf 16644104312) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062946280693907620) (lf 123159932829786) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 138003608961118) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153058410180837560)) (node (node (lf 46732801122309) (lf 9150449846254446313516) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 1130484879725854732) (lf 12282388643) (lf 12282388643)) (node (lf 6375923735) (lf 882787994900283400) (lf 6375923735) (lf 6375923735)) (lf 3277089)) (node (node (lf 1302559) (lf 9150422830154240180278) (lf 1302559) (lf 1302559)) (node (lf 137451705688242) (lf 1130512368188047382) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332690018337) (lf 855785094336987158) (lf 53332690018337) (lf 53332690018337)) (lf 1008900880973791239))) (node (node (node (lf 1204359) (lf 1116998270033264704) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 9150566950839874437184) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 1103500667102363686) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317645164718) (lf 7969885257028256448574) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253969) (lf 8412535038512355262492) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 8855473106447699329120) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1103512763341062206) (lf 16040714439) (lf 16040714439)) (lf 770110)) (node (node (lf 117108525670533) (lf 9150620983040286703660) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296204436) (lf 1103490769752735756) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1843417) (lf 1071947978161569800) (lf 1843417) (lf 1843417)) (lf 3211569)) (node (node (lf 14966841503) (lf 8486457137089800208438) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 138001460477978) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789603) (lf 999890383049900058) (lf 15369789603) (lf 15369789603)) (lf 954862086377865268))) (node (node (node (lf 4630618117) (lf 1008926172627337306) (lf 4630618117) (lf 4630618117)) (node (lf 11812520100) (lf 9150539935839179931724) (lf 11812520100) (lf 11812520100)) (node (lf 50033081294923) (lf 1103503965905731626) (lf 50033081294923) (lf 50033081294923)) (lf 2007251)) (node (node (lf 1433735) (lf 9150539909450900865052) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 134700240912392) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080987069697327248) (lf 138001997692998) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3318163)) (node (node (lf 12416458901) (lf 112162266251316) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925142) (lf 1103478675661520916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868874) (lf 999917870841004040) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260747)) (node (node (lf 123708011454623) (lf 9150611981338590085174) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362469408) (lf 1103478676466827296) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820014244) (lf 1071978764487606298) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 864791188308672523))) (node (node (node (lf 1630343) (lf 1080987063388209163) (lf 1630343) (lf 1630343)) (node (lf 837764100167843978) (lf 8486511196778003169364) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 1103503966308384816) (lf 42336231399437) (lf 42336231399437)) (lf 2007221)) (node (node (lf 11879587985) (lf 9150666010240467468316) (lf 11879587985) (lf 11879587985)) (node (lf 16174817457) (lf 134702925594632) (lf 16174817457) (lf 16174817457)) (node (lf 48384216547396) (lf 1103512765488545886) (lf 48384216547396) (lf 48384216547396)) (lf 3260687)) (node (node (lf 85232590957989897410068490) (lf 8855464075059188760628) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 1103469879702585366) (lf 16711622837) (lf 16711622837)) (node (lf 6510338079) (lf 8781316788803793485836) (lf 6510338079) (lf 6510338079)) (lf 819740903148535836)) (node (node (lf 3422904355) (lf 8265096210403906191418) (lf 3422904355) (lf 3422904355)) (node (lf 5033730115) (lf 137999447556128) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846534) (lf 8191210143922015158310) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 864793387331960843)))) (node (node (node (node (lf 286731) (lf 1008911878976176192) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 8265060184905422045248) (lf 11611185285) (lf 11611185285)) (node (lf 13758931139) (lf 1103475378334548006) (lf 13758931139) (lf 13758931139)) (node (lf 1080994217999302828) (lf 909831590682116158) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 81000834017446539126980612) (lf 1117024658312331376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 138004682702958) (lf 7449731147) (lf 7449731147)) (lf 2056429)) (node (node (lf 12147925139) (lf 116559775957036) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 1103469879031496716) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1071939182068416520) (lf 1777753) (lf 1777753)) (lf 3162407)) (node (node (lf 6375612447) (lf 8265006136212335362102) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244535) (lf 1130525562327777302) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510280736) (lf 999900282413105174) (lf 6510280736) (lf 6510280736)) (lf 1035922481624170540))) (node (node (node (lf 1335435) (lf 1117004867103031372) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 9150593972437638709312) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 137999850209318) (lf 1630279) (lf 1630279)) (node (lf 7584202856) (lf 909835983359918150) (lf 7584202856) (lf 7584202856))) (node (node (lf 647199) (lf 7084387479601361141788) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 126459138850916) (lf 12819226795) (lf 12819226795)) (node (lf 1843407) (lf 1103500669115629636) (lf 1843407) (lf 1843407)) (lf 17249018049)) (node (node (lf 1237015) (lf 7527091336166825705524) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 1103500665357533196) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905947) (lf 999892582073188360) (lf 52232909905947) (lf 52232909905947)) (lf 3244351)) (node (node (lf 53330676293663) (lf 8265123229802647207990) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084410014100092207262) (lf 138002265882650) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731139264581) (lf 101166881308698) (lf 57731139264581) (lf 57731139264581)) (lf 1026919680147488820))) (node (node (node (lf 13221601413) (lf 14630469643) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8486529206778466173004) (lf 1400875) (lf 1400875)) (node (lf 12175256455500821782538) (lf 1103512761998884906) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 2023635)) (node (node (lf 1695919) (lf 9150566931048665137180) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 134700912082952) (lf 11879702701) (lf 11879702701)) (node (lf 5704933395) (lf 1103503968053215306) (lf 5704933395) (lf 5704933395)) (lf 3227913)) (node (node (lf 101165808402580) (lf 8486457135990288580660) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115288719541) (lf 1130507970007253012) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853149) (lf 6051198665889813790732) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 106113677893777) (lf 131953610063926) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 1103486373048336416) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616103) (lf 8191147092427720228900) (lf 61029942616103) (lf 61029942616103)) (lf 981884783653765174))) (node (node (node (lf 145136138895364) (lf 1117015862219309152) (lf 145136138895364) (lf 145136138895364)) (node (lf 26941055131661) (lf 8486529211176512684116) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167939596) (lf 1103512762401538096) (lf 5167939596) (lf 5167939596)) (lf 136356019617974)) (node (node (lf 1543675923) (lf 9150395803058917769260) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 134703462531080) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 666609712007053320) (lf 117112149942421) (lf 117112149942421)) (lf 3162391)) (node (node (lf 15944730714125) (lf 9150620987438333214772) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 1130494776001740822) (lf 16711688377) (lf 16711688377)) (node (lf 778331) (lf 855785093665898508) (lf 778331) (lf 778331)) (lf 1008892084880637963)) (node (node (lf 12013838499) (lf 8855392020763685584954) (lf 12013838499) (lf 12013838499)) (node (lf 6644392003) (lf 1103478676735262756) (lf 6644392003) (lf 6644392003)) (node (lf 1108016365720617126) (lf 8191246172719034187814) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1035930178205564986)))) (node (node (node (node (lf 548899) (lf 1035933476740448320) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 8486457142587358347328) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311491) (lf 138001058676774) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584210991) (lf 999907981276201030) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552835717) (lf 6715425576528734748700) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 9150621008329054142554) (lf 7449485359) (lf 7449485359)) (node (lf 1695947) (lf 1130512370872401982) (lf 1695947) (lf 1695947)) (lf 2105565)) (node (node (lf 117110136283283) (lf 9150566939844758159404) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140413874196) (lf 1130494775330652172) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769429) (lf 108856348983304) (lf 66526963769429) (lf 66526963769429)) (lf 3309863)) (node (node (lf 4228112407) (lf 9150449851752004452406) (lf 4228112407) (lf 4228112407)) (node (lf 4362592287) (lf 134700912082970) (lf 4362592287) (lf 4362592287)) (node (lf 15101304993) (lf 891795196571336726) (lf 15101304993) (lf 15101304993)) (lf 1116987274648551468))) (node (node (node (lf 1597603) (lf 1035944471588290644) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 9150611986836148224064) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503843527) (lf 134702523826218) (lf 15503843527) (lf 15503843527)) (node (lf 1153054011731837104) (lf 999907975907491910) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187975) (lf 8265006121918684200988) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 9150666049822886068324) (lf 16040583343) (lf 16040583343)) (node (lf 1974477) (lf 1103512763743715396) (lf 1974477) (lf 1974477)) (lf 1157561459784024256)) (node (node (lf 12282224791) (lf 7822257255745224917044) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 1103512759985618956) (lf 105015777091751) (lf 105015777091751)) (node (lf 51683154083866) (lf 118759604551688) (lf 51683154083866) (lf 51683154083866)) (lf 3162439)) (node (node (lf 10625756950164884652048) (lf 9150566945342316298294) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 864796144030826654) (lf 16442523674) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57181383442500) (lf 891817184522125338) (lf 57181383442500) (lf 57181383442500)) (lf 12080021515))) (node (node (node (lf 882795696851353733) (lf 1117012562409111563) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 10994466657705893576714) (lf 8855473095452583051340) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410282221763) (lf 1103486374122078256) (lf 120410282221763) (lf 120410282221763)) (lf 2056371)) (node (node (lf 2214731789) (lf 8486529180390187106332) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 134701314785288) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916739) (lf 1103512764146368586) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 118759605141652) (lf 119858847760436) (lf 118759605141652) (lf 118759605141652)) (node (lf 12953526455) (lf 1103492969312894996) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 828743704692031500) (lf 14832804045) (lf 14832804045)) (lf 3244399)) (node (node (lf 15101075617) (lf 7822284280641524072506) (lf 15101075617) (lf 15101075617)) (node (lf 141300197630113) (lf 1103490771094913056) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029808136231) (lf 7305676356389798494246) (lf 61029808136231) (lf 61029808136231)) (lf 1026920779659116598))) (node (node (node (lf 221195) (lf 1117018061242564708) (lf 221195) (lf 221195)) (node (lf 26391299309580) (lf 126458065109076) (lf 26391299309580) (lf 26391299309580)) (node (lf 130305886871749) (lf 134703329247300) (lf 130305886871749) (lf 130305886871749)) (lf 991320)) (node (node (lf 5570256915) (lf 100067101294636) (lf 5570256915) (lf 5570256915)) (node (lf 3691405347) (lf 134704670638088) (lf 3691405347) (lf 3691405347)) (node (lf 9002984002601856041108) (lf 675621309442588680) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162395)) (node (node (lf 15944663597068) (lf 7084387493895012302902) (lf 15944663597068) (lf 15944663597068)) (node (lf 34638576050203) (lf 1130500273559961622) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 7305766414088694906892) (lf 123710025195679) (lf 123710025195679)) (lf 10470121500)) (node (node (lf 15235113123) (lf 8855419042361449857082) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 1130507971080994852) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642343) (lf 8781623047872106397734) (lf 66528037642343) (lf 66528037642343)) (lf 12483387450)))) (node (node (node (node (lf 1204357) (lf 1080969471201902603) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 8265123235300205346880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674949) (lf 1130511269750145062) (lf 15369674949) (lf 15369674949)) (node (lf 131957436235982) (lf 118759604682840) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7527046280383705464964) (lf 6863008536317934354460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 1103503967247908926) (lf 13893198023) (lf 13893198023)) (lf 1153058959936815324)) (node (node (lf 12147925125) (lf 125355869110316) (lf 12147925125) (lf 12147925125)) (node (lf 1098979476296319140) (lf 134702523580428) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711885013) (lf 855774093314916360) (lf 16711885013) (lf 16711885013)) (lf 3244331)) (node (node (lf 12819112095) (lf 9150503894947532996662) (lf 12819112095) (lf 12819112095)) (node (lf 96111964126363120197550110) (lf 138000118136858) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 8781623039076013375510) (lf 6913040483) (lf 6913040483)) (lf 837768496066019380))) (node (node (node (lf 1409359877) (lf 1117009264881107028) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 136352327729216) (lf 12416589991) (lf 12416589991)) (node (lf 1777863) (lf 1130511270018580522) (lf 1777863) (lf 1777863)) (node (lf 6577340466) (lf 1071978764487688286) (lf 6577340466) (lf 6577340466))) (node (node (lf 1302667) (lf 9150503880653881835548) (lf 1302667) (lf 1302667)) (node (lf 35737416605713) (lf 136355548954736) (lf 35737416605713) (lf 35737416605713)) (node (lf 1974497) (lf 1103500669249847366) (lf 1974497) (lf 1974497)) (lf 3219847)) (node (node (lf 14563860629) (lf 8043645206227906461748) (lf 14563860629) (lf 14563860629)) (node (lf 135802505322663) (lf 1130493676355878932) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675210) (lf 909835981346619400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3342663)) (node (node (lf 106113677910173) (lf 8855446061760190873654) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738289045536) (lf 1130493677161185312) (lf 35738289045536) (lf 35738289045536)) (node (lf 1099008066820260036) (lf 999907975236206618) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1116991671687872523))) (node (node (node (lf 319495) (lf 1035951068658057312) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 8265123246295321624660) (lf 102815948431523) (lf 102815948431523)) (node (lf 981897982156300426) (lf 1130512369932877872) (lf 981897982156300426) (lf 981897982156300426)) (lf 9224480056518695862450)) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 134701985955848) (lf 106114751766673) (lf 106114751766673)) (node (lf 981901281160872082) (lf 134704670769240) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293453)) (node (node (lf 50031738707987) (lf 8855446060660679245876) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 134700107366420) (lf 16711622839) (lf 16711622839)) (node (lf 6510338139) (lf 7453151215494289850380) (lf 6510338139) (lf 6510338139)) (lf 3252619)) (node (node (lf 2885984291) (lf 8486367067296275890234) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231053472) (lf 1103500666699710496) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 135805726941383) (lf 909828290939273254) (lf 135805726941383) (lf 135805726941383)) (lf 12214951990))) (node (node (node (lf 1400971) (lf 1117019160754192486) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 136353669906516) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906480325) (lf 138002266783818) (lf 15906480325) (lf 15906480325)) (lf 1153058410315284696)) (node (node (lf 14161207443) (lf 102266124582956) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 16845176840) (lf 12550840499) (lf 12550840499)) (node (lf 6376071191) (lf 765694402843820040) (lf 6376071191) (lf 6376071191)) (lf 3293467)) (node (node (lf 120957017759892) (lf 8264979114614571089974) (lf 120957017759892) (lf 120957017759892)) (node (lf 34088820228122) (lf 1130507970141470742) (lf 34088820228122) (lf 34088820228122)) (node (lf 1008928926708908190) (lf 855766396733440022) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 837764092583575563)) (node (node (lf 10773132750418740527108) (lf 8486529196882861523002) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161633475) (lf 1103492970386636836) (lf 14161633475) (lf 14161633475)) (node (lf 1621361844068098150) (lf 1071957877793341482) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1116994971498381370))))) (node (node (node (node (node (lf 286725) (lf 981890281211904064) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 131953878499386) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953868503918561476612) (lf 134701181108260) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676941) (lf 1071957878195994672) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 16643981323) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 8855446081551400173658) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 16443179112) (lf 1695823) (lf 1695823)) (lf 2056411)) (node (node (lf 10182981046450943836164) (lf 112161729380396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 1130485979237498892) (lf 12282388627) (lf 12282388627)) (node (lf 51682952757270) (lf 909809593067159560) (lf 51682952757270) (lf 51682952757270)) (lf 3293473)) (node (node (lf 2214846491) (lf 7527136373262611120182) (lf 2214846491) (lf 2214846491)) (node (lf 137451705688234) (lf 1130514567211335702) (lf 137451705688234) (lf 137451705688234)) (node (lf 6510329944) (lf 891813891356016662) (lf 6510329944) (lf 6510329944)) (lf 1008900880973791243))) (node (node (node (lf 1335431) (lf 1035940073810214988) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 8412724209487914467392) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311429) (lf 1103503965637296166) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 8191246185913173721150) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385041) (lf 8486322014807327686684) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 131956428636256) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1130534361105285182) (lf 16040845519) (lf 16040845519)) (lf 7382745150)) (node (node (lf 117110136348821) (lf 131952938975276) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 1130512367516958732) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 101166478606344) (lf 16711950553) (lf 16711950553)) (lf 3244337)) (node (node (lf 999903581619609750) (lf 116560447045686) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115691372703) (lf 138001863180314) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 101166478606362) (lf 15504007363) (lf 15504007363)) (lf 981883684142137396))) (node (node (node (lf 4630814725) (lf 1035947770123173978) (lf 4630814725) (lf 4630814725)) (node (lf 12349391012) (lf 9150566957436944203852) (lf 12349391012) (lf 12349391012)) (node (lf 50032947060803) (lf 1130525563669954602) (lf 50032947060803) (lf 50032947060803)) (lf 2007219)) (node (node (lf 1695879) (lf 8265123215508996046876) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 137998775795720) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 1103512763877933126) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 14563942549) (lf 8855355988668131672116) (lf 14563942549) (lf 14563942549)) (node (lf 9076626847213796245654) (lf 134702523645972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305051) (lf 5534689831825006821388) (lf 15101305051) (lf 15101305051)) (lf 3293515)) (node (node (lf 10805813393) (lf 126456051843126) (lf 10805813393) (lf 10805813393)) (node (lf 106115691389105) (lf 1130500274231050272) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 8191093047033168429088) (lf 1892455) (lf 1892455)) (lf 864791193341919286))) (node (node (node (lf 1188959098322862084) (lf 1080987065200279648) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 837765199679471754) (lf 123159530176596) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167988804) (lf 1130525564072607792) (lf 5167988804) (lf 5167988804)) (lf 16712130791)) (node (node (lf 1319057) (lf 6715425585324827770924) (lf 1319057) (lf 1319057)) (node (lf 16174686353) (lf 138001460477960) (lf 16174686353) (lf 16174686353)) (node (lf 48384216547348) (lf 1130534363252768862) (lf 48384216547348) (lf 48384216547348)) (lf 3293455)) (node (node (lf 1286173) (lf 9150611980239078457396) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 1130491477466808342) (lf 16711622837) (lf 16711622837)) (node (lf 6510338127) (lf 765688905285713932) (lf 6510338127) (lf 6510338127)) (lf 864776894657298443)) (node (node (lf 6644129827) (lf 8412670162993851039802) (lf 6644129827) (lf 6644129827)) (node (lf 5033746499) (lf 1130534359092019232) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 8781505954281794551846) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 864793392365174842)))) (node (node (node (node (lf 548875) (lf 1026926277217255488) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 9150503900445091135552) (lf 15369347237) (lf 15369347237)) (node (lf 14295802051) (lf 1130496976098770982) (lf 14295802051) (lf 14295802051)) (node (lf 1957999) (lf 972881985465417790) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 9150612001129799385178) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 1103489673596534846) (lf 6375989319) (lf 6375989319)) (lf 2056413)) (node (node (lf 14295408787) (lf 8855392013067104190508) (lf 14295408787) (lf 14295408787)) (node (lf 29140413874196) (lf 1130491476795719692) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510288981) (lf 91262015455240) (lf 6510288981) (lf 6510288981)) (lf 3211559)) (node (node (lf 2080595991) (lf 8412580088802280210486) (lf 2080595991) (lf 2080595991)) (node (lf 4362592315) (lf 134700241584150) (lf 4362592315) (lf 4362592315)) (node (lf 15101321433) (lf 7305766419586253045782) (lf 15101321433) (lf 15101321433)) (lf 11543085067))) (node (node (node (lf 1597579) (lf 981901273039798279) (lf 1597579) (lf 1597579)) (node (lf 12282355879) (lf 8486529200181396406336) (lf 12282355879) (lf 12282355879)) (node (lf 12027736546106338197510) (lf 1103512761730449446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584202800) (lf 8781560015069509140550) (lf 7584202800) (lf 7584202800))) (node (node (lf 647215) (lf 8043618171436002656284) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 9150621013826612281444) (lf 16040452267) (lf 16040452267)) (node (lf 1974479) (lf 1103503967650562116) (lf 1974479) (lf 1974479)) (lf 17248952545)) (node (node (lf 10256632915856606773254) (lf 100067638165556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 1103503963892465676) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 855780690384781320) (lf 52232909840411) (lf 52232909840411)) (lf 3277119)) (node (node (lf 53328528777233) (lf 8486484158687564480566) (lf 53328528777233) (lf 53328528777233)) (node (lf 864796144299327662) (lf 134704670638106) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 57731139264549) (lf 104465953177626) (lf 57731139264549) (lf 57731139264549)) (lf 1026919680415924276))) (node (node (node (lf 11074183301) (lf 14630871130) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 125358016593996) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500754599946) (lf 1130534359763107882) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023603)) (node (node (lf 7600842271574581133446) (lf 123155772080156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 137999446966280) (lf 132503030849709) (lf 132503030849709)) (node (lf 745555) (lf 1130525565817438282) (lf 745555) (lf 745555)) (lf 3260681)) (node (node (lf 118757994446996) (lf 116560312827956) (lf 118757994446996) (lf 118757994446996)) (node (lf 12416639157) (lf 1103489670777962516) (lf 12416639157) (lf 12416639157)) (node (lf 15101305045) (lf 6124985642184786214924) (lf 15101305045) (lf 15101305045)) (lf 3309929)) (node (node (lf 123705863938193) (lf 136351656640566) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 1130507970812559392) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 7231979450987862016036) (lf 57731273252903) (lf 57731273252903)) (lf 1008906381149601846))) (node (node (node (lf 145136608681990) (lf 15301640203) (lf 145136608681990) (lf 145136608681990)) (node (lf 24741897609229) (lf 125358553464916) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980293) (lf 1130534360165761072) (lf 13758980293) (lf 13758980293)) (lf 2039929)) (node (node (lf 1812111379) (lf 6863008545114027376684) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 138001997414408) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 675616911396012040) (lf 121510330671253) (lf 121510330671253)) (lf 3227927)) (node (node (lf 18143888187405) (lf 131953475846196) (lf 18143888187405) (lf 18143888187405)) (node (lf 2039993) (lf 1103475377260806166) (lf 2039993) (lf 2039993)) (node (lf 6376087631) (lf 972878683977744396) (lf 6376087631) (lf 6376087631)) (lf 1026906486276390940)) (node (node (lf 15235063971) (lf 9150539925943575281722) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 1130500274499485732) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 909818391173873702) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12482723847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426187) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 116561118134336) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182403) (lf 1103486373450989606) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449927727) (lf 108864000032838) (lf 7449927727) (lf 7449927727))) (node (node (lf 112711552966797) (lf 8043591149838238384156) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 131956025983066) (lf 3154468903) (lf 3154468903)) (node (lf 1695943) (lf 1130514569895690302) (lf 1695943) (lf 1695943)) (lf 2007277)) (node (node (lf 10537312389) (lf 8412724198492798189612) (lf 10537312389) (lf 10537312389)) (node (lf 3557064724) (lf 1130496974353940492) (lf 3557064724) (lf 3557064724)) (node (lf 1549304248956297300) (lf 111055640674312) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3326247)) (node (node (lf 6375596055) (lf 7822338321638029361206) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 137999446966298) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821409) (lf 8781541974282720559126) (lf 17248821409) (lf 17248821409)) (lf 1116987274916986924))) (node (node (node (lf 7158066364012550996100) (lf 14228185172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 126456722931776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 138001058709546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811091) (lf 8781650087062056714310) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 105563585773596) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 131956831289446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679505) (lf 1130534361507938372) (lf 1679505) (lf 1679505)) (lf 3162371)) (node (node (lf 819742003734659206) (lf 8043618184630142189620) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 1130534357749841932) (lf 105015777091735) (lf 105015777091735)) (node (lf 51683154018330) (lf 909831583300042760) (lf 51683154018330) (lf 51683154018330)) (lf 3211591)) (node (node (lf 87046201075363972919820304) (lf 8412724203990356328502) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 860289795624386718) (lf 16845176858) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57181383442468) (lf 909831583300042778) (lf 57181383442468) (lf 57181383442468)) (lf 12080734260))) (node (node (node (lf 1105927) (lf 1117012563684425818) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833034) (lf 9150621000632472748108) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 120410416439491) (lf 1130507971886301232) (lf 120410416439491) (lf 120410416439491)) (lf 1859795)) (node (node (lf 3288473613) (lf 125354795368476) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 137999849668616) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 1130534361910591562) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 50029725442067) (lf 8412724202890844700724) (lf 50029725442067) (lf 50029725442067)) (node (lf 136902151184567) (lf 1130514567077117972) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 7010429357724455305228) (lf 14832803997) (lf 14832803997)) (lf 3285391)) (node (node (lf 8265006124671624773776) (lf 8043645209526441345082) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869299194036617376) (lf 1130512368859136032) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526599) (lf 8781415882289246978086) (lf 131407143526599) (lf 131407143526599)) (lf 1026920779927552054))) (node (node (node (lf 352267) (lf 15435874315) (lf 352267) (lf 352267)) (node (lf 24741830492172) (lf 8855473099850629562452) (lf 24741830492172) (lf 24741830492172)) (node (lf 112713566560397) (lf 134703463465030) (lf 112713566560397) (lf 112713566560397)) (lf 8121024600)) (node (node (lf 10134659219) (lf 8855256905078282829868) (lf 10134659219) (lf 10134659219)) (node (lf 3959840803) (lf 134705073340424) (lf 3959840803) (lf 3959840803)) (node (lf 9003002017000365523092) (lf 999880487445102600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195163)) (node (node (lf 17594132365324) (lf 7527109351664846848054) (lf 17594132365324) (lf 17594132365324)) (node (lf 32439015923739) (lf 134702523662358) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373646) (lf 8191327223218675843084) (lf 123160269373646) (lf 123160269373646)) (lf 1116978478555529244)) (node (node (lf 8338730055520019054755) (lf 9150566947541339553850) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 1103489671851704356) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 999890383721447462) (lf 66528037642341) (lf 66528037642341)) (lf 1080966172666970123)))) (node (node (node (node (lf 1335429) (lf 1080969473014235200) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 8486484164185122619456) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 1103490771497566246) (lf 14295801989) (lf 14295801989)) (node (lf 131957436235950) (lf 122058139566174) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7527046286980976582794) (lf 7084369465202851627036) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 8855464099248444571744) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 1130525565012131902) (lf 14966972619) (lf 14966972619)) (lf 7449862207)) (node (node (lf 14295408773) (lf 8855464070661142249516) (lf 14295408773) (lf 14295408773)) (node (lf 1098979476296319124) (lf 138001058463756) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777877) (lf 999889283538255880) (lf 1777877) (lf 1777877)) (lf 3260715)) (node (node (lf 14966595743) (lf 8043735279319965663286) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405495) (lf 138000520839194) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778806339) (lf 101166075904026) (lf 6778806339) (lf 6778806339)) (lf 864790088797028363))) (node (node (node (lf 2483101701) (lf 1117009263874179083) (lf 2483101701) (lf 2483101701)) (node (lf 12416589989) (lf 9150666030031676768320) (lf 12416589989) (lf 12416589989)) (node (lf 1777861) (lf 1130512369530224682) (lf 1777861) (lf 1777861)) (lf 2023669)) (node (node (lf 1433739) (lf 8265096193911231774748) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 134699569741832) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843345) (lf 1103503967784779846) (lf 1843345) (lf 1843345)) (lf 3227907)) (node (node (lf 12416458903) (lf 8486367063997741006900) (lf 12416458903) (lf 12416458903)) (node (lf 135802505322647) (lf 1103473178103300116) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967399051474) (lf 999907975236206600) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3162443)) (node (node (lf 123705863954589) (lf 9150593966940080570422) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362584112) (lf 1103473178908606496) (lf 4362584112) (lf 4362584112)) (node (lf 1099008066820260004) (lf 1071965570347876378) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1116991672963498036))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 119860995244116) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981896882577490058) (lf 1103492971191943216) (lf 981896882577490058) (lf 981896882577490058)) (lf 2040053)) (node (node (lf 10805715085) (lf 9150620974244193681436) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607917) (lf 138000520839176) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 1103512765085892696) (lf 1744981) (lf 1744981)) (lf 3162383)) (node (node (lf 85231410240267290920763402) (lf 9150593965840568942644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 137998642249748) (lf 12953526453) (lf 12953526453)) (node (lf 6510338139) (lf 7969660049559096819724) (lf 6510338139) (lf 6510338139)) (lf 3187075)) (node (node (lf 2886000675) (lf 105565599039546) (lf 2886000675) (lf 2886000675)) (node (lf 1153027619828400288) (lf 1103503965234642976) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 135805726941351) (lf 999900283486847014) (lf 135805726941351) (lf 135805726941351)) (lf 1080963975187660854))) (node (node (node (lf 1663115) (lf 16107044871) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 9150666041026793046100) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 134704671424600) (lf 13758931085) (lf 13758931085)) (lf 1153058410315284664)) (node (node (lf 945853788350218387) (lf 7822284272944942678060) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12148170915) (lf 134706147213320) (lf 12148170915) (lf 12148170915)) (node (lf 5973270551) (lf 792716001010696200) (lf 5973270551) (lf 5973270551)) (lf 3178785)) (node (node (lf 120957017759884) (lf 8412553067204515938358) (lf 120957017759884) (lf 120957017759884)) (node (lf 32438948806682) (lf 1103489670912180246) (lf 32438948806682) (lf 32438948806682)) (node (lf 123160269275294) (lf 999881586956779542) (lf 123160269275294) (lf 123160269275294)) (lf 837764098019508268)) (node (node (lf 10773348923200854310916) (lf 125356808634426) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235375299) (lf 1130514568150859812) (lf 15235375299) (lf 15235375299)) (node (lf 1621361844068098148) (lf 7231979454286396899370) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 954868683179196480))))))
set_option maxRecDepth 524288 in
private def p32424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b7a786c3e71deb14bc2274ef18d0e2e7c0c9818718ce32267298bc681571a1c2c040a38d120ac4051818507660edc1a9833b0d160f7c3438f0c81473a6c77a80a31dba3ae415880630d1202ac0ce8ed107660edc19d8c53163e0ee4136800b090e1e4407380ce81570ac4345868901560f7c1d783b306760694629829b00ee2c7c13680d7190a2de4249805b01621b7c35c8723058e18ac64440ab853601dc76e8eb905621a2411d8335075e0edc1dc81a5034202ac778800b161e2c1c5898efb15813bc65e38bef15be3bec5ba400b80ee09b406b800a81571a1c055848d092612447788f2194aa330277ac0a31dba3ae41588e9b0d1230dc19a8ef5076d3c7e5d58a5517593c760788f109e37019c002812e85930b240584f1981120b1436b8f178ec21c9277cc07f1527125406740a3814608ec158807b1dde3a6c3458689152606140d281a1033a0f7c1d7832716f2314c7838ef89e233c440584f158eba1bba789c75d0dc53be6571805b052a036c5d08ef901e23c463728eff9cce04ba549c2b11d3a028c03d8eef00c63a6c345868907660edc06783b907be0cec77f826915250b2637382c91e1f1b143954a938d0e2a4c786ce531e173c245d9819716c53c260c7819317192a4e5498c529de700242174a939e0e121c005849701b61a34345868704662b2c577863515fa125472d862b0b962a4a005c295058a3ac4391800b00b61ae47798b709e0f01d403b8b9c9dff07a4025807b0d1a195432986510c820274780831f01fe087473184150b79028e158807b1dde018c74d868901460ecc1db83b9066a0cec74e80cf1dfe30dc5bc8c5317420a6c0c78075090e016c7588f0581b62b8a781cb9d031e2dc277fcc531dfe2fc2780c07b02f23a9a77fc26b186d3bf63a0844a96d31d7c37640a38d1a0ac403d8eef050a3a6c05b8185034a06840ce8ef500ee0a6c0518bef16d22e645de8c0501ba124c7678b3d80f6059c0b4809900922cf2051ce9b056201ec7778ef5053601dc0ce81a1034a06140518bc716ea319c2498efb15bd3b3e02d8ece9df7016c01f80d91def019c755c0b11d561b22051ce9b056201ec7778ef503ba0a6c03b819d034206940c280cb0d1a0a14344826b01463bdc19a83af07720b1439186b91de71c6412a40a380f61a1c05180dd1de63afc5ed4ef996f2321402d849301613bde03d868716f2016c7798ebf18f93bd60ce81a1034a06146198b9d16e2311c5e1829500ea016c24980dd01621b7c35c8723186e0a543448335075e0ee4165862b18951bee3ab86fa9de70a6c03b8687091a244c12a871b0d7a1b8405880dd172e14bc5f04e9d8d161a2405b80df1d393bc614d807718c22ffc5ed8ccf04d603742498eb09ddf1a240f882669ddb077403b847f08e632dc66b804707ca005a775c689078e0cd41d74ee98522017434480b11d621b8c1dc86c1075e1c4419382209dcf3acc772c3b9064e0eba763cec70e193ade3438eb11d4a3ada771c18f025d3b863af870c9dbf1d8437b4edd8d1a1a24143828b00fa0ab476dc1eb04cd3b663af87349daf067434482a71dab0f2c1d94ed38dfe06d2754cea902d601ec59b4ea18caa19240308063068e3a82768c689033a0f241d94ecf81e202c436f86e10d721af437f86f7036a15740b04ecd8de21d5c3894ecb825e019c764c6ed1d8f1d7c3644ec58ec21baa761ccd714aa14146644eb98d1201f475c4ec18932033a75fc47308b93af636287149d771c5405886c50dcd3ae615682629d6f394c6734eb58d120cdc1e483ae9d67077c1104eb1858a3abe0588ead8e463aae3af86de9d53059c0b4816b16c22cdc753c04901313a96343848f09163a8e6648a5519ad3a8634480c3018a0eda74fc689016e02e41db4e9d87be0eca1d8c4a30b010ebe1d880c9075d3a6e1c586a29d331a2415a862701960eca74bc68d0d160e9417286350936189a6cbc663083215542784d959b2e360c2e68d94861f04040fc830e82e305640b84e8d8cca3a3274ac2b9077d3a4e28986749d23039c0eb4e8f8992139a746c2fb063d3a2e334865f0d5a0d5c3404e898cbe1aa433f467d8cbe1aa433e4e878cbe0d7434141ef83de00da742c55b0d493a0e08c865f05fa0d9c18f4e81899e14d273fc1b1078139f633182fd02420c7a73dc65f06d61a0273cc0e707bd39de32f867c85d31a241c283870612098216ac2e905aa033a73ac6510c86393a739c2ab04c139c633085bd0d3613c2737c393066139b626484e483db07b40f583889cd70e141c4807d03d60ab4130445987ee116252ac07f093a0fdc2304a538cca0d7c18e4a4d949a294c2f885f714ad294e52d85f314a929365298a510bea2932342c6ab0d09000600380010522088c1638e698e1a1d7c39143898d120e22733c7570de1399617e831c9cc70304063803683df07b40f7865c9cc3129c0674e5f8d5a1a1272ec6670d05396e2958e531ca9396605a80c303ad395e32f86848b2f03240eb445980fe127422c45958b2e165434e4e5595e614bc57c457b8cca084c2e245778af6032c2bb4e53833e164424c857c9ca3182c32986451c9f156434e4e4d855e098a725c1f104bd39262f08e409c8f12b425f80ce94d3144c2888a689c8b135426b80369c870bcc1c683789c5738ac71385d51bc939060f882ab046d38fe2ae84cf0a65) (ReplayFast.packedGroup 6 0x2f0c56d805d031202c437186c10e221b7c35c86c900ce001c62585cd04453ba65f8868907923d1a76eceb91e253a7e7a6805d1d36123403c85691d3a0a541348e9f18962b6c31580db1e063aba74fcedd00f609a45c88f4d1d36123403c85691d3a028c346868b0d12194432482ad04ce33140ec8f511dd203745f2c6350bce3a7c5f24f518312063c5cb4b919e9a3a6c2b48e9d01462e42782c71b1e2e0b1a5c8c68d0d16194432486350bce2e4474fc62b0b9a2ada5f8c56916f22fc40c78ba097e3028c2b48f2b198a0ab405f86890c9219541a383af07723a7c7a68e9b091a01e474e82950d0e30dc0058b1f174203c47298c850a5e3c140ef805d1dd202c4134826b0dc22fc435e804b0dee02640b381609e9b028c60a8e9b01463a741c58f4d17820f24346868b0c6a30b431583c114753d3674d80a31d3a15a45b6805b091a01e414a868901ba062405886df0d721c8c616862b05960ee47a3c359075d331634486550c9206747688347076d15a62b480a31e8e33147a68c229e9f1d8436b4eaf9d5e0b1a7a6c0a31d361a1c52a8c210b9630b2662ce9b0ad23d1c34385cd198a29546694cc59d3617542e68cc49e8f15a40518e9b1e8e2e6c7a4c5cd176d3d1e1c586a50ad23a6c346868b0d0e14bc3088635152d3cfe19383af077218441654f2f81c61b1e02580988ad3068474d8e9d052a028c34386c714aa3d142b48f2f181e311c5ce8c4109261d5603c8f1300ba06847a28c470d12064c3aa80b11d621b8c1dc86c1075e1c4419382268eab06847a28c470a5e064c03c805d0eaa02c4789c0db15b51d56134807900ba1a2437086e30d7a1b0437b87410e22089c11183270022005474f83b702c2112405f816708c6021c04f8b168ad306843638f451d363a7414a80a30ad23bf45cd875518513bf603b805d03be3bc412a870f10ff1d8438d47559d36028c74e86c7034215a43aa86870ca2192429788498bce2a423aac07703423d143438a55175a308c667819303be124c77480db15e515a603b8f450d0e295414a826904d609b43aa862b057e0b042b48bad1846333c0c9805d1de2124c75d45719e261c422b4c687091a21fc2b4805d1e9221222b4c48d10fe01dc79f85690d821c447788c2c8ad301ec34386e30162064c2b4818d0ae22e645428b971442012c07181d1013121fe03b8b31180a30a403d804b00ba038c04e8ef108c611fc3878cb10d7a0f9477e47559e8a0a547a3848d0c321d54360871110fe30a47a5c05d1de121fe346868b0c6a1a1c43f8a971de23d262978b9a9e8f3d143438a55052a308c667805d1de2124c38886c10eaa18627a2c4a301553cfe03b8b1516162cc479f8ef09e83061c0b580b101163cce36f875f0da93cbe344807d055a098c7998edc8e6b1a2450146c781463cbc74d8e9d052a1b1c76e8eb91e822c5c6078c3f01ae124456d803b1e8601ac11186c9002a1ae439a842e9e831b1c76e80a30c9219442f78e9b1d3a0a547a08f4504da248a7a2cf2f162a2c9c5608ef109223d0a7a0c0db01ae2b02363c0a30c9219442f78e9d1d363ccc7838f410d8e3afe24a8ebe8d8f0a543438f2d0d8e037406d8acf1596396c5484f2d891a124465d46c79e5e1a2434386c718422eac778871114062a44360815b1e751b1e3638ef10e2a3d0c3628af30e763cb2363c6890d0e2e6c61183e714062a44217815b0e7a02c436386e89e871c3438a86b90d8a1b2439d8ef29e83028c799807b1e5e3a6c74e8295181e30fc56d849101b6038c7a080cd1d7e31041f3842f0e6a1cec35c86c50d921c54035800704453d060d08b9d1e0e018434483b7019e0c9c24c8227188e3cfe38881931e7b1b0479dc6e301613cce03d81a10d120ab413183b704fe3cca79cc0b10dbe1b8c35c86c10d921ce4779cef300d53cde058842f0dc63cd63ae87389e670cdc1214f318e2a1d3439d4f2f80ba017c6104f2383b2099a75acbe11d6a3212778c1df04453a760518e9d1e463bc2796c3e7085d3ca624c80aa9e472b7c06c8bc71d6a092275fc07b0d0e3afa778ce9d014a3bc474d80a318260a7c02e8b751e5a3ca461981df15be03645e38f23173e3bfe11080f11dfe1c4a796ce9d033a2f1c06c8ade9e571a2c34486550c920d1c1ef83ae9e4f141462e4e9d9de201ec74d8f250146304c14f805d0d123a740648185173e01d405886e30d821c4463585cd044607640ef826718653a7677880a318263a6c7938f2918663a7406681df053e01747958b9f1e4a0a7c02e87110d821b8c05881930156319a74ec0a318263a6c7788f291866077c03d8f271e4a0a7c02e86890d0e194432483b3076e0d4c1938ea11d3a08840678711173e1b0437180b10326319c25185ef18ba1754501815b15213ca603d8689055a098c13f83b3076e0d4c1214f2780ea2e7a791c689064e3c9c1d74ef19d363c940518c13053e01743448edd16363ae40398c331de23ca47968f2301620edc0668687173e064c2c08c669e5b077c14f805d0dc61b043888f2b844617346354f299de21a241d78b1b01aa2f1c793c3c918a53bc60518ef11d353c8e0398185033a02c406a8bc69de3304c76e8eb91866077c14f805d064e088438886c10dc62c6c0398f251de202c406a8f23178d3c96343848d0922318452a8c5c9e472c6c03986871ca6319c24980b101a6)) (q (ReplayFast.packedGroup 6 0x1a241c7897a9f4b2f6c52a8bd68e5f1d5c3974fa397863e345de4fa19f2a2c1a7cfc6870916123c5c38a5517093e7662b832f16e93b6e17c89de8e431d343904bef8d122fbc619807d1db53e6e7cd8bb89f1b07ac7c64f9b86ea313a7ccc46118c13e5e0f582868e7b1cc439e4f9580f61a2413e82628dfb1d3437e4f339e6602c27c9c6e101613e46619837518ad3e3e03e8f709f1b1a2403e827b04c93e2e62581b29f130dd40af4f8780b2034c04480691f0b30b436c4f8381e204ba7c0c37504a53dfe267855d0a693df603b82529ee31a247b84f7b8a1a053a7bcc05901b206240d9812f1e2a1c0a7bbc74d0db93dd603d80e105021b1a7b8c1f10556099a361c721002e1d343614f658c66188a7b0c689078e0eba77ec6e701613bbe1788312976f329c3158ca2974f08ec6394a3784ce30ea17cc3b90d1228da127c2f90d122e947b2824f077228de51b8ba6849f1a2c12782f9174a3d9417b88fd8d1223f2491c35307b123f651b89de91eb0d641a142b780ba1a2475982211e462e72127c24f056e1a2447a83af078e2e8247ac24f056e1904324868b11ea0b5c1e382e51d72249c5ce88fd046619fc5db89230bea24a247ecb9b052e3d7c77e48f5849e0adc7b086550c921a241d981a111ea3a7c1a348f58d123d841d981a5176606845b18185017a3b5c5cb82391dde2e645658e9b173a3c1c249829b1df50ade15b8ba5071e0adc5d288f505ae28dc16682db0caa19247b88233068623f45db4f718c3e3b9c5dc48f5974a0adc32086550ca21924346838f0732240c47a82e506a6249c1a1823904662edc2df89230be2247251bc399071e264a47ec6510c8208fc34685bf11fa08f4324890314620b6c1668a3b0be23dc451b48fd85ae0dac1728927123a17dc49442b78d1223f416d82d7140e277c17c82b69ee3179c2f584a50c450ade32086510d1a1a245d2839313062e8411f835b176e16fc50485f713fd093e17c82b7049e190432a86510d1a1a245d28ba1047e2e642df89ff03f624e4529834f13be2e9e1c9898296170e4c1df47f38eba1b3403342b797422e7c12782f9174a1a243fa82690d0e1a2c7b880b90192033415b8b9904d609c45ce8b0b04ca0abc00f8bb9013a026434f8bb30afa12e450382bf13be07441ee42b7849e0be45d28b9f1ee21a243fa826904762b2c06d8ba7173603345d28b9f05261a243f987ef173a0adc392c1df04b21c7438d875d0ec21c443928eb31de20e4c2e38f73859618a430e4f7185261a2412787f30fea1fbc1348263173a09ac5cc8acb0476036c5cd8bb703be096438e871b0eba1d8438887251d663bc41c985c70b9a0b2c5dc86290c3d3dbe2b186a49edb31cc11d823d17ea09ac62b4f6b8d72325a7b1cc97091a329a5d3c1eb04c90be674f8ba085ef0da41ec424f85f2093c1bf82f705e609a43438689173a01f41328263003e00d40f581f10172033414682a3055e11845cc8b9b173e2ee45d6827100ba088403c848d16161c5404e874d08c61d1c22583e508fe2e9a127c269049e0e641c78f63174208ec11f8acb17362e7c02c80db1d6609b438a8b0b0e9a01ec02586d101c6027423f8f69974e3d9e020806a9ec72e645d086410ca21a342df8f67132627040fd8f629ecf0d4c1a7894103f628c27b2c35917413d1e2f9867285f30dec1be82f905e60bc41278acb174a016403b86891ec23d941d980cb030a06840d2819d16c62ecc5cb80d9025e1bb4378875f0eae1b2437280b1091e122c7a38bac9ecb2e847b1c35306be24ba7b0c2b5054e0af27afc6111d352f965f283de9ebb0bcc1cc837a9e03037c78046eb8dd61d843654e9985e20dea72ace5515953a5e74f8e971d313d6e32886491eb317ac3134f578936033a7aac28f0522303a74cc2b904913a5e15c82bd056a1a2c3448e9907be06741db82331d2e187a74cc689075e08cc74c4f5380b601bc56d46c5891e122c3624f518d12068419b83b69d4f02dc05e8ea697cb1a245f24f4d85e20c427a4cf5116c6061c5b347198ebe1c627a3c6b91e7f00ec0334f138d0e310452a8c3e9e071a1c22e86b908c600ec0454ee983be17541144e9d8eba1c42625c703185b1d743664bf180ea2e6a362cc2314aa30822b4c0f117350af60518e9b0d0e19443248e9d057a15a46118a550bde3084346868b0c6a30b431585cb156d15a62b48e9b1d3a0a5405186890d0e1954324805d1d3e0d1c79583af198a02fc06682ad17e2295423083e118962e145b884910baa3bc438a86c50e7610ba625c68714aa0ee461b8c79174212440c7800b1d7e2c7a5f8ce9f057a31f25f2c3b306a60eda5c8c0cb076d1b0661f86bd8a0a311a35cc68700fe295422e8473164d0b0606e80db159d0af674e80a31d363d345f886b901ba0af41e48be4857b1ae47a68c4b03be3a6c02e80791d3a0a54346868b0d120ebc1938eb30e1e1af438d8255057a0b0431a8a3a8d733a6c6258b9117e23d3424680791d3a0a5405186c10312063c35c8be507921a3434586510c9218d42f38ee7057e3d2455b4ee7946e3b763088a3a8d73077c02e868904aa1c6438d86b90d7a1c8c3878ee705893a7e34483691e8d2f96346868b0ca219245f246c180ba0a5434480b10dbe1b8c35c86c10e461c447788f3f1d65312e5c88f4d1d36123403c8e9d052a3a7c75c8edd1dd2) (ReplayFast.packedGroup 6 0x2f1c5e18be71d720b7c3114b418196032405e80590d122f2c1e38bc701b62d045f386270c46171c31482cb0e4e1d7438882231de23eaa77fc26717852d0630782bc877b01a409680c916822fbc1de8ba5198a2e5a5f7c19f034a2f3a1dec0c9025a01a45a08b9907720b2406580bd0d122fc464083bd05220a5c14f8bef1f390ef651b80591dfe088c38a874d1e56325c24583bc9e571a1c7da4eff819603242e38627194e173465143bd80ea061402c86e70162036c1de4c81946e061402c8eff0196032405e868905220a5c14f8c5717df30ec6538bef04c52fc61648069025a032c0648689198a0ebc19386f105220a5c14f8bc717862f9c75c8bef85b6188a378c059030a1bc25cccc9f198a2f825a0c12d0caa19241c5834b05f124ce03a829d019202f402c868906ea0564623826704c63e540ec826916620884069803b01123ddc38a472d865e0a740c28059033e1bc63788f828e0709a412946f18de21d5c3898fac8db72ecc0cf8b96859301a409680c90d0e19543248b9b178233140cf834b183230a416485690a5e308c52a8505184115a61c98fa6859301a45e0819f18521b14064812d198a306432a864906962e6c03a8185019602f402c86870d1215a461886230c521b6c607826704c600d41348461184614bc37682df1826036c14982c88ddb1a1c344898b0732275a36dc0691782067c61480c9025a331460c8b9b0d0e1a241ba86db0ada275a36dc0c9025a01a45e08cc518320a6406585691862188c314819f18521b140de86db18260f3c60a46db973601d40c280b7017a016406d82c904d209b41358b150d8e2fa22b4c0691782067c61480c9025a33141cbc69f183101a603483970db615a41938f61182915a636d8bef00d20e5c0d28c290d8a15a45f88b9b01b2061406580c900b23e0c7bc86f102d61d5c58a86e51f2a02c4607829b1eca30c236dc069035204b474f8f2a872f1a2c3448b99064e0ebc0d483971d3e0f7a1cbcb99064e06947b08c850a0a13f463c843d19010cae02c8f8c80d32fbc06c818500b20cac1cb8fe30db62e9462b80f11f063de4376816702d61d7c59086c900d23dd401f8bf48db70614195839701b23eba1cbc32b035204b40d38bef01b206140648059173630640788f830db63de43778b1502ce05a43ae8b410e5a3a9c7f28c0f05320dd41ce432b835204b40d38bef01b2032402c87031736306403a832b0db62c541cb816702d22d0475382691fca303c14c837512663dd45f48fe7807e07743f9c2530fe61c72499cb9b1832303c1ba8b41182a1a2c346868907ba0a1418d831312653f9613480591f2a09fc6098be9052600fc16280671fab30b439343978db62c545cd8bef01b2061406480bd0d1206cc79f8705072e0dd43ab8c0f0e52098c7ca8269058a304a36dcb9b00ea2fbc06c8185019202f4344816b03663cfc38283750eae303c36d826304d200ec0444f3f81e201d4380815e8e0706a406c818500b21a2c1978c731e7e059c7ea81b307ba1c0c3ae86cd00d200fc11f8bf49e7f0cbc7f24bef8d120ee45f78327075e3cfc1978fd51fcb28dc5d280f100ea06a409681a701b2032c05e80590d0e3f9c03486c90ebe1adc00b83e108c215dc64b85831fc93f9e05b80bd007200ec0208b211fc232427f2cba500ea03640c2805900d21b24366875f0eba1adc3818017036a0f947f28c90946f032405e868903b2077c51b4fe5816e02f40b4816b169a2c840248fe188fe026a7eac0d9030a059c7ea81b50e061d743668fde9fab06a43448327075e04b40d386871fa93f7e06c8fdb80b201ba380c6870dee1d843808fd9836a3f562c185769e7f0ee43448bef064e0ebc1c98c1897df0364096818500b23f545cc8b9b00ea3e0c37686f10ebe1d5c36486e517de02c479f8fd397d23e3601f80669e7f036405b80bd00b2019c01c803b162a3dd404c8c1304fe3d5278dc03b1fbd2fbe32a86490d8a3f4a5ccc0d9030a3f8c5f78b9f1e362e647c68fd917393c6e06c81850196032402c81db1d963c6c14f874d17721c547f04bef830a3f8c5f780d900b23e0c376875f0d923f6c79f8b1a9fc703641488eca9fb701640c28f830de21d5c38986ed0ebe1b2406c80cb01923f6c7658067053e001c01f8fdd1fc308942e386269fbf05ac0444fdd989e3e346054fdb830a03647ecc2971d953f5e3138c6e9fab3f5434781a902fe2fbe02c81851fae3e0c376875f0d921bc43ab871301b2061406580c900b23b2c0338291052e0a7c003803f17de08947ca85c70c4e313a7ebc0d9030a03247658291052e2e7c7ca8b9c9fab1a3c0d4817f02ce04b40c28059173601d40788f830dde1d7437c81611faa3afc6114fd58caa19242978fd3985206941a582f918313f462f08fcf99763f3625a845c9f973afc6204fc99eca30ca7e3c0591ded3f1614c828f18ad3f0e06580c9091212346608ce71f8317843134fbf80b23d9a362c6870d893ef61508c4e9f773e3c345868d0c5218d42f08c3f18ba2f5c64a829901b63ee61dd82ca9f6f1a1c64b8fb594aa141464a4fb39df62faa646cc0b047632327d8c0cb0192016431385e10b8e3bcc5c24faf853a3b2a7d6c0c9017a1a2475982211f573c8c5e14ecb80b23c6c3a68715044200440038eca9e37016436886f31e353ea62498ea48ae315c41134fa78d0e))) (q (q (ReplayFast.packedGroup 6 0x1a2451b8eff17c203646398c6707763d840ec81df04ce311a77fcb39019603241cb86270b8e002c0cd8185017a016434386891dfe2e5c06c8f1b1e3e099c01a81d908c21cb403c8bac9e3f3c1c5ce81df0e593c6e343848b091e3c7a77fcb39019603241cb86270b8e188c005819b030a016434380751e363bfc790872d0916123c7d24f2181b618cc5e34eff819202f434481d903be3bfa78dc075146e2ce406580c9072e189c2e38623030a02f402c86870ca2192434480d90bd610b452a8f1b03b2001c0ef82671e26122c77b4f1b8c521cb4111848b0e1a1d7c31987231f723182756cead059528de59c80cb01920e5c31385c70016066c0d08069030a01645d28bcf146e327c03a80d90e5a3c0e343848b091e325c76eca5519292ce606580c9072e188c00581a1017a1a2476e829d05220a5c61d8b3918ad3b7606580c9072e188c00581a1017a1a2460c82990526303c6098b3985b6098a1cbc00b03420e5c36ec6dd053e0a8460c46dd98620a7465343978dba002c0cd81a100d2061406480bd00b21a241cb8c3117722f9c6538ce71d4a01d405886df0ebe1b2459c8c4f04ce07ac7c68c0a96732ee403a818500b23a9405886e10ec21c6c37b80cb016e02f4343837503be094c1348ea902be058c002852f19ae11742318f410d8f3afc59b43978dba002c0d080690d0e0e5c6148c9f17661b1c6238375167212342488ebb9e42333a59cc6c7188e077c5d98075030a016405886e10ec21c6c12c46c7976601d40c280cb019202f402c86870d12099c01a81eb08c23014667803f091a3bda1cbc6dd001606843638b39072e3aec0d0869f146d3aee249818500b201d40d0872d0baa1a7c2e380cb0192030c05e8689192a30ec1338035086d30762978c609673002c0d0869f17491b1e345800b0342066c60e83dd0926061403b8b3917362e945cb8b9f03be0eec3634c1d983a093a75bc739085d307624986dd0016066c0c2805900ea02c436f875f0d922ce460e832b1f45307624986dd030a016403a80b116721b7c3af86d50016068434f8075019202f43448c3b04c63e541348f1b16412db634f8c3a9673124c36e818500b201d405886e30eba1c4439c86e10ec21d0436f875f0daa002c0cd81a1019602f43438b3914aa1174230846307c20fc475f8b6d183a3adc593816b1e05307603a8c1d162a01040b5808a9d6f0164640c5d51de12db602c8bc117ae17542174b3980ea124c34386890d3e325c29783bd93e6113c1bb83bc86530ca431e42b78d0e1a2415b8bce8dbb002c0cd81a100d20324343868901b2036c0698b97179e2f845e38b0f1f2a3afc5e182b797b60dd429789f2801701a40058185019202f402c868916c62db45c680750dba3e7c15b8b7104ce00d459c8b93053e320439680db01a63e845ba4c818196030c2e385d5086e2e1259cc00b16c601a45c680bd01961a2406482b716e22db41318f9f0dba01d40c280590c4e188c2e386f10e5a0a4416d8b748e5b3aec11142b7801601a45c68f9f16da1b745b18075030a032c0648059052e0adc5c986270c46171c11187150e9a1b9c05886f181b618cc5ba42b780162db414b8069171a3e7c5b18075030a032402c86870d120adc5c3852f13e61a7c1bb8b7d198a2d9c06c80b10dc21d843a083cf889e0ef61f583ed0c790ade36e8b6300ea061406580bd00b21a1c52a8461170a0f841f885d51702010421787370e721d843ae86bb0dc6005c05880ef01b22ce45b3814516f101a600581a3034a2df432a864906960be400581a316da1b745b18075034a2df414e819f16ce036432a86490696061406580c900b21a1c1de82230b8e0f3c3138b75172617545c28a55170e123405886df0dc21d7c3b086d50e3601a415b8b70879f2df434582b9079d1b7606480bd0d1207640ef826716e10ef600581a3034a2df40cf86550c920d2c34583bd079f0f7447e43bd8346002c5b1807516da06945be829d0e2a1d34388875d0e3a1b740348b710593077c15bc37504b101a60d18b6300ea067c5b380d9019202f434482631f2a09a478d8b0680171954324812d00d20b241de800b07160cbc1a582b70de21cb4197838b025a069c1e7832f038b1a1c2b1856d0dda07144d64b99865e3eba499c687091a12447d243cf87161a240d38c8518ce0f3c376893312e91bc603482c9077a002c197812d0caa19241c5834b056e0a7402c80db17e21bc43968b9919cd1cb6197872d056d2e6603a829d0d122e64623837513052e660c280cb019202f4343868904ce098c01a826908c23ac42468cce8de3016414e832f01b62fc415b8075030a032405e86f117321a7c3448eb71f3609a41314bf18196032431386230b8e18a436dcbf1044d0ade14e80cb019202f436d82b70e1a1d7c391869f1772188c3148c73173e036c1654c73819603247b24b998d0e1a245a0c56d12f5002e5a08ba500d22f3c164812d01922fbc5cc83bd190231cc0058ba50d0e3cac64b852f14411b1e14f805901b602c436f86e30ebe1d7439187110596088c3148edc80172e9403a8a37030a02dc06480bd00b21a240de83cf1f3a036c1488f61194e124c758826904c630ec005826b16421b1c5fa4f618522032c06486270c46171c314822317e339a41654b41819204b403483bd0592032c6628b9717e22d041488297053e) (ReplayFast.packedGroup 6 0x2c7e1ba800b1f1e3c1c0c2805901621b843b087410e361bdc078815f02ce3bfc58f8b0f17b63c7e12b808708952c7e034800b030a2c7a761cec303363c6e34f850517253b0e1c581851d86059c77f8ef502d60ada77acef516553bfe05b80bd1fc13b0e1ba81631d5b14bc34f8cd69d4b19442168b630ca61004010800b1f1e3c1c639818500b231ac61e80b10dc61d7437786df0ebe1bfc05b80bd189e3a5c5e18cb708fe026c0b38e9f974232360058f8f173a061402c8c8c996f002c7c78bc3173a061402c8b1702d61a7c6238c8d83462dc47c18f3f071a06ca61ec2991f792d8e6398c6b00163e3c7838185019602f402c868708ba11bc75f846316c6313c61e82a1176602c25b1cc7318d6002c7c78f07030a016414c80b116c62ecc34f8cb697671b7c3af86c91f7d2d8e0058f8f1e0e31cc0c28059053202c436f875f0d922d8c0cf8f6719612d8e0058f8f1e0e31cc0c28059053202c436f875f0d922d8c7b38bd296c70a64639800b1f1e3c1c02c8b6303462ecc6588e9f16612d8e14c838b18e6002c7c78f0700b2069c6468b81160e2d8c74fc0411e8132360058f8f1e0e31cc0c28059053202c436f875f0d9201a47b48b1f86ea3cfc0b5823d163d31ce635842d00163e3c0c28491091e1b345dc8c4f1d36339c75f8ca7033e068c59b837517ce2e4c0b58f3e98d731cc0344bb788c231025cfcbef193e06745f04b759dd632120f3ceeb16f101a600580cb019201a40f38c57034206940518b7518ce3f0479341e7801601a406580c9017a1a1c0f38f2518de188c7e08c5d09123f3463041e780163e3c0348c3305322e7c1ba8f07030a0164343868901621b843b0871b03ce317452a8c61172f27cc0f2c2590a6207921f5c29906ea005412c41e780163e3c783806918660a640c2805901621b8c3ae8739019602f43438c6b03ce10bc1f083e71f31079e06580c90b8e172c7eb406980163e3c7838185019603240f386270c46171c2f0862907d60a4c034819b033e2e5c1f6800b1f1e3c1c149818500b202c437087610dee032c5d58cc1187e2e141ba80f102ca3abc297826d0d7232ea5cbc0cb017a1a1c5cb8cc109163f3a5cbc0cb017a1a1c24784891f9a333a034c3eb0526032c06481e70c46002c31385e10b8e01a47c78f07030a02f43438bd707da12247e68bda87db016479c43eb83ce002c06580c90c4e17840348bef07d62f3c5eb8be1034214145b343eb80d22fbc0f3800b0196032431385e1033606745be8c950a0a327a0f3c06900163e3c783818500b2028c59c83eb03ce002c7c780a3167201a43458689176e24cc1f68b9717860f741ba89de9267123449943ed833e01a400580a31f1e2ce40f38bb71e0e061402c80b10dbe1d7c391869f188e321411d83ed18092ede0058f8f1e0e061402c8be7189e067c6738ea501621b7c3af8723191a0fb613582c483cf002c7c780a3167201a4783818500b21a1c1f681e717722f9c7cd819b033e2e4c67380f11d4a02c437087610dee05942978ec283cf0164005806901463e3c59c81e707d924ce343893309262eda0f3cf07049e079c5e18e97833e2e8634f8c4683cf061434383750d3e079c5d0871b0ec21b840588933176f12440cf8eba974b29546674ba18d161a343448257057e18d450341e78d0e1a244f9848d0a6202c437087610e3609640f2c1e703ca18f21f6cf8f1e0e06141f5cbef179e2e9461d8c9f03363c0c5be80b101e21b843b086f70e823edc297844f07d605941f683770c7928ee0058f8f18763c1c0ee825480d3002c06580c900d2188c0518a3b17420eec5db4ba180d2002c06580c90c46028c34581a907ba28ec5d08f8f16721a2474f8e971f36277a74bc00b1f1e3c1c0c280591d2d3a7e0058f8f1e0e061402c8ca71d2f184c7584ba1819603243118bb7057e032c064862300163e3c34489df11fa3e6c1198ee694771a2c0d4800b01960324034862301460f745d08a3b1f1e0eec7b68c3a9743002c7c780cb019201a431180a316721a2c0d483dd0d1e1a3451d83bb17422e94040816b02fe0a1c4484ba181960eec6538ba1091a12447b54ba180163e3c783818500b23aba034c68b0d1a01a431a46cd9e5a33242448cd680df327c0d18b7c80d301a40058f8f1e0e061402c806f17420a3c13686cd034a2cc47ed8ebf0d92333c3af8fc317831b7c05846cd9fb601bc5d0826d051e002c06580c90c4e18a40d48f8f1e0e061402c86c90d9a1d7c3ae86df0e4e02c47dd8fb909122c845d3cebf192d2e8600580690c523e3c62381a503462ce461d8b711f723f547a94a37800e01aa037c00b0c523e3c74b8b3900b20b1c395806f0e9a1b4247cc3bb06ea23e2034c00b0196032405e868700d2124c245848f1d4a3f4431340698c521a2c346863500163e3c783818500b201a459c80b1146e1b7c3af87231f722e9a59ccfc5052630ea51bc0b11d5e1b7c3af87231f7230ec1358bf480d33a7c03443979d5a02c2034c00b034206a47c7868b0d120f7c1d7832700d20a3c61b406980163e3c783818500b202c436f86e30ebe1d7436487390dde3ec47c18ba08017061406580c900b201a400581a103360e5c3118629167228dc5cd8bc1183230a4362807501b202c436f875f0e463bfc7dc8c129dff032c0648f65072d28de06483970016066c03480bd00b2)) (q (ReplayFast.packedGroup 6 0x1d0437b8f07030a1a1c5a6816302c2004c3748375192a29542278c96969b02dc05e868702ce1ba45bc8c95179e29540b4816b192e2d345908049089a118c04d4b798d0e1a2458fc37513e51ba658f8c3a85031ba4058425780de01a40058f8f1e0e061406580c900b21a1c12b819d033e112c51b81e716c602c437087610e3631ac1408a550dfe28ec5abc69f199d28ee1ba81e48e032e342978b868dff339c29786bc850308f463c425780de002c0c280cb01921a1c51d81a50346095c51b86ff16ae111452a8fc11ec60dd43808f3f05011c065c9848d170d11160d181a500de002c7c78f07030a2f5c380844496af3e3c61f8fc116b528de51b8299053632547e08ca6946f3e3c61d8c3f1f8230f237fc2571476002c7c78f07030a016405886e10ec21bdc38d893316f228ec12b89330dbe1d7c37f81a5030a1a1c1ba8fd9179d24ce371875d0dde1b7c3af86ff034a002c7c78c3b191a2f0a222cb85187e32540788f8884af28dc6358257050324cc5f3425780163e3c0378b5b015e05640b380691e0e032c05b805902d205ac12b848d0d722d5c5958f751d4e2ffc1348fe684af05ac057815702b21a2435e8ea9166e1114134828113c6095c6058eed0e3a1d7435f4b5b9e2612346274a379476068c0d2800b1f1e2d6c51b8b53987a2e7a51bca3b034a068c5ad816700163e3c783818500b202c436f86e10ebe1d84364871b170205640058f8f1e0e016451b82588e07059c5eb816902d62d4c5938f751d4e1c0c5fd4b8180163e3c783818500b202c4371875d0dde1b7c3af86ff00d230ec5e18b71189e32dc7ba8fb296b7059c037806900163e3c7838185019603247e08bd7170a30fc64a816b05322c9c7ba8efb17f528ee037806900163e3c783818500b21a240f38b631476069c74d829b01621b7c371875f0eba1bfc3778b5b172e2e345c08be0972f2d6c0058f8f00de079c51d81a71d360a6c0348b631e0e0614343852f172e29545ed8ecf170d2e5e037800b1f1e3c1c0c28bd71d9e2e125adc00b1f1e3c1c034806f16c6061402c81e71476069c74d829b01621b843b0871b02ce05642b68b5a9477002c034806f16c63e3c0f38f07030a01640d0844b06ea0a640588a3b0dc21d8437b871b16f3057c008825896c7032c06486871eca3ea46608fc3174928ee0b3800b1f1e01bc0f381a108960a641ba8f07030a016405886e10ec21c6c6358a3b16b72f840b4816b16b62cc4753826904ad28ee225852f0d3e1af63438ea288971a1c64a8c9f14aa14bc64b41e79e2614bc623406f849e079c037844b03522d8a0f3ca3b00de112c6398c6b00163e3c783818500b22de40f380b117421af20f3c06f089601a40058f8f1e0e061437087610dee058407881e716f92de651d806f089631cc635800b1f1e3c1c0c2805916f202c45cb8ba1834a2e7e61d829b194d2e5e0058f8f0d7b069c35e8e9a96f3112c0c286870dbe1d7c37f8b791fb22fba5bcc6e30eba1bbc36f875f0dfe01bc034800b030a016434481a71dd62f2c5bc8b8183663b947c14b7980de032c05e8687171a14bc5c3846117660fc45c0406f889631cc635800b1f1e3c1c0c28059025a06840378c3b194e0a6c05886e10ec21d045bc8f0d192d2de60058f8f1e0e31cc0c28059089631ac6538c3b053602c406580bd0d0e11845d983f1192128ee2258a3b0352066c5b1c19d173e2cf62828b7c947728ec0d28b3c8d7b0a6c35e8b70967b28ec0d0806900163bac5bc8505190928ee0b3844b18e631ac034800b1f1e3c1c0c280591876329c5e7829b02d205ac0588b4d16421b847ba8ea70ec22fd4134871b14752c7e5d08c4e9627118c22e470383ba1c0a225c00b1f1e3c1c639818500b231ac61e80b10dc61d7437786df0ebe1bfc2258c4f1d2e2f0c65b8e9f0dbe1d7c364806900163e3c02c81671eea3e345f5444b98d6093c0058f8f1e0e31cc0c28059187a02c437087610e360dd4589825304d2112a589cc6b00163e3c7838c73030a016461e865381621b7c3af86c9146d112e225824f06ea002c7c78f0718e6061402c8c6b187a02c437087610dee1b7c3af86c900d202dc11c806b000a00ec01f815f177a2cf4589444b98d62d8c127837500163e3c7838c73030a016461e80b10dc21d843a0871b0dee02dc05e819b033e194c78d8cb1171a333c1f280f102be095c225816704d2118c043809f1661194e0cf819b18d62d8c127837500163e3c7838c73030a016461e80b10dc21d8437b86bb0ca600e40288053009a2c7c34f8cd71726302c1f380f103ba005a58fcb8d16b62cc4078816d02bd194e635824f06ea002c7c78f0718e6061402c8c3d01621b843b0871b0ca6076412c4653833e31ac5b1824f06ea194c0058f8f1e0e31cc0c28059187a02c437087610dee030c05e803701d605947568c6b16c6093c1ba818500163e3c7838c7300b230f405886e10ec21bdc0618653017a00dc075815f02ce3bfc3a0871b199e2cc41f38f1e8ca731ac5b1824f00163e3c7838c73030a016461e80b10dc21d843a0871b0dee10b4328865300420f842008ea506ea3b0c58f819b033e2e3466780f103ca059258fc37500163e3c783818500b202c437087610e361a1c3448b1f03462e5c6674b1f86ea002c7c78f07030a016405886e10ec21c6c1c586870d12069c58f8b97170d) (q (ReplayFast.packedGroup 6 0x112e1658e691d650ade1e38c8484a301d40c98251051a0aa415982b5056e112c62b8c190ade328a15bc251055e0acc154828d019a02fc296852f032601d434386bf14aa117475f846107c21b0c36d84b500b218742e386c7056e3082363c059091e3cf436346db81b6034c58d46c780b23ada361c52f032601d402c84451e26034c01d848f1ded1afe15782b305520a3402c8c4118c2308c06d81df19a615bc65d84391956010403586c90ebe1c3477882210b920ca22b7c0db091e173c1f642b783be18742e3856f0e590946297819300ea002c02c8689056e126c31186270c5218cc2e3815b04a2325c6208c610766036c14783b905961c9c395875d0e9a1c443738ef10162308c2478fc1197509463438250856f14bc037800b0d0e126c31186270c66171c0ad82b703ce094603f8461005205720f3c00b0936188c319815b03ce0944067806300ca3d6a128cc610d1a1a2412842b78a5e064c03a8f13088a0adc24780d305260fb20adc68900fa099c013815a84a301ec595828704da1dfa0f3cc6118820e2c345868d0d12039c0718bdb07ba2cac143826d11f10576343807f03ce11720adc68d0d1201f41318267019e07ac361406f82b20574128806f02b6031415a86bf193d056e5c6800b0d12056c64f83b707660c9c1dc8f7917c23b44642415b8d120dd435f8c47004e008c133406f82b2056c03a805900de1b1c14682a9056a0abc3788c3b1e06315c069803b04da3ccc04446c78936002c34386230d8e01fc22e846109761b5e01480ce8d8f126c31385c70c4618cc037852f04a205740ac815b00ea002c3448701192e31841db83b301b60c9c1dc8f7917b633147c78fc1188232ec147848f07d901be29786870d120dd40378027004600a406280c704ce2eda128c06104a21afc64f82b51ea2321235fc00b0d1a1a241ba8c4700fa0abc131826703d6126c363425180c2002c02c86870d1214bc037825108960ad41db83b3064e0cec1dc849b1266188c3138a550c5218cc2e38c2318c2036c14886da84a30184037852f02ba05640ad807500160164343842d091e1bfc24d89330de2325c069803b00fe1174230846307c2022c36c86d70eba1d8435f86e1002e09440584933893619443248689056a0edc313833b0bd51bfe030800b0d0e126c0348c41187601fc22e82b50c46079e25d80ce80df14bc005868d0d120dd403781e700fa0abc131826703d60ddc65d84970d8f188c06786330d87038c14543778d1201f41578267006a1a1c250846084af171c396406f86ea14bc0ac815b00ea002c02c8687085a123c03780e7093601a4620844500fe1174069803b019e118c045828d1e6501be247842d0a5e01d402c8687093601a46208bc3088a01fc22e80d90076118c7a0828d05263f22034c49b0ca2192403e8f71055e3d62005c24f0d0e1a2412b819d033e0ddc0058069163e327a034c3770d0e1a244f9800b04ae06740cd837516fa01a427e8c9a80d3095c0ce806f00160dd421e8c9480170324065800b00d2036c03783cf04ae067c0ce86b99f1e1ba21e7c6231f8218cc62e437780d2034c065806f0d72095c0cf819d01b6032422583770dfe2d5c0378257033e002c7c781e7033a112c1ba819b0caa1924344852f198210f466d81c10386277c4fd82f90a260d141ae8a0886ef0ddc311406f84ae067c0ce819b00163e3c3438689079e01bc3748b1f167a327a037c3cf04ae067c0ce806901a6036c37886c70d8614bc0378c668d8f1b1c34f87039d7e2cc2361cb5719ad01be0058f8f00d2034c12b819f088a0674378837503361b0c07880a71e0e0f9c297806f04723012378cc9f164214bc5d346c38e023afc5834445988e2c5c2978fca879f095c0cf819b00d2036c06580c90c461bc4319850518cd0dde3198b1b18ce3afc60e42b78c6630ca12bc06901b603640058bc704ae3bac5e5425780d203640698b0f1d7e2f6c0058f8f17861a1c3448bcf04ae0dd41f289f317a6111c23f89e284af01a406c80d3161e3afc0058f8f1786036c5e380a71e0e2f3c15b837517c2068c5b380f100de08e45de406f80b200fc0ee86c304b101a6127806f00d2002c7c78f07030a032c064805904ae11140cd819d033e28dc5b180b10dc21d8437b871b0e821c0c7e086870e0629543748b9301e205941ba8377079e325a381cb85187e3254078837502c9111612b806f00163e3c78381850196032402c86870d122d340d281a3146e31ac381844514aa24cc5ad86f70ec21b845cf80b096b705840b180f106ea2df2499c0c90196002c03781a5146e3e3c783818500b22d6c49980b08e0731ac5a681a504ae01bc06586870d12059c5c08703172e29545cfcb1f1ec52e5e5eb86cd02d61ae2381c16717020324065800b00de2d340d28a370346095c0348f8f1e0e061402c868701621b7c370875f0ec21b2437b871b0e821c0c52a8b9301e205941ba8c97172e113a5c9cb7d170e0fac2274703992a0dd43814b8198d60324065800b00de2d340d28a3703463e3c5ad8b80969b002c7c78b4d0192032c0378a371d360a6c0348eeb186d2d36635800b00d201bc5b182571f1e3c1c0c2805901622d347758b930d0e29540058f8f1e0e061402c80b10dc21d843a086df0ebe1b2412b8b9f089e31f25cfc059172f00240354b9380de31e25a6c6e10ec2) (ReplayFast.packedGroup 6 0x2d6a5cfc0f31f1e01d402c8b9f09362d4c0588ba50932327a5d2c6e10ec21d0424d80f31f1e12642224b9f81e60a947c7806f00ea002c02c849b16a602c437087610e822e7c5d0c6c70dfe325a5cfc07500b202c403786870d122c7c3664b978b022e4e3438689163e311a5c6c6e10ec21d040798f8f00161a1c5c2c581088b01bc03a8c47088a1bfc6674b2b9f062e1237fc3e7089d028e0518c468d9b1a7c37f43eb8322064c64f40f3801603cc59583eb054e3a6c7d4848d0d8e1b347a28cce965703cc0378b2b0d120a9c00583b3078e3a845c0c68716fb03a442780ce96b703a40674b2b81e63b5c5ad849916552d6e0798689054e002c1d983c716b6125c63c4b7580160a9c34483b3078e3b5c5e54b5b81e63a6c34482a700160ecc1e38c15001603cc1538689076e0c9c03a8059053e17542b8c57101612cae0c9818717c10ef614b8eb281e701bc34380f3077a121c5b18f6316b63b721dec0f300161a1c1de8701193d0ef607980e900de01d400580590d0e1a240c98b2b16c61b7405886e10ec21d045ad8c9500ca295464b8b67019e0a8c1de8c3a96cf1a1c4274b5b8d7e306434386510c9210b42ea85ef15212cae0798c1900ea016424a84970936325c64a86dd0d7e0f9c2ea8f3681e7002c34380f3090e1604595472b8d0e121c005857d0d9a01fc3954b2b8d0e0fac7d48ce7092212345d28b1a87d7121c5b140f38e062d6c5b18b2b032201d402c8b5b16c61b74058806f0d0e1a24079842d07d62c7c032800b13e31a7c62385d381d22d321f5c19100ea016405886e10ec21d0438d86f700de1a1c34486ff0d7a03a41ba81df07d611243f4816304a6118c043816704d2027c59b40f380de1a1c32886490bde2c6c07980f58baa2a42079c6e10ec21bdc0c8806f00ea1a1c34486ff06ea05944f880f501e6174c31e4b6385523d925adc49b0dba2d6c24b8b1a96b71944324842d0bde2cac0c8807500b202c4371875d0e220334060806f0d0e1a245ad85d513e20dd41cc869f188e3c8c1144b5b832201d402c80b100de1a1c3448b1f0dfd2d5e3b08740969b01f415180ce88bb01fc22e4b3d80b22cc605886df0ebe1b2403580070e590b8617080ce965730a434f8c309637330434f8cc8962f303c15b8b1496272c8415b8c3a961f1afc15a800b0d120ecc343868b1ca62f92549c68715252c1e3288649051a3d62549ce53179d28ee34481871e922f3c19d83b6946f1a1c729446180fe1182501cea1019d1cd6308873493c70cbc4c149df80c60a9406749338d0e322247cc6871ca62f0c15b8b0e8fe7313c15b8b3683cb1c6c0f247f185663f023bfc3bb13bd095e02c825683cb0dd414c807503c91ce603f8687093e002c2be872b89661172392c00b015501be381806e8763002c34383b118411c7603e86df0ebe1b2402c868904ce07ac7e9470380163ca2380c4990b011bfe36f875f0d920cac7ee46f1865e3b2a373c42d091201a4620444785260a7460942c9855e056a0abc6870016129c2c0406f8d0e01bc2b6815714aa33041648447088a327c0518f09030e3ad2051cce701460a6c248807500b2077c2ea872c888b111c03a81910889111e0698702888b339c14d868714aa3304248807f00b202c436f875f0daa11146338ebf092a1b5c59844458d0e29546738cc109220a6c02c80b10dbe1d7c36486e30eba1ce43788ce71982124402c8c290baa3bca164c06f0ada339c343815714aa3304248807f00ea311c7b88c29053e175422282c9193e064422344458ada311c0ab80db088a0a8c63344478d0e29541f68cc082af01bc2b68ce700ea002c32886490d12055c06880d901b6034c5f08c6716623b5c03d8c9f056e311c1ba87f1088e0a9406784971982179467185cb1405111e06d8c6701a62cc415b8c47014e339c61481df04b21c743ae8711088e17346714447814e016477843298baa280a15bc2a31f29055e2b68ccf02ae0adc64f40a398522dd405142b780de15b415e800b0d120a9c15b83b2859301d400580590d1201f47b882ad1d7230a413383b7076609a414f81d9064e0ee411087150e1a1d343af86e70e4602c4162818718ce3b5c5f0415780de15b4673848d00ea01640c882a101621b843b0871b02ae3e3c51d8c4682af01bc2b68ce7091a01d40c88059054202c437087610e3630a40ab82c9188d055e2b68c2900de339c24680750322016415080b10a62055c63383290c56338a194c07d054202c4371875d0e221a24757826904ca076439682210ba20ca20abc07d0dc21d8435d86df0ebe1b542b6807500b21a241518f9504c6099c598826903b200ec1288089088e055c00b46d784da1b5a378c00b054a1b1a36bcb1304a11b1e03f8687092a03a436b84608d7f3a6c653444580fe002c34480d101a6111413380271525094601d808c80df01d400580590d0e01bc12886bf00fe12841bb8461188e0fc465880411d7e2cc4069815d051a0aa41598c67185209b40ef87f28d8730b438e415d80fe128434384610052057431146bf84a201bc03a805909361afc14682a905660ad41578c671852327c62380db0e491afe24d8251199e01bc03a800b0d12188c3198c6702b6311c35f81911e12327c7a883b70676092235fc28f0c4e171c02c852d19823f0461481df1de21c443ae871d04b114b606d848907d9))))) (q (q (q (ReplayFast.packedGroup 6 0x55e03780a30d16055c17b80f282af195432488f481e715a437640ab8026028c037800b01563ea407981570922123436386871d75055e34386550c921a2c35f8c4f19ce01f47b88e5307ba2f9c1dd88f50dd903ce7928c6e8157004c051800b00d202ac789848b02ae311a055c48f0dce1ce46234069890e0b22009c0a300260af4009800b0d120ad41db849b0c4e08cc00982b50146002c34483cf00d20a3c055849b0c4618a41d983b90c1e0e2c03a8059161e30a40c9839681570f3c034828f0016004c34482b5076e0c9c1d983b900b23acc386875f0e460b2c314806b8936188a034c00b00261a2415a83b70146126c0ad80691f820cec05580f280d30f3c00580a300260ad424d815b0c4e171c0ae8c410d120edc193860f071601d402c86510c92303c58785eb1eaa15c43aa8f0a80270f3c051806f00ea016434383eb00d23e3c59c80b10dc21d8437b871b0e82079c0358b79192a295464b8b67089e1134009801508c6058412a816704d209b459080e3013d01ae0f383eb00ea01641e780a300d23e3c59c80b10dc21d843a086df0ebe1b54037868700d61bfc64b807f1d7e125436b8b2080d7079c03583eb00ea01641e780a300d23e3c59c80b10dc21d843a0871b0dee01bc00586870d120dd43f4816502c6004c00880ef02ce094c134826d04d6095c222869f170911165b08b371816013c36042578d121a1c03783750fd201d405d8499092a111477a869f01322d840278c0a83cf01ac0348f8f00de002c3438c4f1876079c5c98b9683cf079c034806b00163e3c34385810dd1079e0348f8f187601ac62783eb00ea01641e780a3167202c437087610e82126434f844480d70fac03a8059079e028c0348f8f167202c437087610e361bdc159806b03ce126c31387f10b8e0fb464a41e78566018c037807500161a1c34483750fd20594008825304da126c0ae8627019e079c2e380e30fe214b4593406b85663e3c24d86270fe2171c1f68c3e80d30fac037807500b21a1c03486dd01621b7c370875f0ec21b2437b874104ae01ac35e8c9514aa325c22783e50872324235ec3eb00ea01bc1ba8165000a0ec602c806680d7095c1f5807500b201a436e80b10dbe1d7c3648a3704ae01a40358c3107622caa035c25707d601d402c80690dba02c436f875f0e460f3c037870300fa1b8c03586870d1218445cf89f280d70f3c03a805901621b7c3af86c90d7a2df4035470380d201bc627870317191b8e03e80b10dbe1d7c39186890ae21cb419381d90ad2099413482c484af0fac03a805900d21b7405886e30eba1c4412b871d06ea306464086be8e3b01bc343868913e51b06071809884af19240348651085a17bc037868704ae306407a86be84af01a41f5807500b21b7405882571862303c360872516551b06066871c84af01a41f586dd04ae1924328842d0bde01bc34380f500ea0f3c3928ce70ade33aa12bc06907d601d402c86dd01621b843b08741079e1a2406080cd0932095c1338a3b04c5095e6278b6d088901a61f580a300ea016403486c11f8a02c436f875f0d92095c51bcc9508723d9c648425780ea016405886e10ec21c6c37b849b079e01bc343868906ea1fa40b281630022059c129826904da09ac58a805901621b8c3ae87110dbe1d7c3918eb304ae0e4c7b946c18936028c00586c1059230ea360c3eb09360f3c0518293146e1b021f5c191030e2a4c1f5406980d2028c7e283cf00de01d402c86870d1202c437087610dee1c6c5838c1906ea1fa40b281630022059c129826904da09ac58acb151e5e2fa2583c6e30eba1c4436f875f0e46126c02c8eb31de20c9c2e385cf0c3a18a41658569194501a621683cf093601a45838c3b03221b0251dc1d904d228ea1e7c0a3174e0f3c15e415b855a056a1e7cba70716028c03a800b00b21a24307849b056a056c1db862718660c9c2e38bb3079e304c587829718ce064c2b84bb380160ad424d86270d120edc3288649085a17ac19a8c52974f028c5d387030d992e9e0518ba5893601bc00586870d120b247c889f297430dd4197897a972f1a7c5cb4b9f871e0b2a5bec07500b202c437087610e821bdc037803900120014003803b0892058451d8b3708c6059c13480a096571a7c6144a3b80ea016405886e30eba1c440378eb104420c9c2b44a3780160b22377c6c91fb51b3662b8c6f0d3e319a360c07500b202c4371875d0e221b843b086f70dbe1d7c39186c900de303c61d8b3d00d6171c00280070c3a05941108629071a0b2a079c6c116e1028e037800b0d0e03cc03182a50146121c5be46c79e8a1caa051c0f3054a002c051819114763b5c51b83ea814703cc1528f8f00c601bc00586870d12028c5cf83b7064e0cec5be807500b21b1c366829b01621b8c3ae86ef092e2caa5cfc0a301e60a947c7806300de002c5c08b9389321b345ab8b8d8d3e2e4a5abc49719291b3624d849719911b1e24b8c3e814703cc7c7800b0d0e1b345ab8b631d361b1c282858101452d5e36680f31f1e126c74d86c70a0a126405146c78d9a03cc00582a50d120edc19d8f8f00de01d402c8b710d8e0a6c5c380b10dfe2d5c37046cd81e60a947c7806f00ea002c02c8b9f16c62d4c05886e10ec21d045d08b8d00ea01640798f8f054a2e7c5b18b530162018c037800b0d0e1a2436683750fd2) (ReplayFast.packedGroup 6 0x58a112c05d044908a602e8228844f0174113412f80b604ba224c0790891022e039808a84b301dc12c444f80f2113a371c75f17811ade3af86b68dc31d7c39f46df8e621d6a36ec7310ea11b6e3a687588daf1d343a746d58eae1d2a366c7570e09005e3b080168d8f1d8439946bb8ec21c2a00bc6bb002d1ade35b801680cf036402c8066877b01741de46c581e2016c77146c180fa39ca342c65f0d091afe32f8e5c8d7b197c72f40a180f6028204ec07b013916fe33085be8643199419043238cca0c8a35cc0631c91116e03f845a88bf01fc22f423780c608da133c07d04cd097e03e825e84c301f4130468f80fa392a132c07d04c90e16344838489e7198c279453f8d0e14fa2a0c6870a81150e34385428a7b1a1c29e413780c204da04dc07b0135026603d8098813f01ec04f45bd8cc216f22e2c6610b89170633085c08b8719842e144f98cc613e227ac66309e913c633184f089ef198c27b431f8cca0c7a192c66506490c76332831c8cff197c33f46838cbe1a0a340c65f0d010e1e344838687071a241c145458d0e1512346c6670cf915a63328e648a63018c720400b80162be2226c00b15dd112e0058ac6888f002c57e4445856a3d5a033cf8b00cd10de14980dd07760b1217ccf170e350b260c8805d065e3e0a160c065086d0af60cf857e856f1bf438a42638d2a0f62111cddd065e36220f2c7310e9107163af86f481eb01cc06b827100860222051c0ed025d01a6019842a8027002c565800b15ce03d41ba80a3002601a47c7800b03ca071411d8ae2838b002c56f86870d1a1a245698285038907960058e5a81eb01a47c780f48147028c03440f3806a10aa051c00b047a2b8a009c3eb0d16004c1ee80691f1e002c0798ade8027002c573800b15e6004c13180691f1e2d4c15280630016190434386510d1a1a245808adb091a0dd43fa89f303ca1d8439b87530652068c15b8aef044618a430c8afd0b8e028c21c81e915d616f456985b313fd088e0058f8f15b60dd43458689140e1cd411e823307b6088a15bc48d00160f9c15b86290c32172c57e42b78d121fbc5038611085d098e00582c915cd093e25287f080d301a4127425380fa3932034c06907d5055e157862680d31a1c0ab8e5300d1088e34483751db5079e298863c838b09ac47d4157838a1a2c0ab83dd0caa192403481a306960be447e41c58d0e1c04034c069057906ce02e822281e7002c3448adb159e0dd43bf406982ae1a3434480f300fa0abc1318267004e07ac145806901be3d5c03486550c92066c1a5819f0336002c56b8e5515f20714563406982ae03cc03e82af0d12099c0ec8069056e002c56b8acf058201741dd8f6080d301f4157868904c609a40348447032201d415b800b15ae2b3c160805d07763ac2079c1570caa192407981b3184631040f3819b033e0d2c5c3844b199d079e62081df00ba31845ed83bb01ba3d820d9c0f30caa19240f3819b033e0d2c0d9819f0336303c6238b710a5e071619785690389079e07981570caa192434583dd03ce068c1a5825306ea002c3448ad715be2b3c56383bb065e25d2129c1a3088e30cc6078bc316e201741dd80dd065e2fc2079c25301ea1a1c7298157001606cc72a813f01e50ade0058ade84a7126c343858103cd02c637280b083cf1a2c0ab83dd00161a1c3448adb15be2b3c72a837503cd03ce32a86490d160d0c1ec80f282af093c1f581570d1e1954324844506960b240cf8253056e05fc0058ad7158e2b3c560832f02d622a2129c6550c9211141a58252888b004c222815688970cbc343868906ea2d02222c1a30579094e0058adb06ea094a0abc15707d7002c57343cf81d20e5e24b80ce82af1a240ab807d0546099c01382c9065303a476042c980260af60058b010d3e2be212bc89d072622b2129c00b0d122b5c4f18ac683671954324834b00161a1c3448ad7158e2b9c72a8ba082af03d40098157049d057616880ce82b70b4c067415780161a1c32886490d122b5c5738b0106ea27cc72a8f450bde0ca457740f580162b6a055c3bb0365002e005824e814719543248237047a0d12037ced90d91004e24d8b628017002c00980d101b2036c03780a30db62f1c03d82bd056a126c7688a02814701bc00980d916e901be00980db01b2028c0ab800b00de028c34386510c9203d403182a501561afc5c0849716ae328c2f285cb152103d6005806f0026034c05180d10d0e194432480ab16421afc03d884b01ea125c06782d3152e184442440f598321afc34386510c9217bc07a8c948157056c00980db01460364055815792661b32055c01301a6028c06c88f916261ae400980d3162e036447c80a30fe6002c03780ab02ae2c6c03289f082af1a1c3288649085a17542f7884713e102ae03780a30ca2192424b85ef163617543438a908147126c5b1801301b62e92009c0a301560af40558013090e028c00586890c1e0ad41d983b70c4e188c1dc83270c52055c0ae8233071602bc587825304ae1b14614425780b2112a129cc610916319a0abc2b50c1e0e2c005806902ba31042458b0f188d02ae03786870d1202ac58f815683cf0eec4eb41578026055c7d486871ec6327c52a872a82af02ac00984870016055c3f882b302ba056c64a8489192d056e0378b7882af004c243800b0d0e055c7818581193d)) (q (ReplayFast.packedGroup 6 0x331603d807d0c1208641444cc180f601f416b820b050532ee35685210d011fa603d81c902f51e9620e84408eeb1fa41d8437b86f61fd21bfc5270d790dee3d2837b188e1dd41b480c1017a0dfc29581590b0215b46d9437f86d21acc03f837f109d0dee1bd88888f4b0dec3d28888994704042734c7d80fe15342a0474f830e1d3a3d2c7dd06d2030405f80bd0f4a15e41db884507323842422c56d0ac62112639c3690f111e9635683690ed619fa3c4c6ad0cfd1dae06080bd00fe19342bf854486ff151c2a1864d0a4e1a021bdc7dd0f123a4c62983690f4a1dd4179807b0ed605641bf8d691af609b4137837b1b5a367c19782391b411dae749876b191a21140ea836918a6146c0a9482b83aa0f7a3b5ce9310c61e2474983690f4a328c3b5807f00f612cc41580871ad231cc2a08c7d1d0932de0ea83da8ed72bac3b54cab820213a2651c7891d260da43d288630aa2151c3ba807b105631cc65147d3880a16d23d2cc470fa632ac3d24cb1880a13923d2c2f300f607240bf817b0a9a040408c83130f4932ae03d8557194f07240bf4ca3810e35a264fc60f0d45326e1cc86a28f130da462986750a1a144c3c481d502a5325e28c84f0992b01ec03e82df190132461778312988f01ec6234c7398e61dd2623c5530f5707440bf47a58f561e9462387a6991b01fc642c549190932260808312990b134c2a14c818c0a0a1a63ec3990fb931e601d8a37891228da639c159109d094601d83b11f0a0942637c8390a2a218a635c1c907b5319e2a98c61839605fa62ec55b18af0e3c3524c53805602f409b4c4f857218ba623c5151883132c2734c3f809a027261ec1f303ea197261dc57f016e131261bc0e9098930ce02e81db0d6d30c614e81991e7530a60ed81fc984704741924c2181ca30760ce80ce9833039460ac19f019d16ee2fb85ba98270afc1df4c0f84d63df2605c5e1046d057e0c780f102bd02267c28088980b01f415680ce820f138c08383b08dd703b40788d48820f1bac0834bff80a600da5fdc5a70cd6197217cc28f058a0be47be4255851e0774135825497eb12442e5842e97e3021c2364bef873e2fae181838297d3156404b818297cf14942cc4be58ea60f7a5f0c5270d092b1e1c58ac6972f07542a78b9697b7132428784e697af167431e45b78b3a16da5e9c5270aa616625e7c2d707bd1af61b586bc97970d9c5e3c119063d2f0e105831c978304841b0831e977b1ab434e4bb78cae16f229bc07500f214da5d9c2ad07692e9e2b9845a974b134c2784ba181c613125cfc5630b0d2e5e2cc83df0ea60f6a5c9c6870d392e36354869c970f01cc03b81fb04ed2e1631c85b89703038c04e4b7d8a92134c2794b7985fa0e2229dc56d0a752dd626984f686fb0e3c1be4b13812e2c4a5b8c54b16db025c0c04b678d620b9431a4b638a2a19d25b0c21304952d5e20e84f896a71abc34e4b418ab61a8259cc2ef07260cca59bc4230b852cae2fb8672964f14442734b218d6607441ed4b1f8a9a14fa29bc55f0a6d2c6e35882e507bd2c5e358869c962b16942d180369627060c587c1a90b190b86269853c859f0b3c17041cf839e06fc0674b078a1a19d2580c12706452bf62868af9823613ca579c2bf04e92bbe081817495d7144433a4ae784260c72571c38b078119c62fb867095bf0bc41bf4adb8a3a19f256bc1eb04c12b4e03c807308d12b3e1af832495970b5c1ec417380ea01cc0d88172958f06a41ed4539899614e239dc05d0e763cd475e8f3b001a06ca560c079091a1b8a549c54b0a852a46026809a94772a440c78a3a95232a446be81971b712a460ca8191033235fa3acc0e70eb128ee0c981911b2528de1f38974940f067c0738ec0873b0a4c1dd839c940701044ffc0db076127c606b8465008a02324f1c04112eb10bc03783b092670aa431988fd8936188247dc60b090923e605d80b90c4522b635e868503ad22761dd818b00cd212e0ca832f025d1cae13581dd0e55212636483b0908f14ac2bc45dd893215fa2ebc5d70bba19723f9c5570d391fc615382ea87f70fec1fc865c87ab11f41ea47ef8b9e01b43f4cec703650b2619782c91d9a08821dec32f01da0ef4766812e8447088c70643d587aa1a723bfc55d03691d8617d831c8ebf01840d080ce81170ec47c2808a8ebb160c2bc473f81a61cfa3adc52b02c91d662c881d68eaf181414447558746033a3a9c2a7034a0ca23a5c1a50e951d4607b8136888b068403084448e9f00ec0b580668e6b129c39a474d8522173431586188e970ad47304749989606d23a0c4d10c791cfe01d83b086f30bc41bc47398dc63b4a39ac2b50c491cce24b82c08e630ad4396c4a5019d1cae1478f0504a91c965b486c48e3b30b47ed471b81c611fc04e46c38d860ec238ac3f507e61972388c3b11d921b12386c2b507691c2e17783108e071aa472b434981ae010c138870286830d0432783488e0b089c798842e8e0701cc78c470180ba1cb22b8c05d0ae114b603c852c8adf0a442b746ff80be3d0a37ec0771f011bde1498fb88deb01e437f46ed80be3ba2374c0731f0d1b9e3448e6a8147062405143cf80ca0f3a372c1891fc50946039825080db0164036415f80ea057a110c05d04410236039808c84ab01dc12a416180ea05820b2c07502c910be02f842e811301cc044416380ea) (ReplayFast.packedGroup 6 0x136c338828b03d6013c7d14671879a03940dd8b4c85bb3c940a941bd879a0ab416e81bd02fd0f3601380c504cd0b7613380cf03d60b7414543c38cbe2ef207cc0970a96114c22a807f04ba2dc40bf853f020203e40d4865b1ca20e141c583cd0ce2072c41b88b11efa0a2c15c83c317b62022458cbdb0f5119c601b8bab009e0a2a04ac54b049a14fc322865709b602544588b17129e3d542a586871b421a747c486ad14fa29ec5338a6f0a2619c258bc94f0d0e152c58b824d1eab27ac7c78a169727158c2c448b1812a152c29f86570c9a131c1268f8d17263dcc7aa86ab11613d562a5853f098e193432b80951f1a2e4c7aa8f73896609347cf8fa10d5a3dca7c4c45500fe3e247d181eb0b8611dc16b828a9ee7114c61d8f590bce3dcc0818fa69ee73dcc4674fa797b6139c2888aa89f3f1ac435786a91f4222c67c788b11c9628225c9c6450a962e4a7c7c38f06f13d561268fa71f1e3d547cf4fa79f4a3d541c788b09f4b0e3c4fd4fa384ce031401b4fa1945622dc2878f949f3f0de44584f8f86f227ea7c6c4db0cae19142a584530d0e24e47c6895b1b4224e47ac86570c9a12e461d896f12820e3c7c185e712d13e362a584550d0e143c7ce89410d3a1ac43568f8f12e207ac7c6841b0b853e761c78f6e9f3307ac2df4f8d92de19c44b140958a9614fc26d865b070a3e3425980949f232cac5374e4b82062c9a04ac25d04b60e2c7cc845308aa01fc1c58f91006e025475688cf1c96040c06783ab192226ea7cdc10319213e667b78a669f2b040c2734f919ede217a7c6c6870a9614fc322869d0cb60e1412e84db0cae115425a8f8d0d563e3e03f87b3006e3e244a7897112de258c28886709f1b0e2c7b7895a9f13109c7c3c21b0b853e0e30886a29f0332443e74e4b94ce233c0818e4b1efb07e418b4f7996562a9a7bbc10306253dce47088dd1ee3158c71a4f6d82060c5a7b5c1b11ed30e3c1e04f67841e17127b2c5150ce119e633c84409ec7083c1454f6186d209227adc2af0c693d660f882ab04cd3d560818bda9e3310f42f44ef5820613aa725c2d9051532ee2738c978c760c4a61dc2af0c4530c602e8c30985303640da4c21893230ea1dec19507790b2614e82c8811b010c0464c0b80ba3bd25e9c1931c952ee60e58bd2975b00fc6144bab854e308229dc4cf0a751bf614c86fc8def037437b46f589121bd2376c29b0dd92e762a78c969737152478c47b586da32ea2dbc5f10b6d1d661598c0a8e1b0694386444d833e1d62051c05b01450dde03a868700f22eb452a8bab00ee2e747c78b9b06ee2ee432886490f69112e0618065089a1a1c063844b0b02002a6bec1191af91a3e155868e970f2e1c7a8809c9ea7117422d83fd0a7d3d4600f80211e970984066845a9e93175437f4f4580423d0e24a845a9e831a6c79fc53f0cb60e2279ec07500ee2b7a5c3c0b90176098401a845a8f6b17542f788768f1f1e3c3da486f806a08da3c7cad30f1e181c414478f90de2e1c3c7860b10513ce618183429e670dbc72b4f318cce31ca797c66b068e3cb632c85ea9e57036c37f4ec99d920ec2794c03d11393c9e17e83849e4b1d440aa409f81c6027a791c26b086d25d625082af0c411bfe4ba86fe8453077c1144f21809e04aa4fec5f70bea27f278fc40517e1142628884c90a113c6e2a784f294af29e42028a568dd300ec3744f1989a614fa78bc5a9006d3c4e1c483b68d8307c43604f0d86ce19fa767c5530d5e3b3a30fc1e9046d187630e80cd0c3d20c6288851310613c2e177863c9cab175472a4f098aaa13da783c70f0365078e0f1863c908f163c4234f05818a02d41b482ea9e070d643f04eff832a2e623a4c18901b21d2277dc58f029d3bd603b81df002d3bce32b84f69de315fc2b18d3e88970184282844a9ddb0cbc37247498e920ec2046c27101193bae3008ce687a30f4434e4ee98c223b961c986a29dc706c42c64edd83be1c0276dc1fb062d3b5e14b8f4a9da700ec3884ed180c60912767c6050d393b360318e849d87163c2bf4ec18b4216fa75fc6651c9d3aee3bb81b1104117b63588db28bd317b432585e89ccb076c7324eb987ce112275bc4cb09c93ad6095814c9d670d6c74f4975802a001c4ba4eb18c0216f2204c4090d8e1b2a756c38b1edd3aa633483570f113a9e304869c93c70f8c4f14ea59faa0b1a751c06500c2351468584ff1a7d38de31185ec9bef0dbc2948df71bf138d630886a09bf301840328e1b1c2a13fc6c64df7818e030c2bf4ded9c6a37dc6f685cb1bf138d67518e350b9a38da751c5cf0baa38f2750c0651c293a7e06280c300c601841a08669068e1e2418183b29d2f0e4c3524e8585720912739c54d0d3939ae03280631cd316842f5439d83160e72732c2910e011bfe37f81b29cc3195c32d81f69cbf099c72ec3030709396e0ed8e55853e06ca729c0bb0172189a726c0ef02da0582725c52f02c939261ff865c84530a5c1144e4183e20982706c0fd026d377625083ff08b514d60ac853482ef021c0bb4db38d121a726d0c6b30d39367e39984409b1319a4340c35b0d0135fe28e8d969afb0d447464d7b833a3012675c69b02fe05f4024809c99cf16842de4ce3860204541914cdb8abe14ca66bc411084200da669c36302a101a600e8068999f0e4c1e04cc98a362df2660ccc106f5))) (q (q (ReplayFast.packedGroup 6 0x2a344744b138d52125422d80351eb60982546c92914b22acc4a2c1fb04ef021c13b4923806200cc7a548e991d2258c4a28405010e11aa442cf51164e116c49c8e62906f012c04d446794fa336c33a43ff8362333a04ac09516260ffc233467d85b62a32233c2db050a0a1c10680e301350ffe233825d012a392c04a825d08ce248c44286950cfa20dc1ff49238d52392a442c4670cc2248c12e825b012a2bac4428c971dc6328c51e4ee395523ea47b74885910a1a5433e83fe9c97325c16d8e4a87ff01fc66b85bd0b8a0ffc10d80369ceb07e41884ca385be392a64bcc9700663d0a64bc5a10b7e16f410d83f11cc6116a491c6af0a8e36ca33ec4db0a7d119e33e86b105be3b8c2218095192e39d433e8ca305be1ac453e8a4308ce248c4d382ef0ce616cc1884ee39e62392a64bce750cfa328c16f80951626110c64b86b11176040c4918c91133139d633e8ca305be1ac404a8b1314de235c081892319222702491c39f1245328e04a84431945392e31a849502ad328e4a78963128a325e20284669493325c274467d812a2c4c3448a49142e2304651850d19b629f407c854714ce158c33e8e970cd2269a66dc513097a299a651c67514fa03e42a38ee314cd2926651809516261a2466d80f90a8e392c73a8a49080a39ec28788ce9cf7040c73d4a498a1e292273ac50f1539392e7258f65020639d45ed8a2a9ecb319c45d4e75820639d47718a489c9728c454e8ee311ad336e65180951626336c725851111c629647b1c1031d0f101473dc4c909d1392e72581030cea296473ac40509d5392e33a88e299b7328c04a8b13194d32c62878aa0994f2acc45888d6994702545898689129e328c07c854712b622644a081b11c95328e04a894f12e2258c4a2851118cf13246584bd787ee127422d4b719ede2a82589c54d0a7e3cfc26d83fd04ba116c7318093022e0602546c20f0509025604a847305b60a1a3b6caef0ed927ce05d84608957135425548e18ada1a923d5c6691d0d19ee24a8460895712ac23045ef8ada1a82299c55508de13c213dc3f104f5105629084f2837b134c0de427b8a4213c20dec51f1b2d025604a827b0ab2025c20a81bd02fe072c29984431ec514ce33d80970a6617bc633824d088623845b887aa91c33e4454645ef812e156465345338bde09342998ca28f5727ec5158fa506f117be04b85590f563e647ac8a5508862c4c04b89f311c217bc7c48aa88bdf1ab43338e750bdd23862658bd711c23e225ebc9fb153a2a8c1788bd691c315641e1864911c21ab42868e7a93e715644f9818118c304047774a8d952e2a147b28a8c95bf2a6471f8aa88cf712cc221867a91c32c3c63041bd812a09ec04b8443037a253c66d8a5e837b025413d841509722b7c57581bd1ef2110c4708b7115513de61268ca393e63e3c5104adf888612e433d41bd812e156403f82df0d6212ac0de81c907b9105613d809515be1052630c4cb19462fa229cc2ef0629105629c8c611ef210545374f79965629ea630c4150a72025c2ac84431f5e2dc46308f7915393ebe29c8a8d16562a5a72fc4b7019d2c4e04b8f24882b097420a45398a72097412d86890ab22c4c2998a7d07863e9c50b8a670abe3a5c4d38e5f1f5b0e2c3524fab83520f027d3c65f0d561a72299c4cb088614ca589c55914be2a6432f869d0d562a1428785591626040465d4f9f85720f1256fc09504f6025c29c844315be3e7c66dc55919b612e45334cdb99b618ec64481809f3f12e457584cb0ab21a2407c844319b62aa256fc5590d1203e452f8a9916c612e454249eb85b60a2a213c2330bd1071e0e3817e882b025c4f58415084e031c23049eb892a16f41ff8460884f156403f8415084e00dc08581808a73253c22189550f66096c04b855900fe2dc44ad817f092a073a13dc27b0a72110c7d389eb1f3e23024f5c24d08862b7c7cf89ea9f4f025413d8fa70a712b7e0ac8ade91c31aa47cc8635054612544704fa793e6232452f81031ddd3e6625082af11c114e604a827b0a713e4649c8267019a1184593c3ff164d3d6e1518f5a927307d47cc45398886253c49c89551132056429c48e184ce00d4230427b896a09ec4708f9114f629f47d58fa114e93e467c884b504f623845758fa69f5717d43394fa784b6097455e8fa711c53ea61c583931cbe273a7d3cfa71f422ae27d3c611020632444e78e9b1cbd3e464a7827b1f213e8620d8ce69f232bac4b84e51872624ba593c3f10b79238613d84b5012a110c4708fa71f223e845958e51164e2a327d3c9711656258a470c96f14f62a5c4708abd164f132c5934fa38942188a7d0ca991f3f132c2994f919f2229f27c4cb7115313d8e5338e3f14bd09ee24a827a9eab16847aa45338ada14ca792c2d71ec519ee4ad894f16e2255233ccf2514f509ee04a84b51f1211841f883ff07fa30ec12e825b14aa3d547cf827b0cf619e432f86890cba0c0c11b82489f3f19ec33c865f0d1219741818237048d19ee33d84409f1b0eac1a24f898cbe1a24238869c9ee7092413d82469eab199c2f24f258c2229d2470c8e1020629ea5decbbd1551394608188d69c97143c2c64bbd8abe2a625c6c55f1d2d2dc62658cda962f15b470848b18992392a07cc65f1719025607c80948ce3132459340f980fe1154229854b012e03e40c0817f0a7e) (ReplayFast.packedGroup 6 0x218e1b18bc684eb09d4431895b1d062aa2431c8631fd229f454c850f1eb5218e13a8adf12aa3cfc13a89411d2e218c4974adf85fa0d945734a978426170252fc38b1e4d24e6373831c84eb0c342e18f3f04e9244e026818084eb170c13a854d0122156c7e68df714de217c5d9865b0c9e150c03f8ffb0d26400433f814b1ced217e2e1854d012229bc181866904c224e400f86932002037c0a2867e8d4f08ec2f5427584ea170c7f4885f15be218c33385a114be1a9c54b8a21122632ac4d846a78996157c35386930d3639dc28684e71f6e1622431c8630b852b7e42f886315be3d7c54b8a2112263fac655c2bf19553d7e2af8f5e90c73fa44314a5f94be285c5c689a697670e245d983849f7f158c6fb4f5f9ebe3a5c77386a09ebf273471a89c695bf26c44e68adf138d247621085c084eb170c13a891d154e31cc3278667070a3d7c551491d8c02247449c4cab85de1c2c1e2831303f206a408085bf0d3605f2431c3030cd2098401a8fbe90bf3fac30086a7927216fc1768e7484eb3fac2e18a2b10be2a9c13a80910ab638d474b8aa31376199c181838504c20e2c80386a684eb24645158aa7057e3fa45338feb150a132c431824d04e609d40fc80810b7e170434d840319560602431c38707163f3a42fc85f10c63ffa537c607083629ba803c60f0c222a8c11a85e6a0033f3467580bb0afd170e2e188dd200230840485005876a0ba2800c54d2001400e24f845aa0033fac3008eb112721084208865b06120c2c731845b0a8502462a680910a81237646e897111ba3fa48008b63129d40067f48aeb12913ffe3008ffb927229bc184830b19ad237646e8ffb15313ff611685ea9ff73fec7ad850f15513d6e7ad8aa89ff73fa453e48dd91ba3a4c7f48aeb14b9237657588dc9ff318047604ff18c02171246ecff11fd223744d3855f05de19d435283130a1a0e4c0808a171fef07247fac36902a923767f883030abe23727f9c38b07093fc67f48a6681bf05f40c080df01393fbe10a85c49fdb0bbc1984feb8cb216941304fcd817a3f022e1c41b0b853efe01884dd1f99336e7eb83828cdb00b413045c39f7e12d435a86070b863e8466d866d1f9a16f432c82608b87195c32d86e70b853fa620e8fc89fcf020423649558abe255249cc26112720e227f2c49f0afd3f8e2f585e50462188a7f0c19d02f93f761c2838700fa3f5a7ecc07d070d3f5e184830b006d3f4e03d81808cf719ec2424fd1842a17027e7caa71232304c5154fcd8cc21a2418485a50cb93f2e11d867e9e3b016c78e4fc98aae046c28f84f89f7719ac11985a10bcd18ee263863b1f753f16176831094df16f453785c49f8710747754fc1819206941744fa18c0e3e827dfc6610c0e235a7decead1ef13eee64484f69ef319a418183830d823de27dcc6070846339a7dbc101035205f27dac35d1f6714a435f4fb183f217027d7c50f173d3ea615f862e9f4b07e47ccc5a10b8102462a68539110a181c0484f4384e20c5a22fc3f108bd2b7e2af8e348a67012404c445d8c0e16f204acf4308ba3d0c04a84e489571c2c4dd427b928a26ea04ac0951e8609ec2218adf095614ca7c8c5210d793e3e3028db29f1325144e7427b8aaa125423083fd04f53de61ae8f38922b26d44a289149ecb19ac2d4865c9eb7157c2c34f538d820e0a130c389070a0ab41304f5187160e1a7a1cb9b01293b6e08081749c93169410285be9947169410485be992f0d6425c45338cea14342994b8587e23d0a589c51f09e5241e64886750202143427948e9970a0c4246bc6891c9d12e61198ca288bb125425c845c917718fc32185e4812b025425a84e49133193c32c85e489cb125422e409589ca025430186050886392452188c116262432447c5051ac1139604a86030c0218142218e4911d2235c44c888f09ca22ea474c6030c02181464b88e902063b6c08189069e9714a472b4f418c760c521abc30317de0e7c33483570d820d0a79fc5290d793b8e2b186a09c931a6c4428f40994f14544ac4b8787163a52593c51314c52a3617283d88123152c22985390a7e195c32d86e7070a170c156847704c205fc04880271af529be32c86e6949f19ac1a349238ac623767d68384838f0e4c7b740918122071a346c1fb1ed911ae3548466812b12d404a415b85ce056a233c66906b619fa04ac4670a7211ac460809508d624345218087088611a2235c4670a72025423588991176223c272892311ad13960fd8405149e238c2dc86370b3a139446e850d0d19293e2dc86370a2213924a2c1fb0e1524763278c728a73153479f446b924602544a2844308d6040c221890716261a245278a590a72197c1818669092a116c1fe8e48920f241c743891c88d719bc081816714de2a34043846b080a329a546cedb149d29be0818907123a101428884ea928b110c4748923964e3d0a442c9231ea22e1c360807f1ea605fc06680cb08ae398c29f818105d207cc3268139028a07241a383b488cf1a2454688851182153407c8466910b2a3404a8923110a09344a28a8d129d25164868a43128a29ba29cc907133207ec29c4e4b8942033a66dc303073e0e12651c66b1e71325e48e8a4f1627021c2344a8d812a248c4428b8716262a3457588e314b22acc2a68181080a14fc08084c709d12a3604a8aeb1626248c442824d0886)) (q (ReplayFast.packedGroup 6 0x10562ab8414a07318247b34b378c0e2cda046c0d701192ee63558bb8994718246514ba58a922e92788c05b1e212e5e3598b969e873d0c1e25037877e35b61368d6ca06b083c76050338b7a392466b5031826e0c0418f502f81ce3d5a7e8c51b1e3539ae18383050cd639ac2d08e3f19ae3f44671502d8192032c311502b80f601fc242502980fe150a813ce1b0a0a384a812c133068d408e326864f01fd40862d184170b79407e1c786a2a03b0ecc1a1501b868208e42df90198cb2192c1a250179dbe1b2a80ac0bd0afd177e2ef865ca0270d641255011834a0eca807c66b0bd52d4e5a9809093c33f5c2ab8e4513c200da806c61b04cd402e0ce8bb297f70bec5fd4b538d122d4a804c11b1991401e20b84d509ed40161358378a00301f41c44fff822e01527fec1a507093fee2bf854084bf0a8c12f4fcf83d609927e6c2fd063d248e05b89229f8b0d0c0a1834a9f8304640a84fbd856a189a4c5c98b0abe26327bcc54d09b62c7c7afd0030a852e9e26784c914c127865d3811301fe05040be48fb91f627827a9c03d07613a161a380fd0cb9397e2df86590639044608880369b130bfc180803699c70c14671471b809a1c6a671c307006d27864f08399132925ae2b1896a98cf338c19182ff006d2bf63518afd0d412e9e2ab8e45006e044c2794b538aa62d4a57ecee5071e25f42af897a94bb06ec0d349d582320c924c2c51512f125ae2b68a5c92ab27541cc898891f70e4c1c789848eab15342a1466d82fe051c0c044c38ab223ea258c35d068512061c78f8288fb023c0bf435787421d520dfc01900520194215844081f306fc34480910aa603e433186b30d3a0d5c30681d1098633aa1abc6890122154c33186b30d3a0744240817e837f19d40df42758be617dc4b541bf81f202442a98c671cbe03e43318091037e1abc1ab866d18ce072c04886af0aa616647e684b10b0106fe13a8303037e03e423e8afd0cdb02442698261006a2e9a23ec0f918ce11f213ac955037e09d223ec66d0122154c08d84f908fe060a0dfcc6701f202442a986891f4e18340df865b08fa13c20dfc0910d56319c6c4809101f21aac2a986891f4e183433181be974f154c5cd8ba70a85221605c80b7076909d64428928837f02442a98689176606fc13a4e5f8cb62be2633c0910a3603e24aac0f905fa3d4a497c35f1635245674b892e8b270a9c1da40f98cea03e22bace83063915ce06c83b084eb319c0bf40f9812212f413a80f906060bf432380910aa61a244aa860d0d3a15cc53e8971122a3adc2028a588ae7024435983030cb6154c58f85430aea15cc2c9807f08b605fc802802101720272633c55309021a72336c1cb012103e6048864f01f112ae6338a5884eb255472f82750cda114c255466d8122154c7af427584ea114c5304275907a19b40488553070a09841c4801f04e9397e04885530d123e9c30684bd01212bf62298a9894c7199c07c495589660242491c0bb0b0109ee1c98c1281f31aac2918e7681233de4286827b0122255407c8aa11246196c17682fd12ae0c4c080851114c6155c279495584f603e40488ab30a263de248cc403088109ee4aa892305fa256c48c830304f52556491865b12aa155c57e86751cbe03e449489550aae248c32d8e849cbf248c17e80f90cea25c24aac92306060bf44aa8f790a2a253c4d38945121928ae0e48a2a9247248c7de8e5f08a62a1278bc5a71e2d3ef6491895515d6299a7c4c5a91ff93de633a89549ea7049c3738322951b1ac45464f5186b2091a742c1fb062e0c4408086391f9e13da229c4530709397e2698e5e9d07080c10880369c7f19ac11985a7086617aa655c3b5056a0ac42f4495581f2024455980f912aa2aa2515c3691635255607c892901f2255449183031109235e19883bf043e3a12442cf8912e1166e27183168957319c52343578c06235a07cc59b01222a742cd89191d06256c0fd80f906ae12aa07cc59b12323a0c4ad81fb01f22a1438589bb1ef2114e1c588e081f322142cd854d14562464741895b03f61a2407c8aa7057e114c32d8389049a09ca635c3031ea63ce22cdc59b0ac61ab4352838b06da31aa2cdc0911f7a3a0c6558fc50abe3a5c2af8f6f1ea238fc350838b0d823f043078f790b3616741c289c70c9e179a7e0cf6f1efe3f040f34fc5920625040fd8f6f07163f141c24fc187160bb41c24cab995628842b18e971f813d467a88f6e9fd70d943414fe586de1a0a7e7c4030b713f067b7838b1ef226c27dec56314623ef43528fb78726270220ac11b082903e630180f8910b153472f864d0cb609841c4801f0d82037c4428fcd0afe2ecc05d835d013a0d1c09c817e995732ac2a68e5f0cb63d7e336826107120e1400f802704eb0ab413a88858a9a22142a04e5f8a9a2c7c2a18fcd1fc932ae29487ab0a9a114c32d866d176606ec7e0817f08e61502229ca93163e114c7e6857e94df04ec09f817c90bf10647e4472d8952397a2e1c0650e590f261fd82c085d3100c75842759702281c0bf409194de32ac13a854d01223f34174885f1766196c1e1cfe50a850ba604885c30a9a1a241e186ad1f9a15fc06080cd0176127c1748ceb0a860f24326867e99570bf46554f5b986e3c9e07480cd05d532ae373811906452b7e06584c491bb29a433a427584ea19bc46e895585fa) (q (ReplayFast.packedGroup 6 0x350c6798d191a5a12241ba82991a061cdc79a8edf1e76057c06a816d1a36051467b4d0380fe410c6a14cf18f12340c2828d388f13199c3c486ab0b1e39da3c4c0c12029008e33380c1005e02fc05e802300fe006c33f87890d261a5435586a90c4615fc7ee85e90a822b2c11c8cf11a7634bc315888099e333c44228d1906ea1fd2678c07d1a4d2b2e05f80b300f601f4125828905d51efe333835b18151c1656583591596171c43e87e306d220941c983630f7e0bbc73a836300fa34a403d8d1d1a7e3f6414187fd18a608f43824acb959619ac6054acb8fc62b2c1bd882495970e4c698437b80f601f47ec837b05ae2b2c3498286981708cc2f5865906851c1603f807b0e0a33c469b8d131a06348468e83e701e20a5c0ef804318151c1603f83751a1e345c67c848907ce0cbc3824b7980fa2de268ac07f0a82030405985470a96131243ec87d1a2a222269ec0c1017a160268acd1500fe030405e866706de34f243ec87d1de20dbc6a04ef190ea17c444684bd018202f4778886c9a83345403f80c1017a350469ec67f0d2a1aac2bf85411a7a213a6a0c0c1017e00b43348627046e348e6a085cd1a4521f643e836f1a653bce10589d4966f15542118ef3166d0f36144828b079a2d32839c4d915252fa60e4811b17d13e1e30484291f0d038614480e1013541c62d28209166d41be105828484eb09d44b085f512c941b64ef85e6844b076c112506b83a21662834c1db20cf0a440d9406f80de01b223bc477085541962208a9181c611fc5485063887232ca830c6610cbe198c82fca7314fe17c453c505d806208da46bc2ef07261c2c0fc88d6a0b31984331905920b717d42fb8a6ca0b31984331905794e240a62f98a7685a70b4c11782488af31a6432280c1205215e282ac4ff09fa32fa829c35f1519023e047828a8fe7198c3f95051841e18242df504f8aaa108c278504d80763f1a1a4c3bb05260d22823d0470655412e33186870a921a72824c51b09f140d634d82869d67155c7594f4980a213c271cc609206938be25387289c5b181c2e24e0b8aae13da3b0c34f0ec1376603e82af205d277670585cf1bb11c162e7829d0e0926464ee8399132137c62488f48881301041f284650812034c1d84def855e099a121c233048537a62aa84f8972b2c346f78e2d0baa38e2586cb0d1bd2172c6f84b0d8b9e17347174b09961a2e540b78b08961b05b40b48b0c9a7f21d43cb81fb0f7d1ca615a8622836f06dc3668728970b11bc5c24d3d9a7e14bc69e50479faa0b12822c5cf0dfd3e060d183a51f021d7a821c3e7091210ba80bc6b30a9e146c0aa8599029e13cc1aa81a31c193efe78786f69f03030464685809acf01dc03a8d6685f3077413582f89e0f376c1978e0a84fb3dd413e81f69cb72a6c5368515155d1cee24e83f705811c062e68e5b0e2e1b742fc400f8e7610bc00780150e012d9e3008b669817302c7834f478c0a0a12797c35306860d1c12483a505c61d7a795c0db1d4a0ec21fac36307e93c0e6c48037021a0c7a769ce451da53b561b1831c9da7048428f84f487eb18041098e490af616fc19083f500a2043401b4bfb8cca2fea764c2e504953ace72284f09d5b09341bc4ea383820e9c1eb4ea18426384a45fc511117d3966119824885ef0b9435882f69c371784220434d869a3a32709c34d0ec137e635883dc974311cc5d04df380c23f726efc5d50b9a385a6e5c2911e5537260ce8ed49b0300f4077816901b2058480b83b0961f01f415580ce811711940454af98b0a06346144107807a041a42cc063048d20c6749882081470364051803d1d91141e57c8b0715f2031c061857f0796018c0308b0f029220c46fb85070fc23ab41a04507829214346c08f6f0a0e0cbc42c4b0f87962c3c7df856306d2208474b8f028a0f13242834b0f95f214341e58061161e05326c0c51f10792be61e58af900c2158c0a781a90b152be606380c30afe0f2c031806115f2158c7518df7207637cc6cc8e1b028a372c06c818917323dba619c0d31da52be64188d811092031c061857f1bf237dc080811b186637dc06380c30afe0f2c0a283551d762be46e54d819bee0f2c74987ba986732443f04af98796031c061806500c2158c2bf8d8109fe3722434c55715f121762ab811b1625212674983ca9063158c1e54809883a3ac23e7c36902a50f2e418885d079621243e743cb906221741e580c70186019403185e90c1e15fc434832f101121a6418885d00ca0c9c1e58e1310d2031c061857f0cea13f427f8ea11c4e0da46554809879621641b48ee51011216603280631bb614146ef48319c2621a43398e1310d217cc42c85c70cea00a42868831083a367a1e5c3cb0a1a3962424c06500c601841ac8f2e8f5300fc61988488797384c43483cb06d20d641b187cf0f520bbc72c88311912384c43480c3016a01940318061029e075c2ab84f316ae193432b88591e8e17ac42e4e599c2619d443443cb9c2621a403083cb1062362a1e5c06102a204040a9812102361ea472c8f8100c601841a083cb0491384e7598df700ca141427e836f0a52384a759cdf7018a030c0308eb30f9e410c2948f3f10120ed427d83931b21410e1b7806500c2361a820c2f3071a0cc281fc6050d620b7c31a503d81360a2a673c41d19cd40ee418883d0a1e21a2261c0970985) (ReplayFast.packedGroup 6 0x1dae5bc802307720d8c0b885f3017e02f417d88790e6f08cc335901c83cf049c3df416382c60dea0b8c37b02e2058e16d816282e31e2c00d802d02e208743d787371022008c0f388d70fad079e1ac824b057201f41e283bf0cea06a41c5850d17d6055408081e68e6f05c41bd801b005a32541b482e5043a092a0b8cb790fd60dec3b587370cfe24bc0808119035205c43b747378ed62de440887eb071e23821bdc02306f61cda3abcf7d048d19b62d7863c88bb075c224c75702a90dee336876b06f620e401184490806144475b44498b422a5c7cc87b703f21c2c7a687dd08921fd220dc41b08b91dee20d8e2c8dfb15640bf466d804622042fa887886f70dec40c8365018202f405983690a3e107426281d50d66153c5ce87cf17ce38347c083da86f70dec1b280c10166182433684c486f70dec08087a71102008c2fa86fd0ef61e3418b841d1f491bf63db807d06260c5c7778c1305da07e41c583830dfa1fb21bdc51f06760dec5ab47a7817e02cc66281210cfe1e9a3dfc5571fa51ec608c8fd28f4f0bac1b18b608f3b04043384797887217923b8c4bd18dd1dae4278c8d0d571aac41c475786b204dc0a74737910217dc43846fd883a3e621b2c60706c91aae57580228cff0d34111466d883a2edc5ce437b8d36030405984c506cb1554211902a8677153c28c8b5685e71824792429980f601f43ab41e786260bc418b81fb0fd5057e01187710be61dba011c0231111035606080bd00fe3fea011c023018200bc16086670a523f92041c2db0c6901c63058e4e8047008c038888901aa0bec1a786690f561bf41a2813d1d1901c6041802316f202fc05e802d046e088c1d680710ffa1f9c3f6836502be2772038c0230446020c0f3882500e22052111cb791981079e04180bf005a08dc0118b79017a0ee41d6829900e21f8c179838d06f60d8c3f180bf017a008c5bc83b9075a020c016823718a601fc1238249044607e4109820b057221d43cb859d03ce215c31e84c704f216e4549833a80e302fc05e8b79075a00b411b80c1016601fc1b28247049201c4105837b05d61aa433f87370b02189c5ca8e2b0a5e213a14cc8790107008c5bc80c1017e02f403f888901aa0d9433380830cfe08cc1da86930d2a1aac354857f1596150410582390fea20643c8876b110101c60af83990f8d008e01180711111058e03d807d190101c61b7807102c6035405f80bd0f7e0ed414c87e70f8e0e646d7429980e2035462982990cce19b214cc0d5017e02f403883b50f7e058c0168237048e07e414c837b02bf0e3c0af437b9b6a173c6d142998fb61ec2038c16301aa030405f80bd00fe19a4233835b08d61bf41bd8c0b0d2a1aac311857f0a821e7414c807110f10a6642887f910ce157c1c78db880e301fc03d807100fa18446d58dbb1b7e35ac6e08299072a1224069904c8f3b207c40a880d100e18442af8dc482c703541b781630f121efc3f380bf017a0ecc0608c530f8e19b41cc87370b022c5c4034163817e02f406a836f0f7e0ecc06081630f3a0e3c3c48c530cda1cdc2c08b170f4d058e0b187898a521eaa0b1c0bf017a03541b787bf0766030403f807d005a314c33686670e6e08dc3138581048e07e43ed8789161a058c3858e2b0a5e1f323edc70b0fb519b605e80b300f600ac00d86830cfe149c29086950cda075c75a47bf817e02f403e837b076a0e1a1bdc07d0dfa2faa06ac0bf017a01f47548c7306f6193c78940838cce3a24041402381aa008c444846708d61a4c34a86ab0f7e030405984c48f7f106c81547898f1217342e58dd48f1338142e78dd681ab2224011878910f202fc0608627005a08dc06a8d228f13030405f8f550c461804354878881ab173c06a47898b42199c2f58fcb1d811dae1c782bf108a38221bdc36906f51d1e3278f2c8e8b35342d98d588e6f01fc32687050ed51c862bf87058a8e150a37ec0bf017a11241d9433b88ca20b2011c02310f21bf419d802310fa172c38285f10e42223439b83531d362a3239bc7fd203e2092390cea908d602fc05e83b30182189440f87f9071e34ea382c0c1017e02f443a87eb1d520ecc408838f1a7611ac31246fd8676112618190008677008c43e80d50b9e21e20b6c3990d49035605f80c10c4e03520b1c3750fce057e1c987c281ab02fc01682371a4a172c43c4083818202fc71b40238106008c1c5887d0a0a1a92041c023018202f403f80831a7a15fc2a385430c9a195c2f284bd1c5d020e011807f00fa020c6888d2b19fa34b429780d48107020c01180c1017e02f401581370cd60cdc19d85e90c463a2444440d5817a00ac09b80c1017e01fc3358337067617a480786230cae151474488568107171c43e807f19f2342c683852f091e0f9c06a829b051e343467f808308921d0c79a842e8107342c03f8d0719f214bc31980831a2a215a06ac07f1a0e0f9c67c848f0a5e01ec6778071089e064c247805f0e8a079437d82811c9a035427d8cf519f6051c68440838cce01fc683807b19de0304059802f0036118c2328d050856298c56d84c4804721f402f807f00f601c403e87050f7e314c67887891476008c67c8cef19fa342c683852f091e1bd414c852f06ea1d1c3a281e50e421bec1408bd302c6020c00886fc80471efc0118c5319e206542e3805f00fe01ec038807d0a0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x356c28282c98b023582150cd4f004a0a5e14f8d65038a126c2e94197832e06346a38227909e352a0f8c2a91ead002638b8ee10e7a1b24217800900d907ae7618d5e838b33b46b181f11a9e071406c8d4b033606746a38d491aae0cbc39882c91cce001c367806c838b089c0f88d4f030a07146ad85cf001e0a744ed8d56838b07146ae807903e2353c1508d61044e10f46af8fdb185a30c46ab81a109fa351a0e2c1f11a9e0a841138185087235647ed80410d921b2c36881c50d8e1b5c0068d6508160a5c1488d511aa607ac499440b83e2353c02e818513023bda006c29f001907ae2e384391ab210f46af8bd714aa118c23886eb03d61d142fd851108151bae29581850192099c1b88d490a7e059432d80f1070a06846a3422781520a846b0848f1ab6089c37742a183e2353c0c281a3034a351c5cc8d56844f3b840e280af03e2353c15085c71dae06cc1138d5103b200443758d47065e355c0d28d6109fa10f46af46eb830a032c06481a31a9235842458d5d07ee099c2b5c46106e21d6a150c0a903e2353c0c2856b1aae0a846b081a31732351a2b5c1a51ac20a86245873b1ab907c621d81f10537036c67641f18192355411d8ced1a9a26443688f0f03e2355c14d8d470336352c79184371aa209a4720429b9aaa07c46ab829319da26443688f0f05423584616805912fe08ec6a689d9038a2da414d888d1aca352c2b582c50a0a09ac6ad86b91aa107c64bf81a113b6351c6ad829b1aca07c43ac456b830a066c0ce87311a8e35243758d5707220e3403a81650ad63cea4edc1a1034a223c6a349d98d922644676474d852a1d324c8c43b130b036c7ed497f8fc635344bf843a8e63066c398497f99da00fc19380db1aaa0ce46a387111a911cc64bf8d46854306940cf873085370a840ce829b1a950a86150898180ea3522398c88d1a950a866768d57054222346a5819f1a9235842498981007e353411c873101b6354a4c0c19f1ac2124c150805b030a3bdc06d843b9032354a14dc1a51ac2124c6a4818519da036414d843a911b2064446497f8d8a3522446c0c91aa633b46ab83bb052603643f18d4d208e09a41358e411aa1206611e8d548e9b18ac165473180ea06144468fc68877141421d8d5a8537032c05b80c305360a8414a8d511aae354c6bd81a1047a053221dc0751f8e13f40208d5f0876356236fc0650046033c602828d05620a9c6a88d4f1aa6077c39881b30e2e1b7c3a641f183e235440f48d4d005a009c4bf85e110fa20646ad497f806a24146ad850509fe35846af8827834a209a4bec5e1120b129416040a7851a018c01180a70b8e14c411b8d5100620a3c6a988b91a8e1414074874b1ac122e60d08136814f029c51b888d807e2142440c2b3094a1882380cd4d0e8a1c02398c0230b9e17346ad87311ac921f667681dd03f217846ad8d630b8e034405d803f076228dc3658d5d01d21aec6a9826b03fe1d141f8846f08b521e676383b090e3357439d8d5a90cf0f1c386485781a21f9a390c7210b0121466aa823b1a9921160c582930dc511264228449109f04fc6aa48458286355241ccec7044d174e14882971aa6174c6a8482789363b0a224c133026a1122412c71517fd207e2e78d6290331d2c447481580220882408c26b058d1d0e19c8d548deb0f9c37a87431e6a2fd2406c3351aa9201e03b8edc8ffb17542488f351d3a10bc00a8e548ff32e146ac47758e9619fe0118d62801b173433f8003800600343ba47f59dc21bba3f6c19f09461fae2c8857e8fcf3f6c67646f18de2351a3f1c23b1aa91f762488d650e96377425d88f88fb71f6c09f8d4a8fb7061c6a447d79caa356a0dbc4370776062c0db47cd8c0a0b6c83747c78f8e263c1cc89da8f8f0e4c1c7897e8f8726441c9838f13011efe30f824a8f5f23ec3d3c7a7071e05c41c989848f4f255428a87a1931a0e644ec479195ba0eec572478d943622e408189428f1723fc480851512091e0e1f18bf48eff295c557477181da3c423b5c1790ed51dbe6748cc30baa30aa029c0530855094606982508ed701240954477809a198433184768e6f0144095447787e211da355c6990cc6191429e896b190503ce3308663003e03ca33fc29f167905860c786fb0d9a1dfc0b0457d9706415465e445d88ba17342e78cc688bb30bc2e58c1e826304c407f43ad9ffa02521bdc1c30b3105c61c7839312f9058e2be80d5019d057e3548f3281833a0c190402f887216f2011c37b02be00bc060816308ba008a0b1c41d0a3e3bac160844082bf0dec011801b005a05c42f98163075a057c3c1878d06d20b94124824b0466088c10e415f803600b40b1815f061a08740b881fb075a008c2f9867f102a1aac1ac89450f8d1aae12382330e161f1a33fc01b005a058c0af830d043a05dc1bd415f875a058c1bd801b005a057c10e87a102ef0da4764415f875a20641b1802302e217cc1bd867f044624bc17284b5020204640d482490466057c0bb8826875b0eb4355445d8ee219d21d6c1630f220dec0b883ad0e6e02f4059802b0f6e147c1dc81fb062e040425e845c8e6f0dec25a81630036155c08d80de875b0d8c5bc8023077205c42f980bf017a0eb43f6876b05f61cda3b5c7c318a619d428681530352333a1d6c36316f20ee40b180bf017a1dac1d6807b0f221f741c690371c85) (ReplayFast.packedGroup 6 0x3fa001c00f1a8e016c1468193056e03f40018d4f0bc235946b18d4900ea063c12c8efd1e1e077c6ab88191aa60e4c3a641df801e351c02d80fd16062c1415b80031a9e35240c7828d00ea09647c98edf0462064c19380eb00660074012802b038a0edc1b88fd70bb6136c0b281df14aa16042054259856e000c6a78231004a00ac0e280d1072d000e0078d4704b2000a156cd510fea3b5a001c00f1a8e064c1978d57051a0adc2e380fd04520c9c0e28d550006354c1e383b4800733b407e82b70b8e0a3414d8003167908a615382ad1aa6354414d880681fb33b407e80a91fb503f6243800f1a8e064c21e8d5f1ac613f46b082291aa603f4073814e81fb1b4478786c91dc202a424382b70326009401581c5019e0b1c6a785e105622c3c6b28d571aa21d341c680fc858f0adc2e38193001e351c01281c5065e3b5c6ab8c051aa108a60078d47004a00ac0e28228856f00cc39942298ea603a46ab89df065e353a0c9c2291cce1b3c67681931aa60a6c7ed4229801e351c1148259831e3522114c00f1a8e03ac0974193801e351c075819305520a9415382a31aca353c6ab8d511ac617341148ebd0de6212a0c9c02b038a0f3a07ec0fd1aa6064c110c8191a9d064e0078d47065e06541468ecb19d903f66a480eb001e351c0ca80fd02ca14ac0ef81931a9e0cbc2b68d6100660b042e382290e261fb4397839d1a95077e251849d1ac214bc6ae419380ee064c0078d47032a016c1468f3b185a355411d8ced065635320c9c033090e064c2f082c08327359424686ea81fb1be461687e681f71be474e81df00bb0cbc110400f806609646b280fb0e8a003c12c8d650566353c1578d5103be0a3402e881f0365017600782591aca0acc6a7805d1a920ad46ab82af1aa20dd41548d530536064c0668075051a03ac019870f1d3a3b7c2308f3a81f7003c12c8d650566353c1578d5103be0aa46a9829b056a355c0668d4901fa03ec1468b051606171c2eb8d5b10ae0adc0d94259801e0b1c6a982a3054a35446a782590e1e12ec2e38ed689770964387800f058e354c1528d4f054635440ef87d7001e033401982c084b3352400782c71aa60a9c6ab82a31aa20dd41528d4f03be0a3443f8258858f12ec6ad82c71a9e003c066803304620b0225dc2c71a9e33b402c8d49001e0ac46ab829b032601d414684911dfa3c3c25d83bb044d12ee14d874d1ac500360068d62858f0a6c146801d006212ec248871f1ab6171c21c8d5919da358c3158a030e021b4478786d7058e17e413485ab1aaa0d8c10e44bb853633b40c9805d1a9201d41468f3b001e033401984bb0ffa356a25dc2c10b8e2cf20c9c00f019a02e46a4828d004a00ac05280ad032606446b08d570e960ac46b28ced1a9e12ec6f88d5a8977071436f8d62801f009401581c50bbe033c15085d31aba1c5c6a48187001e356c2e98d5d0976171c39d44bb8bb2353c02e8d4900ea0a340158025038a177c06780d101621bec2e98d5d0bc6355c07580330ae20c9c2b583b6801f12ec6b2802b004a07142ef80cf01a217646a78d49051a1754248800e8ba7174c6ad84bb1aca1234221802b004a07142ef80cf01a2178c6ab85d91a9e352407e828d01d600cc16085c70dea1c846b045d3897635942ec8d4f0baa174a25dc02b004a07142ef80cf0bc6355c07e80fb00662c145818fbd0c46171c2eb8d5b0ba6357425d845a8ba700ac01281c50bbe033c06885d91a9e35241468489001f174c00746f580ba01d40c9857101620c9c37d83b706e22f4a2efc6f50bbe354424380bb0bc6355c2ec8d4f1a920a340158497088a12646ad8d651ac217540c988068deb125c24c8d5b1ac233b406c8d4b028213ec6af45df8bbe1f6c6aa45df892a352403a828d090e17646a7805d01621bec2ef8d651e763cd407580311aba099c1b88bd31ac2128c6ad85d507ce10ba2efc0eb0062129c2508d610bbe35722f1cd4901f603ac018838b0dea1d0c37d85e3094e12843ad8d608bc71d0c37d86f50e6235241c585d91a9e03f407d8031160a2c0c42885c70bae356c2f1885783220a34075803306ea201c230c165091214ac2308d5c90a3189c37a475b9aba2f4c1ba85e28e8b24146ad47438dea1b3c6a4819100ea0a342ec8d4f00ba1cc4058802b004a07142438857019d1cc6012802b038a03447ab46f5804a00ac0e28d650dea034406784990e61178e2f18d508e631a7c6b0471f8922123443846f59aca35240c8838b0bb2353c02e80fb051a00c42f18d5103be0dd437a82588e2f00cc012802b038a121c396845a8deb01d414680eb0e3e21fc37d8f9302ca1244246852b1ab61bae52a8d5c8bc70e1413345d98e8603f407d8031160a2c0c11b85d91ab6176e2ed85e30cb917665818b0501fa03ec018823708e235946a485d9092a12646ae8d611ac614bc37a45df97a60dc413345d999da00ac01281c5019e03445818b0501fa03ec018823708e2359424885c71a9201d414683ed005600940e280cf0ba7061c150c0e71a9507ae0e285051ac213fc0f5428d85420a346b282950875102e6b08bd31ab90a3624d82a1051a00940158031038a033c20582671aa20a3c6a985d310fa21422e9c2e70c41102e015828d004a0a84019801d160a2c0c7eb840b0c4e11c62ec85de88170a8414681c501fa136c6a386270bc2)) (q (ReplayFast.packedGroup 6 0x77e03f849f1829071634983d8832f158c54141958ac62a1a0c9c2df07b1059620c8de8825f107427a86571d6103f632680fd0cea143443440fd81fa193c33a850d0a22218c4a482ef11ae0c4c50881011fed03fe2ab84f3087e382a07ec64d10ba19ac57589a081a306942bf40af842e04a419140ad81c60262054cbbd0d41029e32c864b0685016e15a8c1c805305bc1a4400d855218cc175400588e63d145c04003801a016c6a780031aae0a4c21d400380b6353c40c8003064e016c6a78ced001a02bc00280d11aa60a5414780291aca35446ad8d630a62029c2e38d5d13c61fe2001c0031a8e33b400280d11fb61b243928d4880b7003400280b5052d00a600682931aae0a3c6a882951aca0a446a7880d0d71003600680291ab6000c6a3800501ce016c0548d608053000c6a38005091e039c02d8d60801b000c6a38005130200340c482a0801b00140688ced00b21b8c3774005815a00a46ad8065000a03f46a7829119da0a6c02c81c5092e00346b18023019e0abc6a8807701fe3cec6168a030872356207fc00d0052356c0328497038a358c01180cf056a355c24b81c50332062c6b087eb1a9500366b280291ab6125c056800501fa353c676829b038a04bc0068d630e4e1b7c3a683951aad02b60148d5b00ca001407e8d4f052233b414d81c5090e000c07f8d57180a35440568d650872356402083b10d92358c77085cd1dad02b60568d61000a03f46a78291053633b400180ff1aae00a46ad80650ee902b600280fd1a9e0a4414d8ced000603fc6ab80291ab601940e28493091635946ae82b51df1000e00181c5032500a600181c502ca02b40148193889204da0b2cced000a0a6c07e8d4f0522207c37f4029800a03f46a7829119da0a6c0e28d470052171c0b28d6509361bfc2478d610fd6016a0b2cced000a03f46a78291053637c2014c00501fa353c1488ced053601640148d650baa124443b8b308053351c00280fd1a9e0a44676829b038a358c2e788771b9614b42b78d5d1ac2016c1568dd912ea00a425a900281fb03f41558d5105663594002829b1ac618ac3f1872b1a9903f603181c51df235740b280fd1ab5059603181c5092e059207ec063038a03f46b0849902cb19fc06740fd80c6358c0028ced038a008c067849b1aca172c14a81970a5902961478810800b00146a9400f84720a22002cd630442001401181c50b9a173c6b28d5b0552170a002cced000a018403180651a8e02946a78d5b001e064c3ec832f1aae355411f8d4d007e0ec4364816501fa35920c9c00519da018c6a78061014a0c9c0c98d4d047e3552007cced000a01940318d4f00c202943a3800f064e19ac1a3823f1a9a064e112803f10f1003e6aa8005001e019403185e91ab601846a380fd90ce223a007cced00c6353c03080a51aae0a7407f40058442064c6b28023038a03f45a680cf1aa2001476b8ee1001d03f614f802319da0714066848701fa1bfc1e78d5a81fb33b407e80a48327008c0e280fa82cb3b8476c8e55002a2fd2097c29b0e3903fe6a381950de103f606c8226814b008c14d8d53038a00141e78d5b01b2352c6a384ff1abe052c6aa400599da03646a5884f1a8e0a6c6a982a51a9e0a9c6ab832f055235942e682a31aa23b5c77086c90e26399c052812f000a01b2054cced015210e46ac804107621b3c36680ad015e358c011843d1abe01940e28493091635946ae80fb1aa603f43f18d4f049203fc15a8d570de204fc6a58585077606e207fc1c51ac6008c032848b1aba1cb45eb40fd87ee019407d897d048903ee07481f080b7121c0e2857f025a3bea001c0031a91003e36487e68007000c6ad800f1a8e223c0c98d57005603fc01281df01fa003c81180031ab6016c2448d5d0fba17aa02dc1931aae00ac07f8d5301f600940e2829b03d6033c0078d47031e01d402d828d01d63e4c76f8229064e0edc1b881650a56248a114c07501fa353c0078d47031e03fc6a9829b03be171c1468570832703fc6a980fd1a9e003c6a3832f032503fe07f8d65004a00ac0e282a916b607ae07f849b1ac9077e07f8d650936071407f8d651aa603ec01580251ca6033a0c9c0fb053603f46a78193001e351c012802b038a121c06780e719da3bb46a540fb853603fc6b280fd1a9e003c6a3818f0006356c14680eb038a033415a82af1aae3544197837501f6064c0b2848f0a560b2207fc0fd1a9e003c6a3818f0006356c14685d5092203fc0f58d530536077c19782291aad07ae07f80cd0006356c07e8d4f001e351c0c780eb038a0a8c1538d511aae0dd4197850509fe1bb46b08d5f0e1e3b7c423816481ff03fc0018d5b092203f46a7800f1a8e063c03a805b051a3bf475e8e550ca633b20efc0031ab612440078d47031e0a3403a80fd1a9e17542b840ff8006356c0078d47004a00ac0e280d1019e126444740fd8006356c0078d47004a00ac0e280fd0536354c1528329111d03f607e80ff001e351c0c780750006356c14681df1aca358c67685cb07d9077e03a800f1a8e063c146805b01fa03fc0588e6701d600c41598237064e04ba07fc0031ab6003c012802b006207142438491091e35946b082b3046e033c18380ff09b6248a07ec00f000603f40078d470006356c24d81ea8327003c6a38075031e03ac1468f1081fb408c44c85e50cae) (ReplayFast.packedGroup 6 0xed4283805706de018429281cb029e040457583cb99221eea1dacaeb07220f2c3bb805706c63e6c3dd4391876a149402b806507221d941e587e1097a1f7c22086730bee1f541b1841d0f3222c43e443cb86de015a1c8c05707220ed429280610396053c08d879d0f910ed61e5805706de3a4c3f0439186de1f82082c51f0242219a062c1191f99030e109824680af015c42480610a4a054c0e58065089a03140619026818b01940308d871b1613ec6c640c380ca13fc27e844d1c29015e02b87ff00c220f428f815303521ffc29180c3076a1f8202bc7ff0a460184062810500ae14947d5815280af148c3ff80c500ae1eec0828061072204647d5814c87231ffc1e58523018a041475d83c0820b018c030838b06820e4c3f040c596c60f2c292879d10cd015e03087430202054428686750a461d0c0308101029a06a403180c50a461ffc3a1882100c204041e5814d02a214340d48589101e15942b081050fc21d8c02b83c1078a0e4425d48218202206e2928866901f01940308d010a0a34ca3a1c5230ffe203c18684df00c200940a981510e8606a43b58167039640ec69a8d6f1e861ba2407c52517b60f2a1dac06300c2031657183408187148c06280c3064e0e4c1da880e9027049c705865b063d203e030880f1b0a13fc70747ff9d3e1ffa407c06500c6018440747ff8ffe030c05a80610a523f04329480f9e0e363a3ffcbe10a0d148e43e881b1042204c29180c5016a018c3ff824903f20bac10785b7101d208643e881b0a46031405a80630ffe09241758e390416203c4188b2b104120c653185068fff2164291c8310ffe21fc2918675104122062828d9c8c4b20346c845238c52031c062806500c6298c29188130c4a18447198df50b9e38ea3ffc7ff06de20823ffc87f0a1a019428887ff0ce617dc220841d101d21fe40d887d897a20c61e585631bee20c223ec1cd08f921e6028891290e3147c2eb41d386d2074a2ebc12106c23a3443382230bad219e03081508baf2f0432d836110ce175a434c0cd076d175e2eb8f03081e3b4a433c2ff1781119e334846690c7155c27c412f8a3e04ba42bc5130a222422428cf590509213e03a8f1c817b02f45bc83b2908f146440fc54f09f1206672284f6902b1014236481187c61ff2406c80d0a0a13f4712480d9c4e13fc7144807886622623fec05f09223cda3fac72509e90d4603f87f506a1136e7ac828689b3136c26c47f98396154c0be44d989b200da3fac3fd17f51fce0ce81d68fdb0d841eb47eb94d22aac2878a7e8fcf0ec439f803d00051f8e250845a80030a4406d80011e551f7606d8ea514051f6e7118ddf1bc11f66492892b0be224823ebc19b026d1efe03b828f1e75086e304821b1946335a3dbc65b09aa135c7418b008f6713ec27e8d8e8eeb193c32c85e682cb147c0b2475b82b23d723a9c20f05b63fc4548828a8437086c2de474d806600840954743803200943a6421b962a086c2e242578e86095a3a6c12b02a11d16100820d006d1d0e1c78399113d1cce4f685f513d11cc60b48f688e5f083c7f8472b871e3a6232ac6590c9e195432d8c3d1eb237bc2f34725821e047c01b42e18a920b82246c0e709191c860c38d8086270104189405d853a017238fc45520e516ae0ea901681f316ac07c471d89123ae22ebc51f0bad15ae359856a856f1ac415b47178bc22202006c0e900191c4e1b18ef28e1f41648304579817a15e2380c2a71b911bfe24a8ba08df7128461d46f986aa3a8a37ac0731acd192632486510c3a17ac252868714aa1ca400946f3860e3a12378c6670bcd1bbe28d8b968ddb036c51b467d8c1219f2182c3051ec91bae3df824883df013c0f746df83820f5a35ccf151d3a20544254681855e2b5a33fc12502263c5a329c8ad05b918ce2888e6c85370a6c33f89708bc718143f944678a421a0214dc29b12b6158c31989410bc61aa423389148bc725bc31985e3128118ce14d895b0c660a6c4ad85630ca519fe14d8e9312b5102e205903e82db158c0b646538536161c4ad46338a263cfc4b845e38536256c7b88f6f12d23ed472845df89a621722ecc52902bd175e08f841f09e90a6e14d852f12e1174e3598be51641170e20784f0853712f4339896f0bee0a6c4b14581894e188a2b8c10102f915be1a98b208ad7154c835452f8a4e0dbc34242e1974a2e14170452d8cc23a9a25dc0db1ded123624d805a8677149c0af429b8cea1ecc3db8511129e107419d8b9d023e043c72282050535121e159824883271ac40c94473873a14c41c144619bfa35c41368e0688932af421dc61115710d461a88f03023a3a32043c08704f1102e24d8a8d1636039c02d43ed8aaa13c21e3c2f106290e761588236872f16743e94395823205520e9c1d306850e36352867506eb16141e04349814e179a16ac2d51bf10d0e17183de864706240da43218cb20c1c1828cd71d610be606e83bb06ea0be2189caf9189615ca077c0ef020d0b7e027804b03010b2602c82911ded03061b1854f024213cc32d84d509ae0302163c1571f7a0e0a15bc60520950ab610c8c668547012404d42a186c6275214dcb150b810a5e302820d13d50a368198e49162a335c7f74259826a0c0c7c64229884a3c22113c5a11239089617d8351023a0c82110c04f02a107c6105876083d701fc03182b31c95))) (q (q (ReplayFast.packedGroup 6 0x1a6c34a863483df07bc27b4117814e0a9c25e8116854f0d4c26441178692029c1e78359054e08cc71f82d31cb2091c15c82db03f2045c7ba86750a2622d45088901010e283430181bd0832155433d4349814e0f3c1c5835906910a9e0538359054e13261728e58879f0d64119866b004623d460583410eea129409a815b1cb10a9e15380a686933a5472c42a789be38fc119866b00460d6418382d31cb2091c16d82e709920a9c08b8f210cea14343f98154822f19ac01180910e020ecc09a8347029a045c27642a786b208cc335802318160d0421a87ac81d3069406740a7879e17dc05385f3156d029e07487e1014d03a61a480a7879e17cc2fb80a71d262a92053c66b004608cc71f8359060e396412382a70e5a029c07482ea814f008c3358359046639643dc8659014e3cbc1d3843501f6109a3abce9312b914d61fd8440879f0f3c5584115822a00da1e7c5f50a6a0f3c46a879d0eae1f261a9802303aa1f223abc5f5145e1e74011852506b21f54545856d18ae27f43fa8961116229b43fd864d1e361d5c5ce47fb86b2008c12c87fb045e04423fdc249170e3ce23fac0c115d629b23eac3590f3a14942fa80230cea144453680c119922e944b087578202103c392822b0ead14d63ea87e10f39133e267856d0a691f86335823306a60c1c0ea80231c7e1ee429286570ca2190c12381ef02a91f7e20787248fab1e741a4ce3f046619ac0118359060e3964123872d054e12fc17542a78cd60a9c1548348860f0c1c81243cf879e1e743ea879d03960d6429281550202046c3388a708fab17d40e583590a4a0554080811b0ce229b23e4c6b307b60e9c1d28110879f1e741ac81cb046619ac0118e3f0a4a05540a98e59022e042c09a84ed0dde23d480785e7056a0f3a3dcc3551cb20b4411987b88f3b1e747498a9f0bea2a6c3e484b9873e0d4c25c47c98bea2a6c1ac8a27046619ac71f830309720d1c1c580230266091c3968c13122d1e763ce8e93153e17d454d47bb9d262a7a3cec2330cd638fc74989f90f3a255c17d834f068e1e9601182250f490d3617d834d0f4603dc1a347b98cd6179c80784350c451e963d287b7826600da3d6c135019d1e961158203048d089610882248f471324709479d9e9a07e47a847998d3613c23cac40317e11dde1b485d28ac30d5c2b0476586d21d8a1b0c36906c11bf604b86fc8ec71acc41545d383a2311c2e9856a8e9300fc3a4440b86d2102a2f1c5e30121030628d80c0845308a401b42d9859a0b6406745978172165a3a5c15502a206ec09b415d85c6057200cc0191031136600c84d886a300641a8474580321fd20f7c01903dd1d0e00c87b68e5b00643a2472580321c9210dc019043519fe00c867e891b006424645d38032174a205c0190815056e00c815a8183006406042ad80320ab2190c0190641077e00c81de8ddf006478b42d580320b522ebc0191df116ee00c882481f7006407d405b8032016a2c4c0191629058e00c816282bb00640ae457580323aca2b2c0191bb1158600c8cda8a73006481743f580320fd2291c0191e050a3600c828c8a0f00644f0435780320d5a277c0191b1113b600c8ce289cf006439644c980323a0a23dc0191fad112e00c8fdc87db006466b43d5803235ea1e3c01916990ed600c8c1886d70064602436780322eaa1b0c0190ddd0b3e00c82ce839f00640e743298032281a139c0190e9506fe00c8328819f006406741118032391a01bc019006d041600c8e4481f33b3c07c40c385fa0d8c5e1406582063a3a031c65b0ea9018600c857480af006429c8b1f04ba1362013c41307d9009600c81230221006602b801906d61ffc00cc025076a015c16b879506d2018c123801904261eec0fc82b904e609340138101062a0f1c17787fb17de1f82013c05706d2018c12380190426206c2834019804a0ed402b82e511160b5c1b48063048e07e40328019004e21cc10e80610a1a041441e84c909ce04042db831f0e8e21ea030c01900ae0da40318247076a0b5c013821d0cca01840df4025876a015c0308b07004a030c33281bf86c2175c0a980570896019422081bf08f60f52061c025076a015c0318019004e0b5c1b4821d048d009658380c300ae0184012801906d21f3c43381c906ce04aa061c05700c60d8406142198432182472f44bb86c20f2e3598cb6876b015c0318f60872315245ba40b584162c0202bc05706b202d2063c80d1b2502d605a81f9076a0e4402b8363018e12ec1c883b5016a0f2c02b836f06c607e4032851f0882100c276870b0f7513b638587b90b761eb21e5c05706c607e4063836780ca0f2a063c70b0f4502d61da805700c601840128019016a12ec29180c706c6091478286091ece10741b3812b1ef619d21e5c51f0f49031e29184bb076a0e4402b836f079620ec419883d0bee031a1e5c05706c60dbc030851f029e04042768673079513b60808065088213bc27685610f72241c445456199221eec2fb87ac86cf01840128019107a14a41b3812b029d148e0d4852300c63e7c12240c78ce620f205ac4bb016a3b341da8057018e0dbc41e40c780c2147c08d814f03520f1429140b5876a031c05a80610aca158441d86730bee17d44198e391069159602b8f051da1158628f811b10be053c0e584c4897712f402b83630a0d0ed602b83630722) (ReplayFast.packedGroup 6 0xc2e01787c70be61f0a12bc4bd04ae0c2c30085a48617130412b83a30ac20e8c33a830b005e18e2185c1770cea0e8c1858421078a28ba210c37511ae25621e2c177078a24fa185c177005e18e44e34261937217cc4db425784ae008c2108601051a39241858260884319d41d18257005e05dc21086398be618e47db8a30884319bc72d83f50db6108432a46db8cde251446b878a8cab329c4a643f5937214544d242578cea19bc1d1802f02ee008c3d786a304ae17cc2e686390c020a3432a8fed07ea0a6a32ac655115239fc4dd463990422a741ba8a3084af19bc3d7861f04ae39fc5758a648c3f28a428a8a16874705dc0178369036b0b9412582490c3e0acc158870082ef06d401181771f92217420f864d020a10e47c440bb812200bc01180bb0745049e0938813063e107c20784ee8c33046c28f885d09ae1d2a1d1c5571f92046c0e48395987e060a16ac1230422080c01241b5897a06d20e6c363072906d60bb8675039a18a437c809102ce171c017866f0f5e1a9435183c1077e124c2c2818d052a03740da87070db61862091c31d064a048c2774025804a13bc18f41cd945605da0d5c2e50d622a341ef819d076e08c412440bb817202dc05d81cd076e0b520bbc4bd0c720e8c0d58177005e19d4210825784ae0f043528585119d18e61d188b7035712f40bb81ab08430d8c27c41ab83560e8c31c817683571e5c1d18177005e20ac33a83af161618a474b839306ea1a8c6678493052a03740d584b5013e10843c387851d5d10861b184211ada37ea415c02f0cea1e9c575883a8f2f0e8c0bb86f90c730d8c31c456186c6158237cc81b0ce919564c68b63131118e626085618242147c0aa81510336075a27cc2fd1271132628f8023054e13cc27c84c90c9a1e5a210c6651f9e19521d1c177125e0d7c829819d05ca008c124823109ed05de01781771f423bac20183a30c72108425e8eeb08063f0c33a863310551086011817707463bac2088421095e3fe42608b670c362b5c2b08fc3005e3e8477584030c722d9c30786330df118e6496889517e2239a1d1c1771ff207e47e1802f07461c2c57588a0874705dc7fc81f91dd6100c7d08fc30e1607e40178f6d11e22fc44cb417782ee0a6a169c2a705a6098a0bbc177097a3a4c467417782ee0e8c1e288d714610f164a288d712050e8e172817704f30bbc41a831082ef00bc4e0802f02ee3a4c25e88f282ef00bc25a883102ee07ec33a831706221434080863905da2df42dc8403108e13e413c82b9054e186c307850d0d461a841c5898b15fa11041c185e115ae091213cc279010e05bc1e2898682ef12f425a802f02ee09de74989b682ef00bc13b81771e9a20f44774277805e07ec4cc8277049a3d34188898305da0e8c1c148498a3e2e9241ec3a305ed20c6418829a8747008c1d183a109ed20ee4c48e7f134120c6575802f1076269c38588d7106120ee57582e5106a1c2c01789a6906b07e4419417783f205da419c369049520c647f81fb142520ae49d837512910fd618083f48ea718143a9415782ae206640c828486eb3a5c1c98374904b084c1504821931e229473f89b6901f40b41db47ff88063e623ccc1031e823e5237ccc9b1269195632a831c8817008c205469f828e05241ed45c1855209222dfc24b066a0912230c41d0a9e14641d2c0230642170427840a783f20c82017c461005e029c1d285be8ca314645ce83210b83135426b82048b7f107428f8d9f0b461354738458d95d62542230caeb0b1a17d42308a748b1b00bc246caeb14f5118601780a7074b19ac1198fbb1cd21294394866b0466008c73588f4840b08541028036864317042e286570f310b9e05c80cd09890ab661b8e79098900be25e802e822b045415641ef803a10a440790210cc2008c2de86570ca2192c0f742d3891a0f7a099c1131c1500be01780a70046180414680331f8610745838d9e805f00bc053860100460a341ac813302162c1c0a8402f814e0d6401782db041e092a050cd771a8a36646198dc2805f029c01183210c020a3401783a50b7e0d641698ad7003a12d40508133006612bc27b8627160e367c0a88153080604040d482e7033a0e0c2c6881b10ae14441e0846110421a7c62b458d8b1a13ac53345bf814e0e941ac860100460a3409985bf20322c1c3ff43a580462d9c1d286f8805f029c300866b0b4208cc0178e688b4b107428f85a486830d541d381350681208628989e49037144c2888a10903320dc14345a5a042008c2de86570b4a1d12407c0230b8a16fc2148588901b108c5db904e85cf1804173901a8fff092c0a982e785ce1fca3fdc5a50e491fd605d80cb03ad045e246814e81f31a2407c40a7814e12f408b87e19d262a723efc51f16fa1f7c5d247d587e21c9208bc1170be619d42898aa28f73144c51446f985ca1be41aa82d3004614e41eb47ad8d4a3dbc3cec56d15011d265cd849f19091c0635881c50c6919fe5c58af718061d245ef43a5874e0e9427b45a98a3e008c2f385e90cae16a42d384390e89197628f841f0881176e20784008a13195c33f80fe885b10b428444f7895e130406744dd8a7a1a6432e4129886613742ed411582520452209c555084a13cc27884130e4910962aa84d5020a1c9421284f8899316a432b85a70e4a13ca1e7c02503050d267a484f2854f)) (q (ReplayFast.packedGroup 6 0x29d4521890d0ffe2fc20f7c02f134e22c445440ff805e00040f7858d0cea03fc28888c283df24c44d488b1115503fe7cd8a7a80cb0a6c03282a30a9e12b413b85f7000200bc4e089071922040442384390b5603fc0f742a384ee17dc3f041578a262a72032c29b041a09dc2fb802f00ca19d464881010a4a00040ab825783aa3fd2032c9a3114a095c0324277854609dc00084b30aaa106401782830eae1eec177870b0c7619b2141c9bd05062e7a151c29b0002003c13b802f139a19d4648870b02020a8c20185b3108e0982151c2a3128a249a151ca5105462362150c55b173509de000800f04ee12cc1064277854e09dc475894712ca0a844a8427785de1c2c13b81fb0b66224473d890e854f00bc4e1802f11ee04c44558f1f13350a8e5f8891e85433c7c44d427794e23ddc46c400f84ee003c13cc2d70ec909de007827720722a441794277854217dc33a800f005e144c16b895704f209da150c6750002144c55342838a2626f2130c513153d095e28889a2845b1444538420d800203f60578674801f03f4007841d2071003e00781ef800207bc017829b155a17dc51c88d7139107be01785f30bea0a844b240fd801e00bc106820f2072100c54880fd04ae0ae400081ef0459095e1418531048907be01786330e660e3c4aa40fd841a40e40078ca300460fb4304820f005e07bc07e838b057208b600083bf045a17d45758a18845b2bac50a405582aa03dc0a9400f84ae000402a800e81ff193432b8fe280ab12a4011851f02ca365c08784d501fd003e00784ad0002095c0118055086610e45ce884709ae03fe396864d00461c941168e61187616a202ac00f0cea143412b80010046110420f840f00aa17a481680fb048a08043968105021e3f4202ac2570cea14342208023083e003c2a7822d0169003e00082e700d619d42868257005e008c07f800f086a10cc21c8c37098a02dc07380e305ba01542d482450c9a08043a2400f804641942f4865d045a3d6408282610d36003c81a40ff84ae00046108b9b09ca0b9c03586750a1a00bc01180ff086a10cc21c84c5016e039c07182dd00aa1dd45d94055845a08ec3a2872500aa041207fc4410bd21974207822d004600dc017810f01fe32ac6f98e9106150a8651988d71385095e71c820d800219d40abc511017604c601789a90bee268a05dc0bb0bee286446b89508177252c46b8a12815f29a42fb8132800302ec16d80af00021814017802302620a5c07e8201020a2172098c0bb0c0a02bc16d84b502621304257815683ef0a447954131817612d405784c105b60004302802f00460a9c07e8257041a02d207fc51f020a13d4207847b026200da057c4b5015d02d60828260815f02ec05782db0002181401180b5052e1084100810501fe044c396840f160e15d205ac0af017613040008023016a083441b8201020a07da130cb130a3e170c39241f789820b6c302826110320a9c7ac85e91e3210e427840b585b6181421040af8176130416d80010c0a07dc10582fd015e0a2c05a809a83ef02ec34484af098212f4000802305420a5c28485e30bbe18c4151825d040208b418481f68547008c28381050866103c200889907590a8601180010176181426082db04ae0a8410684af10320a8c1ea825b0ebe13dc0d280950617041428f814f021e1c9437784330bb50a8e106810503de1cb43778433081e10043ef84e485430b6c302828b048a026c151865d0bc21322000c4b5000104a62b1879c800302ec1d18713017600bc09484c1000104a616d86051c72083c07e40018176102c25e80010cea04a432a85f312ae14544a54129817612f433a8001005e181416d80fd03f200bc09985f30e160fd207ec2450a620a12000c6750a1a02ec25783a3052e0b6c3028023078a00042a680fd0842080426c854281fb153415085de800302ec33a84bd0b8e0b6c30282690c5200bc2bb80fd075e10843d381291c12384469c823b0002379207ec0bb097a19d425783a30bbe03f4185860f02521a82185c20103760a5c16d8023054e05f40bf810b04fe00dc403838881fb02ec25e83a303761a242bb881b0266143414b82db02ce1814122828b050a092c10f808101fa1784220842b07e604a4185838b03420e04238838d0cfd0c2e09481bb0aee059c1c28a5d05da04ec1858d1f1af237446e68f291b8d04a6288896a81fb02ec25e83a303761a242bb829705b618140118635054e1a44537817d14ba042c1c086ef0252179428980fc8bbf008c067861b0462096c3ba8388852f024c14b442190a209121d1c0bb097a102c01786751036144446089a707fe299a185c02f0b6611b42888e6f132d0a862a185410cb63ff2130c2db0c0a0a2c14382012019095e00f8201207907be019801d089505de289851114c904ce2888b268177095c05d81770c02008c2ab8809083a07bc32b81330b1105de25e80bb04ae20940bb41978ada065a0bbc0bb0cc2095c3008b53005e05dc1d186750f4e1a8c30f85cd05363fb44c9838d137502ee25e8257054205dc33a80bb01220c2c2ef82610f5a217401185f30f721d0c21042618a26098205dc2a1096a02ec12b4261805e0982150c25710620a8410884c100460d8c25a809d0c7206ec08c84af09ee056c12482b3054e037a31cc11902f5187e1fa84210c3d0f165eb8b850881) (q (ReplayFast.packedGroup 6 0x2c6c0ca8a8c81430d7c0668e8d021a3aa417d8d7d0ec207c419388710aee03045de800b015212d41728b1b151a027c124814702720cf408580a08153033475480c1023a074c01180fd1c7e112405441d3819a3aa40608bbd0aee0d7c09e861d034f1124710413d9d520bec1af8e8d10e219ac1198e3f069a0d1c0da813d1c3906561248147067a3874085c1b50785033608e822301fa03340ca871f006a13640858c21078a15120cac0cd0d7a0fd407fc0c107e5033608e822301fa00d4085835f019a136438f80ff06220d9429f8695055903fe0858529044603fc08e80fd019a143433a8abd006a13641af81950892313c0cbc2630dbe0e5a0cac223023a03f401a84d902160d7c21985a7032a0c7c3278807071a1d1c7f188f9205a07ac25386950a8106560a3869f07ae1a5416882390a860fc41d140ff8446047407e8035019a1364085835f064a294c17f871f028e1a7c1eb86950a86115c61b40cd8a5214340ca820b01fe033433a838b081d03fe08e81d2819b042c11182270aee14a428680cd0c3a19d455e8bbd0892065c71e40cd8216088c0ca8577023a03f41af84330b4e033418f864f01fe201a066c5290182047411180fd0b4e10cc08588710a1a0d7c0808147034e102c1eb80cd080608e40d583fd074506562bb810b023a088c07e803506be294c0ca82ff86ca1ca4403839d048d06561af832514a6088c08e80fd034e033421882ff09362262091c123032906d663788410a1e21b2085c35f021606d2207cbbd0d49069e0a3813d0fda069c0ae438d8cb2193c21985e50e8e0e3411c83d8881713ac4628a61099e27ba1e1c2030cca1e8c2dd8534872f0f0c29f421788661c54220420794b62ad455d839714fd065e0cb840a810f2394043892a832f17c42fb88df13962a543ad8a048247158c0cb85f10f3900960918207042e0092169c6b105a5102e46d8a8f14021d6c4e243f387e6273a17fc31d048e0bfc11b43b79c2615a41db43f582323fda1f9c8e314121d6c54c43ed8aaa12121eac3d50b9a173c70c43d59bb6172c6f143ad9d1a0eb2165c0db05963f541d843ada06205421d2c20d07b50e8e2d385e91f4610021c8c66b11e90e3615a880e870303640dc43439e020d0c04c41958ada06521b2c0cd17210c460d2886901a10c2e07384c48613199c78642cf8d0e1534296404b883a194200ccb3706ca108c2aa8607200e19ec025801920e202b2092c4d3024a0fc42a142cd8e561cc477742c9880611b214cc15509ea05440cd8e0c811f0a64167808f019d0a9e2898a408433084c1b1822704960864059c0b3017e0baa151c36520e21094827429f88460e42092c4d31ebe2e6a089c12502261622146c2a5046d079e300857a822b083c66286092042328c2e2842902290116069804480af31f402b412783ce049a144cc8d0fbd0a0e0198f7882c3036c164408b81e20582022c045011509ee01f889c84ef037442241b781ba06da133c29f1be109863578f8e83df144c45f41d3823202ba0e5cf59048106ae200864d0bd505ee1458289059a099a0abcc850e92116a028c051085504c60e7817c82170d8c0d540bd817e02f207fc49b1fc503f61b184ef0615037e2288fe28183000433940bb85ae092a057c12d0ab2037a007c11b0aae05f2000c02f04c217d4000800f015e2bac4d240af817602bc007813103963e840118e390ff2042c14684bf19d502ee017800f000207bc33a400f815e3fa42d28283001d02be0008261005e17dc4e040018cea03fc00082610bee055a000c001004614642a780c1001e046c0e583088003000433a80ff015e19d428680fd001e03fc0008aeb0eee02ea096c1c902f903f607f8001025a03f20bbc36302a904b609680ff82f605dc673869b083a03fa0bdc2770cea0196575806481bf07240bd809d03a61a5406f417784f6003c0bb841d0aae03fa0bbc2610bea09dc0bb86748507147c090869b16ad09de13d800f0ff20404648829a84c3000401782a305060e341c0827705460004153885d098e1d5c177867504c218f42d78310871b0e0413b82a30002008c1b1812701f90e0613b8fe9054d09de151800f04ee147c090887106c6158407381548617148c0188060854700bc00089cd0a4a0a8c00781cb0aa60c2c08d830886170004151800f0b1a0bbc64487f88613053c537815485470a8c180c1190ff10a8e13d8023018204c4000867515d640a4116427b8046089e1098ed50cb20bfc18083ed152d04c60078227026108360a98055117104c6007820d025b0a9c29285f7005e0004179812d0262284c151827b12150a8e1b1820b0186091c15189e6825b0d8c288812c85e70d8c0ea84bb05ba06843e742a780021232151c21f208104b63388e6d0202100c0a88441025a10b2106c00f041a089e2d0802306c6089c54b8ae7082213ba13bc00111b90476108811d159d089e10a822683df144c28889a0814f144c288894880cb144c533400f80ca003c30380a7160e2032053c065001e1dec0fc800109663e8401780a70bea0a6c38588a7134a0fd43cc40a783f20a6c05388c316c62342053c70b137a26a428a8798801f0194007841d03de029c14d41ef88c200bc74989ba81ff2c1c1d240a78cea0bbc28680a70621003e14d80ff0bea003c03281ef04ee19d428888c084ef0bbc7bb870b03f2) (ReplayFast.packedGroup 6 0x69a12bc031003a0872089c41d022616f2121c4f1082e1c92082c6571f0e0412102c5530236108c824412f8c02202409790210ff507162d08fbb0466403c25281c505a2188a0e2c2330b4219ac3308fbb0c921bcc80784a5048608141f785bd0e52071211ac8e3020629f2114c9110206224a113c56317262b1c35242258a42119c34a868b0cbe134c5d28b7d060a1f542a1422392e617c44b64219846639641a082e505a2057421a806b084d085e4af850f12a5084e34a83da8423148474540ad815a0fb2105c5210d7d081e28882a68407013c10e407b80fa01ec14341fd8cd613b47e28345046a1eda0e6c687039907c6343866309a61c7c18287250451079e7c2873e83ab2bd43748b2c82af0b5c1b4815683a715c477741cd8cc6134c1828288827b146c09e40bb86d202ea0e5c1d506d21acc29283a483270cbc0c9402b86de00aa013c4d5004d04c62a9813083571a1c26e418f831e213a0c9c29d0d7105de1aa839f0325024e0498ffe82e30ce412541258a9204920abc1c907bd044e32b81131c1504f66428ba507e2055a093c1550fae0542090c0b715bd04761f487fc811f1814047410b9222143c48d40f78a1e292a030c061135503166588a7280330a7c00c40c39552143c53e407f9542236c0d88a3480c3143c4df403791a6143c46240138cca004c01b868916f20bf403f834f0cd608cc5278e8d0ec203dc10185bb00c20d441fd81aa817b29ac2028a4a806f004c01b836300fe0bec3358233149e0e441128307026a02f41d986ef056a179a009c013021601fa054c51d0f55004e009807f03e202a43b04013818612d400940c3818a00dc09e81f90426112451e901f0185046642081b51d1d030e5028a010b6e282a009c36301860d8c0098119021719a40854119824e040401b80c5024204f40fc8213023a046209ec3630ec2004a090c121024f0d8c7468012823b12f45548a091f3a28f208cc207023216e431b859d09d229e208cc77f0b6e2af206fd0110a7d031603f80bf805e19ca050c1710f4101fe1b180128087030447d402b8a421c0a00dc01b07320e4c4e9401b92ee0e3c4c3401380260c04050401381420314050801305aa1ec434a80c11e962222009c02b0026082c16d81cb0f99004e015801b002614a4381401b8822079a009c0a1006e0ebc009802b006a099403f801b01821304559804308060fbc2068c3f0d462ae42ce85b50b72172c7008d7504de24a2021c0a1006e004c01580c1024e01fc01a8265003613041f08021096a0ebc559809d14fa2ae42ce8a59080a16d46ff85b91ae607e4021407f814200ac01b80c1024e23ec3818e890a1a193c0bb831e8057028403f81d3005601fc29481d280ff0284009801a805b1a1c739402b827a1a0a00dc807178d004e050801305aa00b400d802b0f621a5406080bf06122222009c0a1002601fc25280350eb2037c08c8e890cce17043134119806e03041fc88fb0eaa103a06fc0130866187203fc07f07ee0b52009c037075e028408e80df0026046430186311d7d046608c861d0cce042a08cc037075e037c00980a1023a156435a8ebf0232120c0e6411981422f1c08c865b0cb23f4c20082d481bf028403f82d5006a37bc08e80df0f9a156408c80050301037e050807f05aa115425086230c3a0acc0fe82110cce037a108c0370d6a192475f41fd8ab211e40e6c119030104f63278bca817f0b5473180bf0c4d047609e80a1023a2f1a0bbc10102ed04f601b80a10e26046409e81cd19a606ec629800d090e14e209ec0a101822094286851f027a065a0d5c5a70355065615482ea82ef3a3c0bb40fd9ffa15fa050c0a10187030c27c40a181422f0c07e811d8c9e042e2948fea81fb0284105811d0142082c1348037075e0c3406088fb02162f0c0ca80fc81c30384142410b889218746e98d3b007e01b436586bb03fa2eb40ee8de70a62380a07ec0fd193e201a07ec88901f9028608584bd0141010e060807311f60ebc186831d1b9e0bb42d7804304de077453e879303fa1c2431e84cd0d6d074e01b81d28217042c25980a0821700dc10c810a840f280455a8a3509022aba0cbc0c11565042e0508037032e042c34281d38182112447d86a2821b415c53f410b832e06540508037075e199435f80c10c1a23ec1f584bf078a16540858153021a314c07e82170c9a1c141f941978a4a02820bbc955071e0e4c4bc410d863205dc0e183ac8217092c0868246814300dc08580a0832b084461140df8b4e295406f410b9f6614a40af810b05ba039c329414784960a3412340a1806e030447d80a0827b12ac53e411d85b6092a086c2a505d5042e06486eb019b032405b82ea806f00dc06687c910e200dc1af852509663cfc06084bb0ec60b440ea815303420edc10980cd067e095c18c810100aa111c1e1884110ea3a1c41640cd806e14941794037806e030c1af84f881530bf437340a18d4a021e2b18aa8806f04741af80cd03e23a843b08d7d1d1a0bec75481f90406043405086870182042c01b80a90046136404382e516362a341248147067a0f0a043c449149a1a8c1c58197057218bc04340a9819a04743b0820306be3a3408680a1006e042c75480c110e21a1c17d8ea10152112409e40378e3e152c06a8036827b18b4103410b85f60d7c1198e3f027a1e9452740a985ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc3048ffd0e5e19f416d820f04b60a2c24c808f1521020e32c905080e741443a980730b460a5c2254073895e196480085a10c96195c04a8689194612f433082c70792020c34a86a90a7a090c03983a909ed090e16383ab00e7030423980728107168432c82c70c12020a042c0850535086e25a8283043507ce7728e9709260e4c17783bf07821c2c73780dd031a07ca058c0c1157102ae0c5829301561b34058422786b20d12002c005058508960028276840b001439c4161800a05820fec0051f8d07d600287a883e700147324017800a005a058c0050161060600286e282eb00147574173894e034207cc0f90121022e0b4808a820b041412184f282bf18a4092c5c7000217f203cc10104a901de286812480eb0f4c1e74073977a37b455c40058182004c03b8181044a05d401581ef103a21dc30880050bde2012002c077002606040ba8521000a01d40398edb16f901de002807900ee07cc0b9878680ef01cc03b8af300260a6c0ba836f03e600140fe886503ea00ac0af8e89128a299c286864b1dea0ba442d41fd82e600120fac86508d61f420f9c52f02e90016002877283030014112807500e61d9c0f9879e80f3060403a80790a7621320f9caef100106060ba800506ee06040f981f510c2151c1028fa683eb2b4c0b9876883e7089440b4181844a205c0ba854b000a0ddc3058fa70ee605cc4304175844e089441180050ef201d4039817502e604044358cc9107e2bbc0fe4005910e08942978181012207cc002807500f20d746d841f3800a01d403c83af03e607d43e083931b6d07d618281f380ea07d2002c07503e600140fac7e51eba1f12002c013000a156c0fa8c570f3507d60f983af00ea3cf43e0839304c907ce002855b0302004c12981f303e9094e3f28f3d0f3d07ce0c082530d1e01d423583050fee0afc1df838b06ba0bfc6d681f304bd09961b78dae84a701d403b825305461f9403a8077075e1f141cc8da884a7001403a807718ba0b241d787c1072636a20fac78118ae1df2002c181000a094c0c080050d1e01d413281f50de221dc39d83110ac60a02188cdc51b4a17546de40058302001437a42c980ee01d4151c35b1b4d060616482a30ab21bf40c0807500e605146b4430d834a058a140c80b00ea01dc140430580ea01dc1be42c9812e0a8e569882885030df44fd4225844a0dfc443422790aa01d403c853a844b089c1128f3f0a6e2152113c22500ea01e429d8842844b01d403988870cbe1ab435e801304220a6c2908a670f1e00b43b642118d7a1434356836d044d0816009878e83fb004c3de41f1917a283c0d88a4a83cb3e5c14541cd968e2d2434e41af833e0c320c7c357070902660298d9e80330a8c1028555004e00642118607023e2e9404c416d8806040440f411d8aae162c2c381a90a1a060c431808105910436086905b20bd03562fb8ab8810b3d344fd401b8ac6160c3148e9300363b8c30886130c2a161c26786a502da162c287839b071e06bc56980d5010a0dcc0b5818f023a11a426384d10886113c2a281e5050220bc401885304221f2a042c5630036160c77186130c2a161c352816d0b160e6c0d78ad30c52184406a850f0a1a133c042846908da05d4221840310220f9408087710a16113c26381e509ea15144178280810b158c00d85831dc6184c30a86a50b160e6c0d78ad30c52035404283111a310476285811d0c7903562318c208037006c06a83348037006c74984cf1531035600d81cd0cce1ed47ce84cf1441006e0e6801b1d26158c2c1854b0e3e0354352816d07160e3c19a81f11e6208944c941f189a6198c34389cf147a07c41aa8305003a07f420943359d260cd47d78a7c866b158c352838f039a3ebc7988a16839b3e740e68f711d262ae431485630d4205b44e382111dcd073631485630d423ebc33c401b839a3cfc0e683710ac61a943c4801a839b3a4c7b8816d099e2ae44ce8a471f5e0734522431d802625320eec28f03ba303a15cc3bf1e9a0ae40fc8ead05090b0e1c98b0b07820b0c18e4125824a2e92055c18b015508966468224809301241a143258ba20cc20bdc6011c92083c3978a9102f50c7e52484031f620c5a18ec2ef1dca3a5c3858e6f0926063473241138c02044a092c4d30a92150c23a81248113034c04487e686370c6c79043199e9a2822154c3d50fb50a9e34e86470705018e031838884eb180433082a6815b096c1d08386813319ec04c89f3015909562ac8b6c806b00d4010821c801309d400440c381b6095401f86c280cb019406140b981720aa4836431180b23aac2b942778dee09dc39140ab81ba02aa10bc0410ae5029e0538216861b129c06743098a8615da183c0c10a2d0c065af8b5d0d3907161a981c485ff19a425842fd898e150c5d342fb9e9a07e41df8379057209347a342f388921a82063c0c70c4903a6009829a80df12640744015866a14c2004c22312cd001e24885d50012395400a800700de10ba176c759006a25f216ac0d91f163f7a169c0c113a10ab62958576845308a447642a785ca0b4c2f6420b89f614146cd41ef86de082a01bc1ef006d03de07b8a44854b37ac27e8d8284df123c137405f80be01e42448f3a853f03045de429d86d22f3a146c521082a1934341426f81b60a4482240c78f66031a131d00b0709069e30e8577177a) (ReplayFast.packedGroup 6 0x24387804f087a052c058807b8b9e17245768ca917aa138478580a2809f0404011865f0882053c24b80e700b6000455c85cd19be138c65a4003800e000c32f86610cca3df40044003800e008c01c80490c8618fc0a9843d086608ec2f38003027605140278add18c62dcc5e28c1101b23bfc62a807b09fa3192027c039000e054c21e84330476000c0a2813b0c8618fc2f38023009e2bd456280cb00f613f457b40cb959a2b5456280490c7e191c348865f0cc60d2c57283dd0f220cbc50b8511132901ee15a81a5022205ca027c039000e054c21e84330476000c0a2813b0c8618fc2f3860f0b8e008c0fc80db130a1b2436786d11dc21b34787804f04d2032c075827f020e2d0434c86910cbe198c332807a820f2f740ea8b2d02d62eba075c0db00921a5c1438c43181a2dbc0718eff187209cc27e8c44819709a401180490d321a4432f86630d2e1994126828f1dae0a1c1628c25177e038c1dd8c1704e601ee2cc8317014d013e06d81450276013c330865f0cc6199412b8359043a0c6c0ec816720ce30945b58bbf0646160c05380c119220182001c6430c7e179c2e3804915862d145a78b3f14061b243658ee11e9e3b5c5a1868100922d14134827f000609444f884630fc62d52003c03900921a643488697000e10f48318afb18d23374020807b060227fc364836901960124634813b171e08ec615814517c61b9419380db1dfe32840c4829100b213f439d8ce119a21c345608ce881970124634813b171e08ec615814517c61b9419380db1dfe3284321863f0bce0da427e870d19c101ee0038afb009231a406d9063008210f466e803903f2198433284e307621b243658ee11d8a01ec01a823b1b3e30ac2e38291026a06cc008870b021101ee0038afb20c601040248c6901b610f466e83b10d9e1b5436586c71e9e138c24b803904d201ec6cf873b07c2334420389f108c62ccc07184c50b060c1a03dc049087a3374831810115f631a406d8497086601ec08380cb171e053c27e8ce10b220af2065c13f01962f8a03dc0490d2e01ec075872c800f00e434c86910d2e2bec22081490602001c0a18b8e800f330c0a98007047630aa003c04918d2036c7a986c90a0a33845b480ed000e212c67487351941054e321863f0d4d014e330866307e211bc215403980722b8463a8153190e10e463b80530b8e172c645815d893604ce159862080a731d421c8c770092314433086630266014c1f88c7b20861cf40adc6d3130904ce0248c5101b631d4237813318f231ea0a9c049049104d6148883913fd022632f8448807300e402486990cc21a4432f86630d2e19946288ae119160a540208249190e07a43158a031e561b241348ed904061e0c0e68c77087a31fc27180c114fd00e60248249026a126c15980390112056c310408988061bfc292844080730acc0f481350806012434c86610d22197c33186970cca054c0ae821d0d02080c01c8c5115c22c7461a81cd04da022422081670a1a19d4114415d80921a5c37d828682a7054c11b815b8b8e01246288ae118ee31ec02086ec82a7100c34c8697090a198432f8233190e2c7463d8465149904d60248717049104ce63a847f1639048e020803f17ed0126024865f01f7030444440c58266031206fc6990d221a5c57d8be31666321c374814902de0c02065c169176902e657d8251166502165de8ce08093012425680cb0cc2197c2578499010a03ec45d80c115662ae410485f11579021634c865f0c8a10d424e84a50a7a03045de844919c9012606080850a4a12f425f80490d32191c348865f01720b640e1837b0ab6068c7fe815306b223ec35240b98c8618fc323865f019a0bac3f8819513be0f1c05c844911ea0e0c47d8ca4810b012406f81230182056c32f80850ac62aaa042c65f0cc20b643328563053628b4550891b000a304c0fd89bf0716397404241238182012406f865f0c8e15fc0788593193a2ecc47d40f186b2320a06fc0490d3218fc323865f0c8a0324078835904b204d46438345005e069406f8bbd190503c605b80c900921a643228123047a08fc0ae83670ebe069429f820f034a0e2c330865f17be2e2c57b8ce1184e300c5d880d91fbe00fc0ed80f10d961b4438881f50d761b5c19684d1018207fa0aec0c102ba07020ffc66d03fe28d460985fe83831984323865f0382068c0cf8ffd11f62b945e68b7b1746305c5f980d901e200fc0fa8b710e22167c19687408383191c32f8c9d033b0e1447d415d8d3219142ad853f041d048e06480490d32197c3228123033a0ed429f829f037d048e024812302b906fe323865f18e2320c7fe804282bb31c4323865f070a010a091c0b701921d7c0d2820d087a2ddc641850518ed01263488369024605740e083db074e072c024412385a2032c08883690196321c17182d105ca1a6433086450486175c0df853d0246320a121c0cb086a03ec45d404986d20b8c16b82d107721a64348864502ba06140e083db01a21d7c0a6853f041e2f7c57b8bb105aa1d3c0b38049165d083e32f829e83af03940eb42098cbe18742248ce8840f1534305809708aa103424241058a9e04120bdc59d1e162ce42808e96800b3ba400240e184ba082407040f78362162a06bc0d704e20b1204cc23517b5025601a8098811f081c07b408389f62202039c17b0106)) (q (ReplayFast.packedGroup 6 0x1bb42e385cb0c422cd2026c02900060124026846308de11fc5fe8c5f00f62ca2026c0290006001c21c8039009e011401180490cc2198c02980e320ca11dc026816719722ff462f842b007e27fc1f086c90d9e3b643668bf519aa126c26280cf0b06073c0c28c2917b1014e330866300d200a4001866500a61cdc0608b850d2e0124145865f0cc619945fe8c5f16522d54138822880a7017c024816700a62ff462f8b2906563e1407a40538d3221e402940298006001c21c8039009e1a640148af108ee11bc029887900f9013e321863f05661794027402980d6001c0248add008a10e401480230d321a4404280e320ca1c6c26280cf02ce09a42c181cf159a16640db81a515c9021603580f308722bb40018ad100922b7401c8abf00fa059c07a86d91e6a410c03fc5c7202608da03ecad100922b7455f82710d2e0a2c330866300d2197c3328737018208a4561406b88722bb41f380450052000c568804915ba00e4003846308fe2afc04686d91e6a2fd48218aff0b8e04ca023cad10b662ba2022c039008a10f401c80030092190c31f86970bca011c0338284808f000c003843d007218fc32185e5008d019e8098530808f0124330865f00021b04023404f8cbe1984024869705560a1400080478fb202246368c0904d63132022c2b300d500e6001804e800f00e457d8003009231a460380db087a330c00380450b1e209c2bc8ce904ce30ac158832900de038c06f82711665011621e8cc319c214145c78143190d00e6321863f0c8e197c3228039092a126425681ab0182021201cccdd15f6000c01c8045009231a460384411986036c01f83b10d923b648218b8519a1011601c8afb000e000c024843918d2301c01b80db07621b243658ee11e9e41a4615804501863122022c2b1180e0124634804501ce038c5f18b3301ea05ac5da404580fa01bc3af80d280732bec003800300921a6434886970b8e00e421c906318d200dc06d83b10d961b3c36386cd0e760b04668802107c2011418084e3080e118c2328b3301c6026c5c08fe106d60a12022c03319a21a6433186650c8a1d340b3804516661dac5f18bb50a860c4c0c38ce1185206943ae40398006171c0038441180e012463486970b7e0914298839d050a3124079871b04d6118c05c402995da2bd424c84fb15ed001e57d8029000e000c024824b029601246348ca1007e143434c86910cbe198c34b866507ba2f8c0c583bb0292019c18081670cee1e32014c003180d001e0018c0715f600e4661803f005200e42e380490c8618fc03f8c69194217ac45d80db0526001c15983b1008e039c3648ce11db2077c8218cd080ff00e422040478332032a01cc0290006012432f866315f631a46038ca119ba036c01f843920c60ec436786d10d9a3c3c01c81b51066091402382311c362f8c194807e8073301c01f804918d2036c1d886d11e1e1b3c36a86cd0d321a4434b8583096600e418084e3060d00e601c85910272034e67084fd171d00e601f804918d2328434883dd00722f8a065c48f03f9027e02480db09f6316a014c0290c3a000c03fc04915f631a46038ca119c233a406d803f0526066424981fc80f7079c046405f8092036c0698b18809f012412240298cbe03ec24c855b00060124014803719662bec6348c071942036c149804f01ce0ca42c884c508c60ec436486cb185a1b847a786c7011a2ccc37f8cd107ca101c03d843d1986017c38e81911d0101ee02486990d221a5c66e84e3060205e42cb814507b1013e0248c6915f6000c60380db005200dc5f183b10da23c3c122804918d232843238f23086e312413483850d1d011e06d86610cbe198c332818b077610dc44e81b9142e059c28a807f03f6250a01cc0db0cc2197c331829303160eec44e81b9142e035c0b385830a2a00e403f81f10b621f4a01ccc8f1646227421b816704d2027a01bc12315d2011c56840298872000c0248afb18d2301c6508cc301b600fc00383290b220b9c1d8846308fe1b2c5998f4f0119001e57d803f009231a414986990cc21a44331869717c6062c003848919a211dc1f8846f166601440148300800f2bec0248c6901b607f2001c003087200e411d865f0c7e190c2f580c11572187422e876e8007001c000803906b20da4001838b0c8e197c0ce4003807208ec0018007004600e4027814300f600dc38783590196367c01988b88197323c2718c98806f04fc0a180490d32190c31f85e706b229bc01b8c55191e32645e68ba301b605a407740378cc2197c3318665034222e415a844504ae04440718269020e2c2401b407b827e050c01186990cc2190c31f865f0cc62ba45668ae515ea0684271810d0bce0ad45378ac9022205a401b404f8006001c0278101004601246088c1b15aa2dac60b89850d923b6403d870f09c6309421e8c1f0a0a1e0c6138735185d01ee321863f01d5013e0018101000e008c321863f00f62dec075804916e60a44562803d16f61c3c027843d1706173c3f7813503c20cca03dc003000e008c01c80490cc2197c33280cb18aa2b9464789850d923b8408480090e1e138c64c843d029601ec33a8ab882130404321863f0b8e17ac2f38ed7087a30e464c814f055e13f407381af1939032e0018101000e008c321863f019603ae2f585e7087a045a065c003000e00e4330865f0cca) (ReplayFast.packedGroup 6 0xbd415a823703c6309a00ac04918ca00dc64e86f702822f7a004c43d0c52050c0a4814b0012036c01c89850d9e1b4436b815f002a2e0c5a88bd501162ea200ac9850da23c3c61680db00b2123c137850516d62d940c686f70f7e2dec00a8b6e807300ec66140098092316c2828b72800f000c00484bd0cbe1a4401c84b5005e00a402486990c821a5c220836906b2030401f845f177a319465f8ce1193a333406d829311f612248228007054e309c0af8530807f000c322863f096a190c32383c5035500e600489190012000c260802f00921a4434b80390c6a330c6708037007714145c740398012000c25784c100921a4434b80230c6a111402d8039171233642828cbc807300242208003096a1a64330866300d212f432f8665011e053c39b8fe702fd00260178029000610e4004803900762dfc65784fd195900ee01d80d319b900ee02486970d2218d415a802309ee061401d803f18c900ee25a86990c8a14fc22c804100921a5c348863514061b245b4803b171233646658baf09161b140b0832705da309201dc663097a12d434c86610cbe199406280a7011e10142d68359018226ac17e8f0a8073002421c8003005200e401d8b7b09fa326201dc0090006012434b86910c6a10e4017802900762dfc62c80db1dfe0d641768c1a8077000c01484390072066425a84bd00b20124330865f0cc6010401d8cdd18d2031404780db052610141d88a670d92159c0c0403b800600a421c80090072012401d803f96e613f4631403b8052010400184390072066432284b5097a18a434c86610cc6199406d829314061f740fe86d104d2122c36b815f012a1cec5fe853d0b6604a201cc663097a12d431480490cc2197c6328cd9195e327414980c500820b2c06080bd01e20dd403040098006012434b86910c6a10e4260802f005218a401b800918ca32bc64e8a030da23c3c37b813f17bd00de19b8c53088900260018629005200bc26084bd00921a5c3488635001200dc09f8bcc806f000c3148029005e130425e80490d2e1a4431a8009006e00bc01c813f17c500e60148003009200bc01c813f178900e6020819901b60a4c50181fd0da2122c36b815f027e1cec5ec4037887204fc5e840098872012406c800920c6316401184451fb6323c7df86d0801301240048c6319ba008c50184450da23efc64c400980921a6434886630d2e19942c282170626299c14d86cf02061b34004813b168a0eec1808b4b00461112017c029000618a402486910d2e00bc6288c83006e2f242608039007610e463a8635190e085c01186d1088a3c3c37b8c70807731fc64184fb18ed00e6260804918a2016431486910d2e10f431a8c8718ee008c2478445044a31c201bc003005e050463f8c830d321a4434b84bd096a04e40e684fb18ee10e463a84e317ae1aaa017cc8316ee13f42828c7f087a31da014caf700522b1401784fd15e900be57b8029158a10f42828aec80532b8457b86990d22198c0a1813f02762bd456685991586161453384fb09c62bb421c8ae8801306341c040078dba056a001c0490cc2197c3318003000e0114014800915ba2bd40238245005e386c57f862b045a2ad2017c0030092001c014800915ba011c12286610cbe000455a862b02ba2bfa004c045000e00a42208003006e01240048c6317da31642d9806d0da21b5c122802f00922fb42d984970cc2197c33186970e760b040628c5f004212cc25f8409163200ec142809c805f171c0174009800601241228003005200dc06d800707621b4436b80450012171c70d81250c56302465a85b3005f00042fd4009805e000c0148037000e198432f866500121c3c00080390c560a5455a8f2b03f600fa01cc0070006197c330870f0cca00240178029007200fe2cd8bf6807b17c406a4039800e197c330870f0cca002401780450052110401c803d0e2e32d201ec4e31ddd00ee02480668073000c0248029006e036c1d886c90e320774033815d189900be0018029006e036c00383b10da21b5c78780450882300465685b3007200ec017862b0e2e337a017c6610cbe2ad4052802f0a62310a01dc5c71c3617e43158cde805301140148b85199601140148af50092318c0018c01007e27fc3648ed9087232f401c800707ce1bb45fa85c702ba337a014c003000e10e401c804f00460124014804d00a603cc01d806b01b22f14194809f18c900ee001803b000e10e4022906502ce038c02980f3009a00a401c804f004600f401f89ff00f61b3c366805f00de32fc2be8af917aa012409f824a80df126409884c480bf059c071817917aa09ec57c8c9300de32fa01ec0db02ce038c02c8439009e008c5fc848900f600f459d81791776261405586cf17e61b340378af9180500ee02980f3009a00a40018007087200e4027805f00d601f45fc8b11007601ea03ec69700920a2c330866300d203cc027865f0cca00fc4ff86cb1e9e01ec592827101ea059c39b80c104522d4203dc04900fe1bb2035c003000e00e4027804918b62fb401f8a3709fe171c5b98171046d014e02680290006001c21c8039009e008c02486610cbe198c23184b3095211fc273805f030a014c62d8bed007e28dc3f585f10189014e02f805317f22c44244803b03fa1bb414a82930b8e13ec6048bf30e6a300a029c03f13fe1b2c7a7808d164a))) (q (q (ReplayFast.packedGroup 6 0x1c34380390279001e0608013053624a400e8ab303f6001c18c401d8182001c50480130536007403384bd157a01ac4e7804d05e20cc47c186a51936087c55c855b0c1e3c642b5406b8182019c25e8abd111201b41c58f8300d501b6033856f0039019e0608007010e019c02686a480cf0304554888900ce2af47b8806b838a2ae2033c0c115520074444811300ca2e7a00ec0c1000e004c14d801d009708d47778a08803b0304444812f0182238c0038a0911122af4025801b80362aa2003c0c1000e2aa400bc0c11112005c1b0801d0ec9005e351838b002d001e0608583000e0e7c1aa8c6b010e19ac17b82f2800f0da4060806714fa001c73e829a800f03040338a7d0b06273c04888e312520bbc0038ab303f60c5408080270a3e29643ca8298800f03042c1809111c6273c177806714fa24a44448275157a3dc455c8fb914b22fc4201800680cf03042c1809109be004c04c829a80c32aa404c8a7c80bf046c08e4043823a0192017c0c114122af460983c1125206a415c869b03a50076060801305360b5c01d802f156607ec00e8a7d06d2010c2e980599eda238a021c525003900ee0608928805f03041728a7d005e11242d08013063e0a6a00ec0c105ca29f4009829b089200742d0831f005f0304172844900260a6c16b82e30202040c47181c9005e0854057402f9d823e6434d860707290076060801305ae0b9414d8a7d089200bc080810311c61fa41b48219003900be0608ab305ae32ec08c810b03f60da410c831505de018200ec1c906d20534057812d003a00ba012c54d00b2182c04b8043004a081c01d81e500e9017629e800280b72e6c00140598d16055a012c207004900b6358802c80a71acc0e8829c809f40147a6402d8c0a00b201cc60b0aa200e2026c9cf07322822024c0791ddd000600080f8805b0004016404780020982022c0011d9d010e0008070808300045a9403f800236ca01dc00107a100e60008da0806f0ebc06380a10f8615746f64027804e14746bf864d0d060dbc013c85f004e06f401b80fe804f12cc06081bd177a147c0b2811f004e3eb422540378aaa106401b902b06b2147c7e4884902ca047c087841309e2009c25b867b09da08ac32b853304fa1cb41204037815202fc3038ab3017e02a40b281010c1600dc07481fb125100de0098317053500be45c82128053124c102401786d20f2a004ce170416387a001c0091e7e2884074801700121e2400480030bb226ca001c003135a002401489af03de3ebc4cf402980063dc44d6400380120dbc001852717720cec35f855b136638d44d74017838e005c00485d9000a2a1a00bc52f001100461c782fa8007002429780110bb2000a00ac17b03e5000e00180150182289200ac01501822a2200ac0c1119a2ef407b40118022005400b89f50006288c7b588ca802f000c0088017002a275c00d88b2802f00540088013002e225c00d8936802f004400a80171f3a22ba00bc1b1002e00147b4878912f5005e0d880051ed225ec05f89f6802b004c14d8003002227ec50e82cd118d004600a8011150e000c50e8013000a0a6a00ac0150022005c001801300520ffc49e402980060bbc1ff8a231eee285c0f78f71143d004600889b0802f000c00a8011018226d451283ff1511005600888a30026225c00188b3000a232a008c8c90006288454283031fe639fa001c011153202fc00140119d52000e001800981822a62003c51f06420c3c14c40038d7a149c1088f9100260a6c46389ad1f36299a000c647002a0e1400184bd000e126400480490c7e1a442ee82bd03460f741a5801100022b9200ac007000612f402486910d2e05cc31a40098006130402486910d2e005c00481eb0c6900260048ac900922b7400180070c7e191c34886971ffa06940d1819f15ca2b341ee8011068a08ac11d86351bde00545684017800612f400386990c8a0c2200ac2f915b100260048001800612f400384990002156c02486470d2217742bb80fd057a03440d1852b07ba00446498b7b179a2e8c27f872119322d2c0a481be8023197c0214009800612f426080070932012434c863f0c8e1a4434b822f0c6a00a40b181a3044d0006024800115ba001c25180030c521a6434886970c6a12f4260801500522b14572801715aa09240c987270dee2b340cf8565028a002456c4001800e128c001862900921a643488697002a130425e84390c6a00a40008c8f18b22dfc83180db00463bfc7ed8c1b0da20acc78783290dee2f42000c015009200045b98699000e128c00184c1097a1a5c348863500523154020806d0d922da477080171822212c008805c8003010434c80070946000c26084bd00921a5c34886350052036c00083b080530ad418640018da2005421e8001002f000c02486970d22093c31a40019e1e010400184bd000e18a431f86470cbe0d2c00b8c2b182e0a4c37b82cb0fba2efc1dc82690001005e02080030c5207dc06d8017171e3bfc650401780061b5c0af801680031134048800111f5005e1348003096a012433086630cca02541224015800e068c00184bd0bb900261de8ac2800f00bc0148059000618a402486910d2e1304003843d087e18d40048c65195e32fc670804107c6280c36586d11e1e1b5c0af8015171605240a58b5917be03b405186f7002e0c9c64e850303b2) (ReplayFast.packedGroup 6 0xe401280290016004c001873b0872125c6cf830b00660084261812b024d000e01482ad005a00e4012802f001a110400882e7024201a447e8137024e000c4378050802300b401c80250052002c0068441055a039c00984a908fe187400880c9033606ec0a8800320ba1cda008c039004a007c349861d079a004411c84da802300a4156802d004a092401b8c5305b1003601680170c9e002c0068025070614c47b9400d807e006a005c02d0052002c00d802b01220032005c041002e193c1c2802d005200bc01280390026010c01d801101ca00f44ef82bd0016000c1608035048d002e009800b026d010e016802f0026092c12b87d7002600bc110821d03d20922017c025007200b400b80290c96414420d802e8083009401c861c805f0b9c02086ea8007006c063802f000637b2006c00d0fe501060068f5a806f003401b403f801a098a01ec00d016500ee00680cc80032f8400040398e060002018c00d0fe900be00687c2805b1eac000402b801a2212014c6850001009635f8000804714a4000401f9cae000200ec00d142d006e00683ae8033003417540178d060002008c00d1e4d003e1b78000801b3cfc000400b8062095c0a34007800207bc0008007005602a4013843f02420b9c35e836f051a0b740eb86ea800f12f420e80070a5e065c01e800b0096004c0cb801500bd002e19381ca800f107400387c9083a10fc20f80070a9e10e401180b50f5602c41158359048e0aa412482010019001e25e852f032e00f41694003800e002c0018d948017172c10540078106365427e8e3280070a9427e85cd1c61000600b80010022002c0018025022a01ca001c629000e00e400d800318ae003a001c00b002e000c2a484d300020044304800701f600fc35a86090a360064082834901c1006e00b82a10005002e00b80030002004400380fb04360b3c80486b48007000c005856d097a009400d8e350161006e0008e390021002e003803900360a7c00580f70085002e14f80010022005c00380fb0aae044c2bb86b5001614b2008c1970002001c01c80130536007c012801d0022003a00ec0170052010c2ab80070072000402380590d4a005400e401f832e004c14d8029008618a40038039002a007c016800f071e00ba016c017005a156c2b6805a8053001c01c8001002e005400f82cd001e00a42a78047004a146c016855b0ada0b84001402d8d4a1a841c58c97009900a600380390036016407b40018076001c01c8001004a0afc1df800700720e4c037801e8003001c01c8001008600ec25e801b036200a473f8ccf001e00761c58e5d003d000601d804f003a000c07d80170226065c01d8091000214340168063053500b60fd831702da23a200ec0fb002e044c0cb803b0052003c00080770081005e009801d007600b400b8043053639ec2018045096640e40248f63032d0116016801700ae019465d401d805a001c00b80390086004c14d801d1cf61a340fc8403032e3fc47cc802500a63ea200bc01700760114027c029001d011600b8091000e00e4022801f0726005c0334045802e00ec014800f012239741c580668053001c01c838f077e004c027829a802f005c07480070072003c1c782fb005d005e13480070072005c009829b0052007c1c9804500360efc1e086a50d4600140f980dd035a159c30b8174808b00a400f800700c2000c009829b0d0e00e40228005004900a600380610006059c3438039002e39741c5806b0b06011401283bf07821a9435180dd05760634014406b805a3ebc00d406180c201ac2958007007201b4037c38b071e3974007406d853e1a92035c01b000e00e45c6801e80cf001c01c803b182612f40124061805a132c003803900c2007c1c9801305363c2c0f982ef064a1a8a030c061001e0c0c229406394be2382030c0070072018402185531ed206a40e980e880c3001c01c838f02b23a64074405f8182088a02cc0c1010d015e060823480a70304224404d818210ea025c0c1147d01260608a58808703044714039818228f2016c0c114f900960608abc803f03044e7401b81822aa200bc0c11105003e0608a08800f03040078a09002e000c00d80e90182005c003805315522ef40078a091dde01240808a590086161a00dc4cf11c5003e00d800702ae0304003801b00a61a540e48017000605f4007810114fa0194620401b8182001c00d82791551006e06088e3002e007c001855f003605a42c5401b80260a6c648801a803f001c13c80170182000c7bf8aa8803703044e780c1073e005c003817706aa0f2c25c81a6802f001c05d80c1002e001c444801b0a92080405a401b803607e4074801d8182016453e4017802e007c14440178182006c009829b002e018200dc0c10036001c444854d003a009443c8092804b030400d800711120094031875504ba1362012c0c1000e006c056802d00ae16042ad854d08fa2af4444849f03be063c37e8bd71c6a226455c401d8a9a11f405682df03da015c26c8755093e077c1ab817f04fe0e1a00dc0c100360074009804b053500760608a09000e222400e8025000e012414d401d8182001c00d854d14fa282452c81c900260a6c00e808108da2054201903915650076630818280370304003801b00a62aa4043801d00be296200ecbe9000d006e0608007056e2af450488e30036)) (q (ReplayFast.packedGroup 2 0x1c5338009003a269418e800514ed002600e8f711352254400a8a70800f005c326801f0d2a00b40008039004e2c4c2788121184210e43a880070011000e00b864d003e1a540168029004a00e4073800b0006003425482bd00ba1cec2378440801b0b9c0908c210bae0172005c619004e00c41854003805a) (q (ReplayFast.packedGroup 1 0x55402a8121000e11fc0bf8736800f00e40008121016e032400284df005a000c012801302aa367c375874d0dfa0062002c02d000200bc01280390026) (ReplayFast.packedGroup 0 0x3c011800509be007c34a802d0002000c01c801305ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32424 : (runProg 6 (evenMask 217) (s32424,get4 s32424 0) p32424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h53 h54 h58 h61 h63 h64 h76 h77 h84 h94 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4431,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z891 84),Z5575,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1706,Z6386,Z1706,Z1706⟩,⟨(R u126 Z2809 126),Z7653,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z247,(R (R Z4712 u53 53) u117 117),Z247,Z247⟩,⟨Z1114,Z5817,Z1114,Z1114⟩,⟨(R u104 Z1966 104),(R Z6556 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3120⟩,⟨⟨Z440,Z5240,Z440,Z440⟩,⟨(R u121 Z1271 121),(R Z6028 u68 68),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2202 43),(R (R Z6754 u28 28) u68 68),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3470⟩,⟨⟨(R (R Z703 u77 77) u94 94),Z5426,(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨Z1484,Z6204,Z1484,Z1484⟩,⟨(R (R Z2453 u107 107) u127 127),Z7199,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R (R Z5628 u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1754 100),Z6424,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2874 u117 117),(R Z7767 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z298,Z4956,Z298,Z298⟩,⟨(R u7 Z1149 7),Z5841,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z6594 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z482 76),Z5301,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1338,Z6068,Z1338,Z1338⟩,⟨(R u76 Z2284 76),(R Z6809 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3524⟩,⟨⟨(R u71 Z748 71),Z5466,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1581,(R (R Z6256 u28 28) u77 77),Z1581,Z1581⟩,⟨(R u121 Z2535 121),(R (R Z7322 u28 28) u77 77),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4264⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5710,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6472,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z5017 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1198,(R Z5956 u68 68),Z1198,Z1198⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6644,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3322⟩,⟨⟨(R u76 Z579 76),(R (R Z5348 u53 53) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1388,Z6120,Z1388,Z1388⟩,⟨(R Z2345 u77 77),(R Z6868 u68 68),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3663⟩,⟨⟨(R u76 Z790 76),(R (R Z5495 u53 53) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6300,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2610 u116 116),(R Z7387 u77 77),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4315⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4659 u53 53) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),Z5766,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1923 u117 117),Z6512,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z5051 u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,(R (R Z5990 u28 28) u68 68),Z1224,Z1224⟩,⟨Z2145,(R Z6702 u116 116),Z2145,Z2145⟩,Z3384⟩,⟨⟨Z621,Z5403,Z621,Z621⟩,⟨(R u76 Z1432 76),Z6168,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u43 Z2406 43),Z6898,(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3868⟩,⟨⟨(R u1 Z825 1),Z5519,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1659,Z6340,Z1659,Z1659⟩,⟨Z2658,(R (R Z7595 u28 28) u116 116),Z2658,Z2658⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4442,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R (R Z5582 u53 53) u117 117),Z897,Z897⟩,⟨(R Z1735 u36 36),Z6398,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2816 126),Z7702,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z268,(R (R Z4716 u53 53) u117 117),Z268,Z268⟩,⟨(R Z1127 u94 94),Z5821,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),(R (R Z6564 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R Z464 u12 12),Z5270,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1279 121),(R Z6038 u77 77),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),(R Z6760 u68 68),(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,Z3488⟩,⟨⟨(R u7 Z710 7),Z5433,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1498 u77 77) u94 94),Z6218,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7251 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4539 u53 53) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,Z5633,Z943,Z943⟩,⟨Z1758,Z6440,Z1758,Z1758⟩,⟨Z2878,Z7791,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4962 u53 53) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z5848 u53 53) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6602,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u126 Z3301 126)⟩,⟨⟨Z486,(R (R Z5308 u53 53) u117 117),Z486,Z486⟩,⟨Z1352,Z6078,Z1352,Z1352⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6820 u68 68),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3548⟩,⟨⟨Z758,Z5470,Z758,Z758⟩,⟨Z1590,(R Z6266 u77 77),Z1590,Z1590⟩,⟨(R u121 Z2548 121),(R Z7334 u77 77),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4633 u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R Z5734 u53 53) u117 117),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1893,(R Z6486 u116 116),Z1893,Z1893⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z5032 u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1206,(R (R Z5966 u68 68) u77 77),Z1206,Z1206⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6652,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3351⟩,⟨⟨(R u76 Z588 76),Z5375,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1392,(R Z6132 u28 28),Z1392,Z1392⟩,⟨(R u126 Z2380 126),(R Z6885 u77 77),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3670⟩,⟨⟨(R u76 Z796 76),Z5500,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1638,(R Z6310 u28 28),Z1638,Z1638⟩,⟨Z2617,Z7471,Z2617,Z2617⟩,Z4330⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4666,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1076,Z5771,Z1076,Z1076⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6526 u116 116),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5204 u53 53) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1228,(R Z5998 u68 68),Z1228,Z1228⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6710 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3390⟩,⟨⟨Z653,(R (R Z5408 u53 53) u117 117),Z653,Z653⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6180,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u63 Z2411 63),(R (R Z6922 u28 28) u77 77),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z4079⟩,⟨⟨(R u65 Z840 65),Z5546,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1675 1),Z6352,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2662 u116 116),Z7612,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4448,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),Z5610,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1741 100),Z6406,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u63 Z2830 63),(R Z7738 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z288,Z4934,Z288,Z288⟩,⟨(R u7 Z1135 7),(R (R Z5828 u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6572,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3200 126)⟩,⟨⟨Z472,Z5275,Z472,Z472⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6046,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2245 43),(R (R Z6767 u68 68) u77 77),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3501⟩,⟨⟨(R u7 Z719 7),Z5438,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,(R Z6228 u116 116),Z1558,Z1558⟩,⟨(R u104 Z2489 104),Z7261,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R (R Z4240 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4562,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z950 84),(R (R Z5639 u53 53) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1792 100),Z6448,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u104 Z2912 104),(R Z7828 u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4975 u53 53) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5857 u53 53) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2064 104),Z6620,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z520 76),Z5324,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z6092,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z2313,(R (R Z6839 u28 28) u68 68),Z2313,Z2313⟩,Z3613⟩,⟨⟨Z774,(R (R Z5484 u53 53) u117 117),Z774,Z774⟩,⟨(R Z1602 u127 127),(R Z6282 u77 77),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2570,(R (R Z7356 u28 28) u77 77),Z2570,Z2570⟩,Z4296⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4640,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1034,Z5740,Z1034,Z1034⟩,⟨Z1898,(R Z6494 u28 28),Z1898,Z1898⟩,(R u121 Z2958 121)⟩,⟨⟨Z334,Z5039,Z334,Z334⟩,⟨(R u84 Z1213 84),(R Z5974 u68 68),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6666 u116 116),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3357⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5379,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u76 Z1423 76),Z6142,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2388 126),Z6889,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3800⟩,⟨⟨Z800,Z5506,Z800,Z800⟩,⟨Z1650,Z6318,Z1650,Z1650⟩,⟨Z2626,Z7536,Z2626,Z2626⟩,Z4343⟩⟩,⟨⟨⟨Z194,(R (R Z4680 u53 53) u117 117),Z194,Z194⟩,⟨Z1088,Z5776,Z1088,Z1088⟩,⟨(R u104 Z1952 104),(R Z6534 u28 28),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u1 Z398 1),Z5212,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z6006 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,(R Z6722 u68 68),Z2183,Z2183⟩,Z3427⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5413 u53 53) u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1447,Z6188,Z1447,Z1447⟩,⟨(R u63 Z2417 63),(R Z7000 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z4104⟩,⟨⟨(R u65 Z849 65),Z5561,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z6364 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z7622,Z2667,Z2667⟩,(R (R Z4406 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4456 u53 53) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z5614,Z908,Z908⟩,⟨(R u100 Z1749 100),Z6416,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2848 u53 53),(R Z7753 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z294,(R (R Z4948 u53 53) u117 117),Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5833 u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6586,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z478 76),(R (R Z5294 u53 53) u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1322,Z6058,Z1322,Z1322⟩,⟨(R u100 Z2279 100),(R (R Z6776 u68 68) u77 77),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3517⟩,⟨⟨(R u7 Z725 7),(R (R Z5460 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1566 63),(R Z6240 u77 77),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2503,Z7287,Z2503,Z2503⟩,Z4254⟩⟩,⟨⟨⟨Z35,(R (R Z4576 u53 53) u117 117),Z35,Z35⟩,⟨(R u84 Z997 84),Z5644,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6458,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u57 Z2946 57),(R Z7842 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4989,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5864 u53 53) u117 117),Z1182,Z1182⟩,⟨(R u104 Z2070 104),Z6630,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3318⟩,⟨⟨(R u76 Z573 76),(R (R Z5336 u53 53) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1375,Z6104,Z1375,Z1375⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6853 u68 68),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3645⟩,⟨⟨(R Z783 u12 12),Z5489,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1606,(R Z6292 u77 77),Z1606,Z1606⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7367 u77 77),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4302⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4650,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5748 u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1919,Z6502,Z1919,Z1919⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z339 7),Z5044,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),(R Z5982 u68 68),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2126 121),Z6690,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3375⟩,⟨⟨Z609,Z5398,Z609,Z609⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6158,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2394 126),Z6893,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3824⟩,⟨⟨Z811,Z5514,Z811,Z811⟩,⟨(R Z1654 u94 94),Z6326,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2652,(R Z7588 u28 28),Z2652,Z2652⟩,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4696 u53 53) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5781,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1960,(R Z6544 u28 28),Z1960,Z1960⟩,Z3103⟩,⟨⟨(R u65 Z422 65),Z5222,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),(R Z6020 u68 68),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2188,(R (R Z6748 u68 68) u77 77),Z2188,Z2188⟩,Z3445⟩,⟨⟨Z689,Z5421,Z689,Z689⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6196 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2449 u107 107),Z7092,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4115⟩,⟨⟨Z864,Z5566,Z864,Z864⟩,⟨(R u65 Z1700 65),Z6374,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7631,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4437,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),(R (R Z5577 u53 53) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,⟨(R u126 Z2812 126),Z7659,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z261,(R (R Z4713 u53 53) u117 117),Z261,Z261⟩,⟨(R Z1123 u94 94),Z5818,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1969,(R Z6558 u28 28),Z1969,Z1969⟩,(R Z3121 u116 116)⟩,⟨⟨Z459,(R (R Z5243 u53 53) u117 117),Z459,Z459⟩,⟨(R u121 Z1274 121),Z6030,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u43 Z2204 43),(R Z6755 u68 68),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3471⟩,⟨⟨(R Z704 u94 94),(R (R Z5427 u53 53) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1495 u94 94),Z6206,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2454,Z7220,Z2454,Z2454⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),Z5629,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1755,Z6428,Z1755,Z1755⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7768 u28 28) u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),Z4958,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1158 71),(R (R Z5843 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),(R Z6596 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z483,(R (R Z5303 u53 53) u117 117),Z483,Z483⟩,⟨(R Z1339 u94 94),Z6070,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u100 Z2285 100),(R Z6811 u68 68),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3545⟩,⟨⟨(R u71 Z749 71),Z5467,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1582,(R Z6258 u77 77),Z1582,Z1582⟩,⟨(R u121 Z2541 121),(R Z7323 u77 77),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4623,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5713 u53 53) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1871,Z6478,Z1871,Z1871⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z327 71),Z5018,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1202,(R Z5958 u68 68),Z1202,Z1202⟩,⟨(R u104 Z2076 104),(R Z6646 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3325⟩,⟨⟨(R u76 Z582 76),Z5350,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1389,Z6122,Z1389,Z1389⟩,⟨(R Z2346 u77 77),(R Z6871 u68 68),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3665⟩,⟨⟨(R u76 Z791 76),Z5496,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6304,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2611,(R Z7392 u77 77),Z2611,Z2611⟩,Z4316⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4660 u53 53) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u117 117),Z5768,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1924,Z6518,Z1924,Z1924⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5052 u53 53) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1225 84),(R (R Z5992 u28 28) u68 68),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2151,(R Z6704 u116 116),Z2151,Z2151⟩,Z3385⟩,⟨⟨Z623,(R (R Z5404 u53 53) u117 117),Z623,Z623⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6172 u77 77),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z6899 u116 116),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3967⟩,⟨⟨(R u1 Z827 1),(R (R Z5538 u53 53) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1663 1),(R Z6342 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z7596 u28 28),Z2659,Z2659⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4443,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z901 84),Z5584,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1738 u36 36),Z6400,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u126 Z2818 126),(R Z7734 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z269,Z4722,Z269,Z269⟩,⟨(R Z1128 u94 94),Z5823,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),(R Z6566 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u76 Z467 76),Z5271,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1280 121),(R Z6040 u77 77),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u43 Z2215 43) u59 59) u171 171),(R Z6761 u68 68),(R (R (R u43 Z2215 43) u59 59) u171 171),(R (R (R u43 Z2215 43) u59 59) u171 171)⟩,Z3489⟩,⟨⟨(R u7 Z713 7),Z5435,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,Z6222,Z1553,Z1553⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7253 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4540 u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),(R (R Z5634 u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1763,(R Z6442 u116 116),Z1763,Z1763⟩,⟨Z2885,Z7795,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z313 7),Z4963,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1167 71),Z5850,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2059 104),Z6608,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u126 Z3302 126)⟩,⟨⟨Z491,Z5310,Z491,Z491⟩,⟨Z1353,Z6080,Z1353,Z1353⟩,⟨Z2295,(R Z6823 u68 68),Z2295,Z2295⟩,Z3550⟩,⟨⟨Z761,Z5471,Z761,Z761⟩,⟨Z1591,(R Z6268 u77 77),Z1591,Z1591⟩,⟨Z2560,(R Z7342 u77 77),Z2560,Z2560⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4634 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5736,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R Z1894 u53 53),(R Z6488 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z331 71),Z5033,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u20 20),(R (R Z5968 u68 68) u77 77),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2089 57),Z6658,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352⟩,⟨⟨(R u76 Z591 76),Z5376,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1393,Z6134,Z1393,Z1393⟩,⟨(R u126 Z2382 126),Z6886,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3729⟩,⟨⟨(R u76 Z797 76),Z5501,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1640,(R Z6312 u28 28),Z1640,Z1640⟩,⟨Z2619,Z7483,Z2619,Z2619⟩,Z4337⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4667,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1077,Z5772,Z1077,Z1077⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6528 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z3059 121)⟩,⟨⟨Z387,Z5205,Z387,Z387⟩,⟨Z1232,(R Z6000 u68 68),Z1232,Z1232⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6712 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3413⟩,⟨⟨Z654,Z5409,Z654,Z654⟩,⟨(R u84 Z1438 84),Z6182,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2412 43),(R Z6931 u77 77),(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z4084⟩,⟨⟨(R u65 Z843 65),(R (R Z5547 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1677 1),Z6356,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2663 u116 116),Z7614,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4450,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z905 84),Z5611,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1743,Z6408,Z1743,Z1743⟩,⟨(R u63 Z2833 63),(R Z7750 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z290,Z4935,Z290,Z290⟩,⟨(R u7 Z1137 7),Z5829,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6574,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3201 126)⟩,⟨⟨Z473,(R (R Z5288 u53 53) u117 117),Z473,Z473⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6048,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2248 43),(R (R Z6770 u68 68) u77 77),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3503⟩,⟨⟨(R u7 Z720 7),(R (R Z5439 u53 53) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1560 63),Z6232,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2490,Z7262,Z2490,Z2490⟩,Z4245⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),Z5640,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1794 100),Z6452,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u104 Z2914 104),Z7829,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z318 71),Z4983,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5858 u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6622 u116 116),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z522 76),Z5327,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z6094 u116 116),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z6841 u28 28) u68 68),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3633⟩,⟨⟨(R Z779 u12 12),Z5485,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1603 u127 127),(R Z6284 u77 77),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2576,(R (R Z7359 u28 28) u77 77),Z2576,Z2576⟩,(R (R Z4298 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,Z5741,Z1044,Z1044⟩,⟨Z1899,(R Z6496 u28 28),Z1899,Z1899⟩,(R u121 Z2959 121)⟩,⟨⟨(R u7 Z335 7),Z5040,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R Z5976 u68 68),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2115 121),(R Z6668 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3359⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5380,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u84 Z1425 84),Z6144,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2390 126),Z6890,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3820⟩,⟨⟨(R u76 Z801 76),Z5510,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1651,Z6320,Z1651,Z1651⟩,⟨Z2629,Z7538,Z2629,Z2629⟩,Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4686,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5777,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1954 104),(R Z6536 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u1 Z404 1),Z5215,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1248 57),(R Z6008 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,(R Z6728 u68 68),Z2185,Z2185⟩,Z3428⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5415,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1459,Z6190,Z1459,Z1459⟩,⟨Z2429,Z7001,Z2429,Z2429⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z5562 u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),Z6366,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z7627,Z2668,Z2668⟩,(R (R Z4407 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4458,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,Z5615,Z909,Z909⟩,⟨(R u100 Z1750 100),Z6418,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2858,(R Z7763 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z295,Z4949,Z295,Z295⟩,⟨(R u7 Z1145 7),Z5838,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6588,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z479 76),Z5296,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1328,Z6060,Z1328,Z1328⟩,⟨(R u76 Z2281 76),(R Z6790 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3519⟩,⟨⟨(R u71 Z736 71),Z5461,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1569 63),(R Z6244 u77 77),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2507,(R Z7288 u116 116),Z2507,Z2507⟩,Z4259⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),(R (R Z5647 u53 53) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1846 100),Z6460,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2947 57),(R Z7851 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5008 u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1191,Z5866,Z1191,Z1191⟩,⟨(R u104 Z2072 104),Z6632,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3319⟩,⟨⟨(R u76 Z575 76),Z5342,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1384,Z6114,Z1384,Z1384⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6855 u68 68),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3649⟩,⟨⟨(R u76 Z785 76),(R (R Z5490 u53 53) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1614,Z6294,Z1614,Z1614⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7369 u77 77),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z5750,Z1051,Z1051⟩,⟨(R Z1920 u117 117),Z6506,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z340 7),Z5045,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1221 84),(R Z5984 u68 68),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2128 121),Z6692,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3376⟩,⟨⟨Z615,(R (R Z5399 u53 53) u117 117),Z615,Z615⟩,⟨(R u84 Z1429 84),Z6160,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,Z3825⟩,⟨⟨(R u1 Z814 1),Z5515,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1655 u94 94),Z6328,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2655,(R Z7590 u28 28),Z2655,Z2655⟩,Z4352⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4702,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5783 u53 53) u117 117),Z1103,Z1103⟩,⟨(R u104 Z1961 104),(R Z6546 u28 28),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3116⟩,⟨⟨(R u65 Z427 65),Z5227,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R (R Z6022 u68 68) u116 116),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u43 Z2194 43),(R Z6749 u68 68),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3446⟩,⟨⟨(R (R Z699 u77 77) u94 94),Z5423,(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6198,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z7178 u28 28) u77 77),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z4192⟩,⟨⟨Z882,(R (R Z5568 u53 53) u117 117),Z882,Z882⟩,⟨(R u65 Z1701 65),Z6376,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7643 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4439,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),Z5579,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1729,Z6392,Z1729,Z1729⟩,⟨(R u126 Z2813 126),Z7672,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z265,(R (R Z4714 u53 53) u117 117),Z265,Z265⟩,⟨(R Z1124 u94 94),(R (R Z5819 u53 53) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1975,(R Z6560 u28 28),Z1975,Z1975⟩,(R Z3123 u116 116)⟩,⟨⟨Z460,Z5245,Z460,Z460⟩,⟨(R u121 Z1276 121),Z6032,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2207 43),(R Z6756 u68 68),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3472⟩,⟨⟨Z705,Z5429,Z705,Z705⟩,⟨(R (R Z1496 u77 77) u94 94),Z6208,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2461,(R Z7248 u28 28),Z2461,Z2461⟩,Z4225⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),Z5630,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1756,Z6434,Z1756,Z1756⟩,⟨(R Z2876 u127 127),Z7778,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4960,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5844,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),Z6598,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z484,Z5305,Z484,Z484⟩,⟨(R Z1340 u94 94),Z6074,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6817 u68 68),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3546⟩,⟨⟨(R u71 Z751 71),Z5468,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1584,(R Z6260 u77 77),Z1584,Z1584⟩,⟨(R u121 Z2542 121),(R Z7329 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4624,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5715,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1873,Z6482,Z1873,Z1873⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z328 71),Z5019,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),(R Z5962 u68 68),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z2080 104),(R Z6648 u116 116),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3326⟩,⟨⟨(R u76 Z584 76),(R (R Z5369 u53 53) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1390,Z6126,Z1390,Z1390⟩,⟨(R Z2347 u77 77),(R Z6878 u68 68),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3666⟩,⟨⟨Z794,Z5497,Z794,Z794⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6306,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2612 u116 116),(R Z7396 u77 77),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u117 117),Z5769,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1931,Z6522,Z1931,Z1931⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z368 71),Z5054,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1226 84),(R Z5994 u68 68),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6706,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3386⟩,⟨⟨Z625,Z5405,Z625,Z625⟩,⟨(R u84 Z1435 84),Z6174,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u43 Z2408 43),Z6900,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z4062⟩,⟨⟨(R u1 Z828 1),Z5544,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1666 1),(R Z6344 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2660 u116 116),Z7602,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4444,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),Z5601,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1739 100),Z6402,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2821 u117 117),(R Z7735 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z270,Z4724,Z270,Z270⟩,⟨Z1129,(R (R Z5824 u53 53) u117 117),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z6568 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u76 Z469 76),(R (R Z5273 u53 53) u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,Z6042,Z1288,Z1288⟩,⟨Z2242,(R Z6763 u68 68),Z2242,Z2242⟩,Z3498⟩,⟨⟨(R u7 Z714 7),Z5436,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1554,Z6224,Z1554,Z1554⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7254 u28 28),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4548,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z947 84),Z5636,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,(R Z6444 u116 116),Z1765,Z1765⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7821 u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z315 7),Z4966,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5853 u53 53) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6614,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u126 Z3303 126)⟩,⟨⟨Z493,Z5316,Z493,Z493⟩,⟨Z1355,Z6086,Z1355,Z1355⟩,⟨Z2308,(R Z6826 u68 68),Z2308,Z2308⟩,Z3609⟩,⟨⟨Z768,Z5481,Z768,Z768⟩,⟨Z1600,(R Z6272 u77 77),Z1600,Z1600⟩,⟨Z2563,(R (R Z7343 u28 28) u77 77),Z2563,Z2563⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4635 u53 53) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5738,Z1023,Z1023⟩,⟨(R Z1895 u53 53),Z6490,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z332 71),Z5034,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),(R Z5970 u68 68),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2093 57),Z6662,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3353⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5377,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1421,Z6136,Z1421,Z1421⟩,⟨(R u126 Z2384 126),Z6887,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3756⟩,⟨⟨Z798,(R (R Z5503 u53 53) u117 117),Z798,Z798⟩,⟨Z1642,Z6314,Z1642,Z1642⟩,⟨Z2620,Z7519,Z2620,Z2620⟩,Z4340⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4668,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1079,Z5774,Z1079,Z1079⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6530,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u1 Z389 1),Z5206,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z6002 u68 68),Z1235,Z1235⟩,⟨Z2171,(R Z6713 u68 68),Z2171,Z2171⟩,Z3422⟩,⟨⟨Z657,Z5410,Z657,Z657⟩,⟨(R u76 Z1439 76),Z6184,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6992 u28 28),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z4095⟩,⟨⟨(R u65 Z845 65),Z5548,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1678 1),Z6358,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2664 u116 116),Z7615,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4452,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z906 84),Z5612,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1744,(R Z6412 u28 28),Z1744,Z1744⟩,⟨(R u63 Z2834 63),(R Z7751 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z292,Z4937,Z292,Z292⟩,⟨(R u7 Z1139 7),Z5830,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6576,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z3202 126)⟩,⟨⟨Z476,Z5290,Z476,Z476⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6052,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2254,(R (R Z6772 u68 68) u77 77),Z2254,Z2254⟩,Z3505⟩,⟨⟨(R u7 Z722 7),Z5441,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1563 63),(R Z6234 u77 77),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u104 Z2495 104),(R Z7276 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z5641,Z958,Z958⟩,⟨(R u100 Z1797 100),(R Z6454 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2926 u116 116),(R Z7830 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4984,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5860,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6626,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z525 76),Z5330,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1372,Z6098,Z1372,Z1372⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6844 u28 28) u68 68),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3642⟩,⟨⟨(R Z780 u12 12),Z5486,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1604 u127 127),(R (R Z6286 u77 77) u116 116),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7363 u77 77),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z4299 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4643,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1046 u53 53),Z5744,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1902,Z6498,Z1902,Z1902⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z336 7),Z5042,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,(R Z5978 u68 68),Z1217,Z1217⟩,⟨(R u121 Z2117 121),Z6670,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5393 u53 53) u117 117),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u76 Z1426 76),Z6146,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2391 126),(R Z6891 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3821⟩,⟨⟨(R u76 Z803 76),Z5511,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1652,Z6322,Z1652,Z1652⟩,⟨Z2632,Z7571,Z2632,Z2632⟩,Z4346⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4688,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5779 u53 53) u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1956,(R Z6538 u28 28),Z1956,Z1956⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u1 Z405 1),(R (R Z5218 u53 53) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1250 57),(R Z6014 u68 68),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2186,(R Z6731 u68 68),Z2186,Z2186⟩,Z3441⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5418,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1461,Z6192,Z1461,Z1461⟩,⟨Z2431,Z7002,Z2431,Z2431⟩,(R (R Z4108 u53 53) u117 117)⟩,⟨⟨(R u65 Z856 65),Z5563,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),Z6368,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2671,Z7629,Z2671,Z2671⟩,(R (R Z4408 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4459,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,Z5625,Z915,Z915⟩,⟨(R u100 Z1752 100),Z6420,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7764 u28 28) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z296,Z4952,Z296,Z296⟩,⟨(R u7 Z1146 7),(R (R Z5839 u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6590,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u76 Z480 76),(R (R Z5299 u53 53) u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1336 u94 94),(R Z6062 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u100 Z2282 100),(R Z6797 u68 68),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3521⟩,⟨⟨(R u71 Z739 71),Z5462,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1574,(R Z6248 u77 77),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z7289,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4260⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R (R Z5648 u53 53) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6464,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7852 u116 116),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z324 71),Z5010,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1196,(R (R Z5869 u53 53) u117 117),Z1196,Z1196⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6638,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3320⟩,⟨⟨(R u76 Z576 76),Z5344,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1385,Z6116,Z1385,Z1385⟩,⟨Z2342,(R Z6863 u68 68),Z2342,Z2342⟩,Z3651⟩,⟨⟨Z787,Z5491,Z787,Z787⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6296,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R Z2607 u116 116),(R Z7380 u77 77),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4654,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z5761,Z1054,Z1054⟩,⟨(R Z1921 u117 117),Z6508,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5047 u53 53) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R Z5986 u68 68),Z1222,Z1222⟩,⟨(R Z2131 u107 107),(R Z6694 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3378⟩,⟨⟨Z618,Z5400,Z618,Z618⟩,⟨(R u76 Z1430 76),(R Z6162 u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u43 Z2402 43),Z6895,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3854⟩,⟨⟨(R u1 Z817 1),Z5516,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1656 u94 94),Z6334,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2656,(R Z7591 u28 28),Z2656,Z2656⟩,(R (R Z4356 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4704,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5784 u53 53) u117 117),Z1105,Z1105⟩,⟨(R u104 Z1962 104),(R Z6548 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u65 Z428 65),(R (R Z5231 u53 53) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R (R Z6024 u68 68) u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2196 43),(R Z6752 u68 68),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3447⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z5424,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6200,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2451 u127 127),(R Z7179 u77 77),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4199⟩,⟨⟨(R Z885 u20 20),Z5572,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1703 65),Z6378,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7651 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4440,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,(R (R Z5581 u53 53) u117 117),Z895,Z895⟩,⟨(R Z1734 u36 36),(R Z6394 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2815 126),(R Z7696 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z267,(R (R Z4715 u53 53) u117 117),Z267,Z267⟩,⟨(R Z1126 u94 94),Z5820,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R (R Z6562 u28 28) u116 116),Z1977,Z1977⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z462 u12 12),(R (R Z5264 u53 53) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1277 121),Z6036,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z6758 u68 68),(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3473⟩,⟨⟨(R u7 Z707 7),Z5432,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1497 u77 77) u94 94),Z6212,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z7250 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),Z5632,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1757,Z6438,Z1757,Z1757⟩,⟨(R (R Z2877 u117 117) u127 127),Z7779,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4961,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R Z5847 u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6600,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z485,(R (R Z5307 u53 53) u117 117),Z485,Z485⟩,⟨Z1341,Z6076,Z1341,Z1341⟩,⟨(R u76 Z2287 76),(R (R Z6819 u28 28) u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3547⟩,⟨⟨(R Z754 u77 77),(R (R Z5469 u53 53) u117 117),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1585,(R Z6264 u77 77),Z1585,Z1585⟩,⟨(R u121 Z2547 121),(R (R Z7333 u28 28) u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4284⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4630,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5730,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1876,Z6484,Z1876,Z1876⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z329 71),Z5029,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),(R Z5964 u68 68),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,Z6650,Z2083,Z2083⟩,Z3328⟩,⟨⟨(R u76 Z585 76),Z5370,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1391,(R Z6130 u28 28),Z1391,Z1391⟩,⟨(R u126 Z2377 126),Z6884,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3668⟩,⟨⟨(R u76 Z795 76),(R (R Z5499 u53 53) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1637,Z6308,Z1637,Z1637⟩,⟨Z2613,Z7408,Z2613,Z2613⟩,Z4320⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4664,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1075 u117 117),(R (R Z5770 u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6524,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5193,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1227 84),(R Z5996 u68 68),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6708,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3388⟩,⟨⟨Z652,Z5406,Z652,Z652⟩,⟨(R u76 Z1436 76),Z6176,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u63 Z2409 63),(R Z6920 u77 77),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z4071⟩,⟨⟨(R u1 Z830 1),Z5545,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1672 1),Z6348,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u116 116),Z7604,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4446,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),Z5606,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1740 100),Z6404,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2825,(R Z7737 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z287,(R (R Z4933 u53 53) u117 117),Z287,Z287⟩,⟨(R u7 Z1132 7),Z5826,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6570,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u76 Z470 76),Z5274,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z6044,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u43 Z2243 43),(R (R Z6766 u68 68) u77 77),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3500⟩,⟨⟨(R u7 Z716 7),Z5437,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1557 63),(R Z6226 u116 116),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u104 Z2485 104),Z7258,(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R (R Z4239 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4557,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z948 84),Z5638,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1788 u36 36),Z6446,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z7822,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z316 7),Z4971,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5855,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6618,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z514 u12 12),(R (R Z5323 u53 53) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z6090,Z1358,Z1358⟩,⟨Z2310,(R Z6830 u68 68),Z2310,Z2310⟩,Z3610⟩,⟨⟨Z773,Z5483,Z773,Z773⟩,⟨(R Z1601 u127 127),(R Z6278 u77 77),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2564,(R (R Z7353 u28 28) u77 77),Z2564,Z2564⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4636 u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R (R Z5739 u53 53) u117 117),Z1025,Z1025⟩,⟨(R Z1897 u53 53),Z6492,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z5038 u53 53) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,(R Z5972 u68 68),Z1212,Z1212⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6664,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3355⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z5378 u53 53) u117 117),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u84 Z1422 84),Z6138,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2386 126),Z6888,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3799⟩,⟨⟨Z799,(R (R Z5504 u53 53) u117 117),Z799,Z799⟩,⟨Z1649,Z6316,Z1649,Z1649⟩,⟨Z2623,Z7531,Z2623,Z2623⟩,Z4342⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4679 u53 53) u117 117),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1082,(R (R Z5775 u53 53) u117 117),Z1082,Z1082⟩,⟨(R u104 Z1951 104),Z6532,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3071⟩,⟨⟨(R u1 Z392 1),Z5208,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z6004 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,(R Z6714 u68 68),Z2180,Z2180⟩,Z3425⟩,⟨⟨Z663,(R (R Z5412 u53 53) u117 117),Z663,Z663⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6186,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u63 Z2415 63),(R Z6997 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z4100⟩,⟨⟨(R u65 Z847 65),Z5549,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),Z6360,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z7621 u116 116),Z2665,Z2665⟩,(R (R Z4405 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4455 u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,(R (R Z5613 u53 53) u117 117),Z907,Z907⟩,⟨Z1746,Z6414,Z1746,Z1746⟩,⟨(R u63 Z2843 63),(R (R Z7752 u28 28) u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z293,Z4944,Z293,Z293⟩,⟨(R u7 Z1141 7),(R (R Z5832 u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6580,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z477 76),Z5292,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6056,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z6773 u68 68) u77 77),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3506⟩,⟨⟨(R u7 Z723 7),Z5454,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,(R Z6236 u77 77),Z1564,Z1564⟩,⟨(R u104 Z2500 104),Z7277,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4574 u53 53) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R Z5643 u53 53) u117 117),Z969,Z969⟩,⟨(R Z1817 u107 107),(R Z6456 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2945 57),Z7831,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4987 u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,(R (R Z5863 u53 53) u117 117),Z1177,Z1177⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6628,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3317⟩,⟨⟨(R Z545 u107 107),Z5332,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1373,Z6100,Z1373,Z1373⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6850 u68 68),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3644⟩,⟨⟨Z782,Z5488,Z782,Z782⟩,⟨(R Z1605 u127 127),(R (R Z6288 u77 77) u116 116),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7364 u77 77),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4300 u53 53) u117 117)⟩⟩,⟨⟨⟨Z88,Z4644,Z88,Z88⟩,⟨(R Z1047 u53 53),Z5745,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1908,Z6500,Z1908,Z1908⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5043 u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R Z5980 u68 68),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2119 121),Z6672,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨Z606,Z5397,Z606,Z606⟩,⟨Z1427,Z6148,Z1427,Z1427⟩,⟨(R u126 Z2393 126),Z6892,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3823⟩,⟨⟨Z808,Z5513,Z808,Z808⟩,⟨(R Z1653 u94 94),Z6324,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2651,Z7577,Z2651,Z2651⟩,Z4348⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4695 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5780,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1957,(R Z6542 u28 28),Z1957,Z1957⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u65 Z415 65),Z5219,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),(R Z6018 u68 68),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2187,(R Z6745 u68 68),Z2187,Z2187⟩,Z3443⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5420,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1464,(R Z6194 u28 28),Z1464,Z1464⟩,⟨(R (R Z2448 u107 107) u127 127),Z7031,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z4114⟩,⟨⟨Z859,Z5564,Z859,Z859⟩,⟨(R u65 Z1698 65),Z6370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,(R Z7630 u116 116),Z2677,Z2677⟩,Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4460,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5627,Z917,Z917⟩,⟨(R u100 Z1753 100),Z6422,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7766 u28 28) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z297,Z4953,Z297,Z297⟩,⟨(R u7 Z1148 7),Z5840,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6592,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z481 76),Z5300,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1337 u94 94),(R Z6064 u28 28),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6803 u68 68),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3522⟩,⟨⟨(R u71 Z740 71),Z5465,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1580,(R Z6252 u77 77),Z1580,Z1580⟩,⟨(R u57 Z2515 57),(R (R Z7310 u28 28) u77 77),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4583,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z5650,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6468,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z325 71),Z5014,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R Z5954 u68 68),Z1197,Z1197⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6642,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3321⟩,⟨⟨(R u76 Z578 76),Z5347,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1386,Z6118,Z1386,Z1386⟩,⟨(R Z2344 u77 77),(R Z6866 u68 68),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3661⟩,⟨⟨Z788,Z5492,Z788,Z788⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6298,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),(R Z7382 u77 77),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4658 u53 53) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R (R Z5764 u53 53) u117 117),Z1070,Z1070⟩,⟨(R Z1922 u117 117),Z6510,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z362 71),Z5049,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1223,(R Z5988 u68 68),Z1223,Z1223⟩,⟨Z2136,Z6698,Z2136,Z2136⟩,Z3382⟩,⟨⟨Z620,Z5401,Z620,Z620⟩,⟨(R u84 Z1431 84),(R Z6164 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u63 Z2404 63),Z6897,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3866⟩,⟨⟨(R u1 Z823 1),(R (R Z5517 u53 53) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1658 u94 94),Z6338,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2657,(R Z7594 u28 28),Z2657,Z2657⟩,Z4358⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4709 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5786,Z1108,Z1108⟩,⟨(R u104 Z1963 104),(R Z6554 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R Z3119 u116 116)⟩,⟨⟨(R Z436 u77 77),Z5237,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u121 Z1270 121),(R Z6026 u68 68),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2198 43),(R Z6753 u68 68),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3469⟩,⟨⟨(R (R Z702 u77 77) u94 94),Z5425,(R (R Z702 u77 77) u94 94),(R (R Z702 u77 77) u94 94)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6202,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7185 u77 77),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4200⟩,⟨⟨(R Z887 u20 20),(R (R Z5573 u53 53) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1704 65),Z6380,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7652,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z4430⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32424 ok32424)
