import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31470 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 882809985938522174) (lf 90117)) (node (lf 12148121765) (lf 8634085118581622439964) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 9150621005030519259220) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076801099) (lf 134706147819630) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 221195) (lf 1008889888475185176) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 8633941016587685855284) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 1103478674856214536) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 882780298318970888) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 1117015860944044043) (lf 14161240211) (lf 14161240211)) (node (lf 134152768102578) (lf 8486421108292781178934) (lf 134152768102578) (lf 134152768102578)) (node (lf 135254024700054) (lf 138004682096660) (lf 135254024700054) (lf 135254024700054)) (node (lf 3350935) (lf 76971719786508) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 8412724187497681911832) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327662) (lf 128655746220096) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6778806307) (lf 1130494776941264932) (lf 6778806307) (lf 6778806307)) (node (lf 3211569) (lf 12348686368) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 3408231) (lf 107758045757508) (lf 1204359)) (node (lf 12282290339) (lf 7822230229749414133804) (lf 12282290339) (lf 12282290339)) (node (lf 40136939708425) (lf 131956025983066) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177901) (lf 1103503967650562116) (lf 16175177901) (lf 16175177901))) (node (node (lf 918820095555379332) (lf 11543085067) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040583343) (lf 8855355988668131672116) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 1103512759717183496) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 792708306576998408) (lf 958565) (lf 958565))) (node (node (lf 10256632915856673923078) (lf 16643981319) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322647) (lf 8855464076158700388406) (lf 135802505322647) (lf 135802505322647)) (node (lf 103972048137830297449857048) (lf 1103503964563554326) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293453) (lf 12348293140) (lf 3293453) (lf 3293453))) (node (node (lf 4228112411) (lf 8412490002516081475612) (lf 4228112411) (lf 4228112411)) (node (lf 140750441922736) (lf 8634085142770878251080) (lf 140750441922736) (lf 140750441922736)) (node (lf 13134604253569890156580) (lf 1103512761596231716) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506491) (lf 7231979450987862016036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 1515685) (lf 7822338316140471222316) (lf 1515685) (lf 1515685)) (node (lf 58829979623499) (lf 9150621013826612281444) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090855) (lf 16442392656) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695889) (lf 900825483422728199) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 119858847760436) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 1103489670241091596) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 882780299124572168) (lf 2039929) (lf 2039929))) (node (node (lf 48929945329673) (lf 8855247886883911794712) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 8634031091878768312378) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034767) (lf 1130512368456482842) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 828753600967917590) (lf 3293463) (lf 3293463))) (node (node (lf 35736342700049) (lf 8264979100320919928860) (lf 35736342700049) (lf 35736342700049)) (node (lf 8338874188302428700867) (lf 116561923440716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007335) (lf 1103503965637296166) (lf 15504007335) (lf 15504007335)) (node (lf 3342661) (lf 855775194571587622) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 128654538801314) (lf 128654404042796) (lf 128654538801314) (lf 128654538801314)) (node (lf 1053962173263995074) (lf 138000521404464) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16175194349) (lf 7305586267904576503816) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288604689) (lf 1008922871206674443) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 136351522422836) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623764) (lf 137999849668628) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007277) (lf 792710503452540940) (lf 2007277) (lf 2007277))) (node (node (lf 102815008792731) (lf 8265042148516679974936) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 9150503900445091135552) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018385) (lf 138001460477984) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178789) (lf 7305658335394219212826) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 8265060165114212745244) (lf 1466531) (lf 1466531)) (node (lf 125908377182403) (lf 9150666036628746534988) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081639) (lf 1130525564072607792) (lf 16712081639) (lf 16712081639)) (node (lf 3211601) (lf 96762929479728) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155655) (lf 3244383) (lf 891817185193279550) (lf 155655)) (node (lf 15369412773) (lf 8486529180390187106332) (lf 15369412773) (lf 15369412773)) (node (lf 12027736546106405347334) (lf 9150666041026793046100) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 199018786078794) (lf 1130512370872401982) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 80999653353768227677749252) (lf 10200743947) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 7822320306140008218676) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 1130507969201946632) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 6125057697579801018376) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 1080989262411497483) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307680295) (lf 8412670160794827784246) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 1130493676490096662) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 792710505600253964) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 9150593950447406153752) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 860289795624386718) (lf 8486421118188385828936) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789635) (lf 1103486373316771876) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 104459510726688) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3441003) (lf 909835982286176326) (lf 1597587)) (node (lf 8486322024707295297670) (lf 98967589650476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 9150612004428334268512) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855504637150434525356) (lf 1130514570432561222) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 385041) (lf 954862086109429812) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 8265096207105371308084) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412361) (lf 137998104690700) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 891813890416492552) (lf 2007269) (lf 2007269))) (node (node (lf 12282175639) (lf 8264843990133075312664) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 128655075131446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 134700509429786) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 5368971284) (lf 3244303) (lf 3244303))) (node (node (lf 6375858207) (lf 7822230220953321111580) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 125357748158536) (lf 5033730115) (lf 5033730115)) (node (lf 15906676933) (lf 134702523793446) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 7010555472807673069606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 1450121) (lf 8634031084182186917932) (lf 1450121) (lf 1450121)) (node (lf 99740291179273090748661770) (lf 9150666049822886068324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913796814) (lf 134705073340504) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1433759) (lf 12886007872) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 8855446060660679245876) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 1130514566540247052) (lf 14295916739) (lf 14295916739)) (node (lf 206716307144792) (lf 891787498916200456) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12349284502) (lf 7822239225953552613400) (lf 12349284502) (lf 12349284502)) (node (lf 16711622837) (lf 119859250413626) (lf 16711622837) (lf 16711622837)) (node (lf 12913153249393756454942) (lf 137999044706330) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 101165136740374) (lf 3244315) (lf 3244315))) (node (node (lf 87046200935750735069642768) (lf 102265050841116) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 46734412161093) (lf 8634085144969901506636) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 134702523875376) (lf 16577781959) (lf 16577781959)) (node (lf 3260743) (lf 891803991590617126) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760533807327459983364) (lf 3383707) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 7379517383576880857140) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1103458883646619656) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011731837104) (lf 693629111553441800) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879456909) (lf 1117009264881107028) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 9150422830154240180278) (lf 12282388643) (lf 12282388643)) (node (lf 16376307922) (lf 16845832212) (lf 16376307922) (lf 16376307922)) (node (lf 17249018049) (lf 891789696731086860) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073885339) (lf 7822338305145354944536) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 138001997414432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 101165405175834) (lf 3211559) (lf 3211559))) (node (node (lf 55528894275619) (lf 112160655638556) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111478853765) (lf 119860995244116) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892553) (lf 138001461477438) (lf 1892553) (lf 1892553)) (node (lf 3391829) (lf 999903583229689918) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 104459510874174) (lf 286739)) (node (lf 8412526040113556504708) (lf 8634112140179386712092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486189767) (lf 8634085152666482901082) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772442827) (lf 134702925807678) (lf 15772442827) (lf 15772442827))) (node (node (lf 95118293082253) (lf 1008892087498440732) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 8633977045384704884788) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1103492968507588616) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 828753600028393480) (lf 2056403) (lf 2056403))) (node (node (lf 46732801122309) (lf 15436144742) (lf 46732801122309) (lf 46732801122309)) (node (lf 65425170161687) (lf 116560447045686) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865689) (lf 134702523662358) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 891789697402585100) (lf 3227913) (lf 3227913))) (node (node (lf 10537353356) (lf 126454038577176) (lf 10537353356) (lf 10537353356)) (node (lf 175926223028256) (lf 8265096218100487585864) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 1130512369127571492) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 107758045659168) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3260783) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 100067101294636) (lf 11879637129) (lf 11879637129)) (node (lf 12101460473106039078920) (lf 126458870415456) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129856929839) (lf 138001997561926) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385031) (lf 12080021515) (lf 385031) (lf 385031)) (node (lf 11216124835161333678096) (lf 8855392017465150701620) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418185) (lf 134699569905676) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 1071957875511640072) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768341) (lf 85772107743256) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639157) (lf 7379562422871689527354) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 1130494776270176282) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 104465953177620) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 8855247889082935050268) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 128656283091016) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365607) (lf 1103489671985922086) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473729) (lf 891813892429758502) (lf 3473729) (lf 3473729)))) (node (node (node (lf 882795696314450053) (lf 3473785) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 15772016813) (lf 8486511174787770613804) (lf 15772016813) (lf 15772016813)) (node (lf 120410416455883) (lf 131956831289446) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317645164718) (lf 630578715964833800) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187857) (lf 1026930675263766600) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 8634103146174271488052) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728659) (lf 1130525561656688652) (lf 1728659) (lf 1728659)) (node (lf 2056427) (lf 1071931485487497224) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 125356808634426) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195727) (lf 1130534358689366042) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 7453376400973216923670) (lf 3440925) (lf 3440925))) (node (node (lf 87046201075363972785569808) (lf 105563585773596) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 55531042021381) (lf 8634103159368411021388) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726941383) (lf 1103490772168654896) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490121) (lf 7231979457584931782704) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10268778629) (lf 109960223064075) (lf 10268778629) (lf 10268778629)) (node (lf 164929764360204) (lf 8264961099116549947444) (lf 164929764360204) (lf 164929764360204)) (node (lf 1495239061920104460) (lf 1103466580228128776) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 7305604282303086018568) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 14630838362) (lf 1543675923) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 9150449851752004452406) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14161600663) (lf 134703462531092) (lf 14161600663) (lf 14161600663)) (node (lf 1157561459784024256) (lf 999876089398591500) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 837756402579759250) (lf 8265096191712208519192) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576148527) (lf 8486511185782886891584) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843422) (lf 16844980256) (lf 1843422) (lf 1843422)) (node (lf 3326247) (lf 891797394520850458) (lf 3326247) (lf 3326247))) (node (node (lf 10773348923200854310916) (lf 8855392004271011168284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 9150593983432754987092) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040037) (lf 134703731900490) (lf 2040037) (lf 2040037)) (node (lf 3539285) (lf 107764488273988) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 1071961172301512766) (lf 1106053)) (node (lf 10847144907794593103878) (lf 9150666010240467468316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 125358956118106) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726093) (lf 1103490773510832196) (lf 15906726093) (lf 15906726093))) (node (node (lf 112710479093893) (lf 918828887084204043) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564847) (lf 7822338320538517733428) (lf 1564847) (lf 1564847)) (node (lf 7449862223) (lf 134699301928968) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 8191102041038283653128) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 15704342539) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 8634085132875273601078) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426767385) (lf 1130514567211335702) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 891795194289242132) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 131951596797976) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 9150539933640156676168) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876069) (lf 137999715794980) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 5906235424) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 1409392645) (lf 1409392645)) (node (lf 1368201) (lf 7822320301741961707564) (lf 1368201) (lf 1368201)) (node (lf 13490495625) (lf 131956428636256) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 138002265931850) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81605370723245044590002182) (lf 1116992772206690358) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 8412697181293080428596) (lf 12953460911) (lf 12953460911)) (node (lf 101553310987325458780586000) (lf 1130494775330652172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 855758701897170952) (lf 16712130743) (lf 16712130743))) (node (node (lf 48930482233367) (lf 94568200896536) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719513) (lf 109963645616186) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126021967331868826) (lf 1130507970409906202) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326229) (lf 122052099571732) (lf 3326229) (lf 3326229))) (node (node (lf 53330676293663) (lf 7822239228152575868956) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624729795) (lf 8043735291414593568844) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 1130514568285077542) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178821) (lf 999900283486847014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 12550791331) (lf 9150611975841031946284) (lf 12550791331) (lf 12550791331)) (node (lf 129207314768067) (lf 136355146301546) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317723713616) (lf 74772159561736) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5435957261) (lf 1008918473160097799) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 9150639001836842729524) (lf 3557187619) (lf 3557187619)) (node (lf 48933972369477) (lf 16441933844) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105595) (lf 693631310173995020) (lf 2105595) (lf 2105595))) (node (node (lf 50031738740763) (lf 9150449835259330035736) (lf 50031738740763) (lf 50031738740763)) (node (lf 172627486793778) (lf 136351925076026) (lf 172627486793778) (lf 172627486793778)) (node (lf 14967070927) (lf 137999849668640) (lf 14967070927) (lf 14967070927)) (node (lf 3211553) (lf 855768595756744730) (lf 3211553) (lf 3211553))) (node (node (lf 3422871587) (lf 8633977032190565351452) (lf 3422871587) (lf 3422871587)) (node (lf 117111478853827) (lf 9150621000632472748108) (lf 117111478853827) (lf 117111478853827)) (node (lf 16175128805) (lf 134701986218032) (lf 16175128805) (lf 16175128805)) (node (lf 3375437) (lf 882802289357127728) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13490069641) (lf 819738698689216523) (lf 13490069641) (lf 13490069641)) (node (lf 11611185293) (lf 7822257255745224917044) (lf 11611185293) (lf 11611185293)) (node (lf 130305886822541) (lf 1103472077786349576) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 738665108095631368) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1053965465221333003) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703188) (lf 8265042165009354391606) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16577519767) (lf 16844980244) (lf 16577519767) (lf 16577519767)) (node (lf 3227907) (lf 7305604284502109274124) (lf 3227907) (lf 3227907))) (node (node (lf 981886983952621714) (lf 9150539907251877609496) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115691405471) (lf 125357211287616) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 138003608223776) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 91264834125856) (lf 3457325) (lf 3457325))) (node (node (lf 12148056227) (lf 8634058096983858167836) (lf 12148056227) (lf 12148056227)) (node (lf 8412670170696942895236) (lf 8855464092651374805076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1974473) (lf 16845832272) (lf 1974473) (lf 1974473)) (node (lf 3277145) (lf 12348751952) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 882809986475393086) (lf 155653)) (node (lf 11611185285) (lf 8855446047466539712540) (lf 11611185285) (lf 11611185285)) (node (lf 12027628456416746422278) (lf 126458065109076) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630363545429098570) (lf 138004682702958) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 614411) (lf 1026904284635267083) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 9150449850652492824628) (lf 3288719399) (lf 3288719399)) (node (lf 129756131000460) (lf 1130500272620437512) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007251) (lf 891787497707929608) (lf 2007251) (lf 2007251))) (node (node (lf 945853788618670227) (lf 15033491552) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134152566751396) (lf 9150503894947532996662) (lf 134152566751396) (lf 134152566751396)) (node (lf 135254830006422) (lf 1130488178931875862) (lf 135254830006422) (lf 135254830006422)) (node (lf 3416479) (lf 828753600296828940) (lf 3416479) (lf 3416479))) (node (node (lf 18143888187405) (lf 8486511163792654336024) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299327646) (lf 9150666030031676768320) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181492323) (lf 1130500274499485732) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 12348751904) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 3424615) (lf 999906875724660804) (lf 1335431)) (node (lf 12282355879) (lf 8264952087519248678956) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852103) (lf 136354072559706) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676941) (lf 1130525565414785092) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401540) (lf 864790093561856052) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 9150503893848021368884) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 1130534357481406472) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 792708307113869320) (lf 958549) (lf 958549))) (node (node (lf 10256632915856606773254) (lf 16644104312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 9150611981338590085174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1130525562327777302) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 104457765650452) (lf 3326221) (lf 3326221))) (node (node (lf 6375596059) (lf 8486276978811053899804) (lf 6375596059) (lf 6375596059)) (node (lf 140750441873584) (lf 9150593976835685220424) (lf 140750441873584) (lf 140750441873584)) (node (lf 1603345245796859940) (lf 1130534359360454692) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3522875) (lf 855774095059959844) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 1351817) (lf 8633995055385167888428) (lf 1351817) (lf 1351817)) (node (lf 58829979639883) (lf 126459138850916) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090799) (lf 134705073340496) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302663) (lf 954868679756480523) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 8412724202890844700724) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 1103490769752735756) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 882780299661443080) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48930482233353) (lf 9150395792063801491480) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288703129) (lf 9150539925943575281722) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690034719) (lf 1103492969715548186) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326231) (lf 7305658333195195957270) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293657) (lf 8412553052910864777244) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 9150566957436944203852) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1130525563401519142) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 7305793449980110340134) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 128655344124076) (lf 9150666019036560490540) (lf 128655344124076) (lf 128655344124076)) (node (lf 1053962173398212802) (lf 138001997799494) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248952559) (lf 675614716265152520) (lf 17248952559) (lf 17248952559))) (node (node (lf 5436088337) (lf 1026937272333533268) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 7527109351664846848054) (lf 12148170915) (lf 12148170915)) (node (lf 12544308434414017740820) (lf 134701985955860) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140754267570412) (lf 101164465160204) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 120407194837147) (lf 8855337958876459368472) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325083) (lf 112163071557696) (lf 12819325083) (lf 12819325083)) (node (lf 53332690018337) (lf 134703328296992) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195173) (lf 7305703371390492999706) (lf 3195173) (lf 3195173))) (node (node (lf 1859747) (lf 8412634117704157593628) (lf 1859747) (lf 1859747)) (node (lf 117111747322053) (lf 131955086458956) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175128777) (lf 1103512762401538096) (lf 16175128777) (lf 16175128777)) (node (lf 3244369) (lf 909831590682116158) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 891817185730150462) (lf 155659)) (node (lf 125906229502117) (lf 8634103132980131954716) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106338197510) (lf 131955623329876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962059) (lf 1130514569895690302) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000833945388945089052676) (lf 810733703893778460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 8043681235024925491252) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 1103489669972656136) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7010501413119470108680) (lf 2023635) (lf 2023635))) (node (node (lf 46731190542357) (lf 15301640199) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680279) (lf 8486457137089800208438) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287332377) (lf 1103473178237517846) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 891813890684928012) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305586188) (lf 123155503644696) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 8633995070778330677320) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 1130507971080994852) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 999903577189629984) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3457387) (lf 108857557385286) (lf 1597603)) (node (lf 12416508069) (lf 7527091331768779194412) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 125359358771296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 134703462613062) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 1008905281637974068) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 8412670159695316156468) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843434569) (lf 1130485979237498892) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007253) (lf 909828288926007304) (lf 2007253) (lf 2007253))) (node (node (lf 12282159251) (lf 8412417942723020161048) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 9150666024534118629430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 137999044313114) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 5905842196) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 8412526031313100505116) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 9150620998433449492552) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 138001058676774) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 7305703377987562766374) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 1515657) (lf 9150539918246993887276) (lf 1515657) (lf 1515657)) (node (lf 99740291233317385855918090) (lf 131956697071716) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317913796782) (lf 138003608223832) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695903) (lf 12885426187) (lf 1695903) (lf 1695903)) (node (lf 16174817457) (lf 9150593965840568942644) (lf 16174817457) (lf 16174817457)) (node (lf 14295916691) (lf 134699570298892) (lf 14295916691) (lf 14295916691)) (node (lf 17249018103) (lf 909801897425715208) (lf 17249018103) (lf 17249018103))) (node (node (lf 101165338640520) (lf 8264961083723387158552) (lf 101165338640520) (lf 101165338640520)) (node (lf 136901614280857) (lf 8486511182484352008250) (lf 136901614280857) (lf 136901614280857)) (node (lf 1576312652513787934) (lf 137999044771866) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3277083) (lf 101165136805910) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919820312) (lf 8412580074508629049372) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 55530505183301) (lf 9150593979034708475980) (lf 55530505183301) (lf 55530505183301)) (node (lf 15503777959) (lf 138001058758704) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 91265371340838) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 83571943604235) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 7527091336166825705524) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1130480481410842632) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 6051225685288554807304) (lf 958563) (lf 958563))) (node (node (lf 11879456905) (lf 14228185172) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 102266795671606) (lf 12282388627) (lf 12282388627)) (node (lf 134154714497220) (lf 134702925594644) (lf 134154714497220) (lf 134154714497220)) (node (lf 17248952545) (lf 909804095509004300) (lf 17248952545) (lf 17248952545))) (node (node (lf 120407194820755) (lf 8265060162915189489688) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356244535) (lf 8265123235300205346880) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457250336) (lf 134703730999328) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 7305793443383040573466) (lf 3227943) (lf 3227943))) (node (node (lf 55528894341157) (lf 8265096193911231774748) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 8412724220483030745172) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712081637) (lf 134703329247300) (lf 16712081637) (lf 16712081637)) (node (lf 3424597) (lf 1071961177267748926) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 999903577189777470) (lf 548883)) (node (lf 1368103) (lf 126454307012636) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 9150593986731289870426) (lf 15503794375) (lf 15503794375)) (node (lf 9224444023324234498250) (lf 138001460691006) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112710479126669) (lf 1026906486007955484) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 8855337974269622157364) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1130514566271811592) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 7305658325498614562824) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 15435874315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512784544503578662) (lf 119858981978166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 138001058545686) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 82465519747092) (lf 3260681) (lf 3260681))) (node (node (lf 1286284) (lf 9150638986443679940632) (lf 1286284) (lf 1286284)) (node (lf 175926222913568) (lf 8412670170690432434248) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 1103492970386636836) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 999906875724562464) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 1450151) (lf 9150422824656682041388) (lf 1450151) (lf 1450151)) (node (lf 13490512069) (lf 9150639026026098540640) (lf 13490512069) (lf 13490512069)) (node (lf 62129856897103) (lf 1130525565549002822) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 385055) (lf 864791188308672523) (lf 385055) (lf 385055)) (node (lf 11216124835161333661712) (lf 9150539922645040398388) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62128917192781) (lf 137998104789004) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147447) (lf 7231979435594699227144) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 7379472332187444281368) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 8633941019886220738618) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245001371) (lf 1103478676064174106) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 12348686356) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 9150395794262824747036) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 9150666034429723279432) (lf 13624713411) (lf 13624713411)) (node (lf 65428391780423) (lf 1130511269750145062) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506497) (lf 909828290939273254) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 12550774947) (lf 8634085127377715462188) (lf 12550774947) (lf 12550774947)) (node (lf 120410282221763) (lf 136354877866086) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 630578720528236552) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 1117002667811340360) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 9150611980239078457396) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1130534357749841932) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 1071931485487562760) (lf 2056411) (lf 2056411))) (node (node (lf 50029725442067) (lf 7379562404179991855128) (lf 50029725442067) (lf 50029725442067)) (node (lf 9150449853405433594008) (lf 126456320278586) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123710025195679) (lf 134701180551200) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 891795194960723990) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 7822320292945868685340) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 8855464088253328293964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 1130512369932877872) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 7305766433879904206896) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490004101) (lf 123154362793995) (lf 13490004101) (lf 13490004101)) (node (lf 1351106279510409228) (lf 8633895980591412068404) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 1130488177992351752) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 693629114774667272) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 14630469643) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 105565330604086) (lf 1482805) (lf 1482805)) (node (lf 16577716423) (lf 138001997414420) (lf 16577716423) (lf 16577716423)) (node (lf 3162371) (lf 1071933684510261260) (lf 3162371) (lf 3162371))) (node (node (lf 981871590655615122) (lf 8412670144302153367576) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 96111964126363120197550110) (lf 8855446067257749012544) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17181712606) (lf 16442392608) (lf 17181712606) (lf 17181712606)) (node (lf 3375405) (lf 891802890870751264) (lf 3375405) (lf 3375405))) (node (node (lf 10773348927598900822020) (lf 9150539909450900865052) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 123159530176596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876169) (lf 138002266783818) (lf 1876169) (lf 1876169)) (node (lf 3178841) (lf 108863999836230) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 891820483728162884) (lf 1204357)) (node (lf 10847144912192639614982) (lf 131951865233436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 126458467762266) (lf 1646665) (lf 1646665)) (node (lf 15906726061) (lf 134703328395332) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552835717) (lf 1008900880973791243) (lf 112711552835717) (lf 112711552835717)) (node (lf 1958063) (lf 8043699249423435006004) (lf 1958063) (lf 1958063)) (node (lf 13893198023) (lf 137997836812296) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056518695862450) (lf 7010555456314998652936) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84022336846697872777953286) (lf 1117024658043895920) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 9150593966940080570422) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210304249880) (lf 137998776270870) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195149) (lf 855768595756695572) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 136349643374616) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272048) (lf 116561655005256) (lf 106115624272048) (lf 106115624272048)) (node (lf 55531981545509) (lf 134701180977188) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391803) (lf 828753601907441700) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 11879620745) (lf 8265042159511796252716) (lf 11879620745) (lf 11879620745)) (node (lf 110514207752328) (lf 136354475212896) (lf 110514207752328) (lf 110514207752328)) (node (lf 110620845065368920025317422) (lf 138002265997386) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187975) (lf 12214255627) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 8486484157588052852788) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553901283135817486237712) (lf 1130500272888872972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023655) (lf 8191210127429340741640) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346057) (lf 7379508360984463310872) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 7822338323837052616762) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967331803290) (lf 1103489671180615706) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162391) (lf 7305604289999667413014) (lf 3162391) (lf 3162391))) (node (node (lf 35736342732825) (lf 8043600157037493141532) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235342531) (lf 8486457149184428113996) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 134701315129382) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195205) (lf 1071957877524906022) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 15772115119) (lf 125355869110316) (lf 15772115119) (lf 15772115119)) (node (lf 981897982156300482) (lf 136355548954736) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 202317723713584) (lf 6051207670890045292552) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214731785) (lf 1053954470104891403) (lf 2214731785) (lf 2214731785)) (node (lf 3557187603) (lf 128654940913716) (lf 3557187603) (lf 3557187603)) (node (lf 48933972369429) (lf 16844587028) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056429) (lf 76967961591820) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 105563317338136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629402) (lf 7822320312737077985344) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070879) (lf 138000520839200) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 891797393312579610) (lf 3244321) (lf 3244321))) (node (node (lf 6644097059) (lf 9150485866255372320796) (lf 6644097059) (lf 6644097059)) (node (lf 125907571876035) (lf 126457528238156) (lf 125907571876035) (lf 125907571876035)) (node (lf 16711999717) (lf 138000521101360) (lf 16711999717) (lf 16711999717)) (node (lf 3457357) (lf 882802289893998640) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13490135177) (lf 864774695634010119) (lf 13490135177) (lf 13490135177)) (node (lf 15906218125) (lf 8412553066105004310580) (lf 15906218125) (lf 15906218125)) (node (lf 129756131049668) (lf 1130493675550572552) (lf 129756131049668) (lf 129756131049668)) (node (lf 679987) (lf 747672307484590088) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1080987063388209159) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 8633977046484216512566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135254830104774) (lf 16442392596) (lf 135254830104774) (lf 135254830104774)) (node (lf 3252619) (lf 693631314334793740) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 8855473088855513284672) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 134706147213344) (lf 6913040483) (lf 6913040483)) (node (lf 3506477) (lf 891809487940616224) (lf 3506477) (lf 3506477))) (node (node (lf 99517413499043) (lf 119857237147676) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 9150611997831264501844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040009) (lf 16443179096) (lf 2040009) (lf 2040009)) (node (lf 3342681) (lf 122058139484240) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 8781532989073698357310) (lf 286725)) (node (lf 15369347237) (lf 9150593952646429409308) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 9150639019429028773972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 199018987479138) (lf 1130511271360757822) (lf 199018987479138) (lf 199018987479138))) (node (node (lf 1155085) (lf 1116976279532273688) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 105565196386356) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 134702523547656) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 74772159660040) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465171) (lf 15033171979) (lf 29139004465171) (lf 29139004465171)) (node (lf 134152768102564) (lf 112162400469046) (lf 134152768102564) (lf 134152768102564)) (node (lf 1108007568218308758) (lf 134700240994326) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3449251) (lf 7305658327697637818380) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635348) (lf 8634085116382599184408) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144299262110) (lf 131954281152576) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504023779) (lf 134702523777060) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 891817184522125344) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 3359083) (lf 999906875724726340) (lf 1597575)) (node (lf 15503581351) (lf 8633886968994110799916) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 8486529217773582450784) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 1130534361507938372) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828892453707908) (lf 864790088797028363) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62126769446959) (lf 112162266251316) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845519) (lf 76973665845260) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 855785093397463048) (lf 958517) (lf 958517))) (node (node (lf 10268893331) (lf 16643981323) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925158) (lf 125356540198966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 1103512760656707606) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 107756703186964) (lf 3162383) (lf 3162383))) (node (node (lf 4228112407) (lf 8633850931400998748188) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 123158724870216) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 1130500274633703462) (lf 15369789637) (lf 15369789637)) (node (lf 3277119) (lf 891802892078989348) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 112161729380396) (lf 12416589961) (lf 12416589961)) (node (lf 58829979607107) (lf 9150639028225121796196) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411994831) (lf 138003608223824) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433735) (lf 981890277923356679) (lf 1433735) (lf 1433735)) (node (lf 132504104607917) (lf 8486511179185817124916) (lf 132504104607917) (lf 132504104607917)) (node (lf 1745107) (lf 1130512367516958732) (lf 1745107) (lf 1745107)) (node (lf 206716307161204) (lf 7453376393276635529224) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 101715094462601) (lf 98966247473176) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184565) (lf 116560715481146) (lf 136902151184565) (lf 136902151184565)) (node (lf 1576312652513886286) (lf 1130514567479771162) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3162395) (lf 7305703369191469744150) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293649) (lf 8633913981795782049820) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505150531) (lf 119860458373196) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911047) (lf 1103512761730449446) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 7453376409769309945894) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 128655344107682) (lf 131952938975276) (lf 128655344107682) (lf 128655344107682)) (node (lf 1679437) (lf 138002266234954) (lf 1679437) (lf 1679437)) (node (lf 16175194289) (lf 675614716802023432) (lf 16175194289) (lf 16175194289))) (node (node (lf 5436219409) (lf 1053958870097805396) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 8043618185729653817398) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486509076) (lf 138000520839188) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17249018097) (lf 855760899175251980) (lf 17249018097) (lf 17249018097))) (node (node (lf 102814874558611) (lf 9150485864056349065240) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824091) (lf 8265096213702441074752) (lf 12550824091) (lf 12550824091)) (node (lf 53332689952801) (lf 108859503460384) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 855785094605422618) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 8633995046589074866204) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 136353133035596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974503) (lf 1130534360165761072) (lf 1974503) (lf 1974503)) (node (lf 3260753) (lf 104465953325118) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 8781541996272953114686) (lf 286731)) (node (lf 125905692565637) (lf 9150611967044938924060) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512067) (lf 136353669906516) (lf 13490512067) (lf 13490512067)) (node (lf 16040943843) (lf 134702925742142) (lf 16040943843) (lf 16040943843))) (node (node (lf 81000834017446539126980612) (lf 810733698323546123) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 8265042163909842763828) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 1103490769484300296) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7305649318299359805448) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 15301640203) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 8634031089679745056822) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 1130494776001740822) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 101164465651724) (lf 3178761) (lf 3178761))) (node (node (lf 1286298) (lf 9150611964845915668504) (lf 1286298) (lf 1286298)) (node (lf 35738356162593) (lf 9150503904843137646664) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 1103489671851704356) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 891820483057057824) (lf 3424565) (lf 3424565)))) (node (node (node (lf 873787397950718084) (lf 3506539) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368229) (lf 7822239236948668891180) (lf 1368229) (lf 1368229)) (node (lf 48933166948361) (lf 8634112177562782056544) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929895) (lf 138001997496390) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 253963) (lf 1080962874132037643) (lf 253963) (lf 253963)) (node (lf 11216124826914795126800) (lf 8486457135990288580660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192783) (lf 1103466580496564236) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 101164197216264) (lf 2007221) (lf 2007221))) (node (node (lf 6715326495144419672198) (lf 8855139800492854706200) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 1103472078994309146) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 122052099178516) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 8486313007608072929308) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 126457259802696) (lf 5570617411) (lf 5570617411)) (node (lf 9003074083391570215076) (lf 1103486373450989606) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 855785095410728998) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 828759099600830600) (lf 116559775957036) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385788735498) (lf 136354743648356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 138004682096728) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695919) (lf 954873081225707592) (lf 1695919) (lf 1695919)) (node (lf 16174686353) (lf 123157382692916) (lf 16174686353) (lf 16174686353)) (node (lf 1794259) (lf 137998105182220) (lf 1794259) (lf 1794259)) (node (lf 17249018041) (lf 8191264170624869285896) (lf 17249018041) (lf 17249018041))) (node (node (lf 101165338640520) (lf 100065759117336) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526425) (lf 123157785346106) (lf 12953526425) (lf 12953526425)) (node (lf 1576312102422429726) (lf 1103503964831989786) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3326235) (lf 7305793441184017317910) (lf 3326235) (lf 3326235))) (node (node (lf 87046201075363972919820304) (lf 8855301932278463594524) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 123158993305676) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 1130507971886301232) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 101166881570864) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205143286557491204) (lf 100064618266635) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 164929965760548) (lf 7822239241346715402292) (lf 164929965760548) (lf 164929965760548)) (node (lf 44535388872717) (lf 134699301371912) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 6125012661583527231496) (lf 958547) (lf 958547))) (node (node (lf 96766755176584) (lf 14227767307) (lf 96766755176584) (lf 96766755176584)) (node (lf 12550824099) (lf 7379562420672666271798) (lf 12550824099) (lf 12550824099)) (node (lf 16376307908) (lf 138001460477972) (lf 16376307908) (lf 16376307908)) (node (lf 17248952513) (lf 76971182817292) (lf 17248952513) (lf 17248952513))) (node (node (lf 120409073901723) (lf 8855355973274968883224) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244527) (lf 9150566950839874437184) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401054597152) (lf 138002265882656) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260711) (lf 7453376403172240179226) (lf 3260711) (lf 3260711))) (node (node (lf 10773132750418740527108) (lf 8412670146501176623132) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 8486511196778003169364) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175112393) (lf 134703463465030) (lf 16175112393) (lf 16175112393)) (node (lf 3473749) (lf 891820490707484740) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 1071961172301447230) (lf 548899)) (node (lf 56628540203047) (lf 9150638988642703196188) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893165251) (lf 123159932829786) (lf 13893165251) (lf 13893165251)) (node (lf 16175177963) (lf 1130525565012131902) (lf 16175177963) (lf 16175177963))) (node (node (lf 112711552868493) (lf 1053928083772227612) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 9150485879449511854132) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 134699301863432) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 747672310303211528) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 1080992560946429963) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578646) (lf 8412724203990356328502) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287234073) (lf 1130507970141470742) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 101165136265236) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 128653061865496) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 8634031099575349706824) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442787) (lf 1130514568150859812) (lf 15772442787) (lf 15772442787)) (node (lf 3408183) (lf 108857020432416) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 9150449846254446313516) (lf 12416508041) (lf 12416508041)) (node (lf 110514274869385) (lf 128657893703776) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897071) (lf 1130534361642156102) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647199) (lf 900819990092513334) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 116560312827956) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 1130493675819008012) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 7305766411889671651336) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346069) (lf 7822194189957278826520) (lf 48929945346069) (lf 48929945346069)) (node (lf 136901614297269) (lf 105565599039546) (lf 136901614297269) (lf 136901614297269)) (node (lf 120410684874907) (lf 1130500273828397082) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 111056043720724) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 98966515908636) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 131954818023496) (lf 14161584323) (lf 14161584323)) (node (lf 65428391780391) (lf 1103490771497566246) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522881) (lf 101166210482214) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (node (lf 15772000419) (lf 123156845821996) (lf 15772000419) (lf 15772000419)) (node (lf 129206375243971) (lf 9150666053121420951658) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974385) (lf 882780298318872584) (lf 1974385) (lf 1974385))) (node (node (lf 2214731789) (lf 13422878792) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 137998775795732) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 8781650052977196253192) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 7822284261949826400280) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 128655343566906) (lf 1531963) (lf 1531963)) (node (lf 15101321423) (lf 137999715434528) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 891795195497594902) (lf 3522845) (lf 3522845))) (node (node (lf 2617548835) (lf 8265042150715703230492) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 9150611993433217990732) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143297191) (lf 1103492971191943216) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 855780692129726512) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10268844169) (lf 1105931) (lf 10268844169) (lf 10268844169)) (node (lf 11879686309) (lf 100067638165556) (lf 11879686309) (lf 11879686309)) (node (lf 112713566560397) (lf 134699301470216) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 693629115311538184) (lf 974899) (lf 974899))) (node (node (lf 5570207763) (lf 1026943867054456839) (lf 5570207763) (lf 5570207763)) (node (lf 29140480991253) (lf 7822320307239519846454) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966907031) (lf 138002265882644) (lf 14966907031) (lf 14966907031)) (node (lf 3187075) (lf 7305586270103599759372) (lf 3187075) (lf 3187075))) (node (node (lf 981886983952629915) (lf 8486457120597125791768) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11732412989545260630046) (lf 123158187999296) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17181712606) (lf 16845045792) (lf 17181712606) (lf 17181712606)) (node (lf 3391789) (lf 101166210138144) (lf 3391789) (lf 3391789))) (node (node (lf 10773348927599370608644) (lf 116558702215196) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7822338331541218279556) (lf 8486529211176512684116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712081609) (lf 12348989520) (lf 16712081609) (lf 16712081609)) (node (lf 3211609) (lf 108863999901766) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 891820484265033796) (lf 1335429)) (node (lf 10847144912193109417990) (lf 136349911810076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 9150639022727563657306) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177957) (lf 134703328460868) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552966797) (lf 1053936877918584843) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8265060178308352278580) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 1103503963624030216) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 7231916385199915925512) (lf 2007157) (lf 2007157))) (node (node (lf 10256524826167014998022) (lf 16107233392) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900403601361141784) (lf 134700241453078) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3244301) (lf 84668301131796) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 6641602571436743295004) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231119024) (lf 9150566955237920948296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1603345245797105732) (lf 1103503965503078436) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3440955) (lf 7305658340891777351716) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 1450149) (lf 8633977040986658373676) (lf 1450149) (lf 1450149)) (node (lf 1663051) (lf 8634112179761805312100) (lf 1663051) (lf 1663051)) (node (lf 13503521126143398363182) (lf 1130525565817438282) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302673) (lf 1080966172666970123) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 8634058110177997701172) (lf 12953460909) (lf 12953460909)) (node (lf 101553901350691461298487312) (lf 138001058463756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781943) (lf 8781505937789120135176) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 8412526029114077249560) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 112162668904506) (lf 16711622839) (lf 16711622839)) (node (lf 1126020317460381850) (lf 1130511268944838682) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227927) (lf 101165136347158) (lf 3227927) (lf 3227927))) (node (node (lf 53328528777241) (lf 8633895967397272535068) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 8634031101774372962380) (lf 14161633475) (lf 14161633475)) (node (lf 16040911075) (lf 137999850012710) (lf 16040911075) (lf 16040911075)) (node (lf 3227973) (lf 7231979452087373643814) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (node (lf 15772115107) (lf 126455380754476) (lf 15772115107) (lf 15772115107)) (node (lf 1053955576194228418) (lf 137998776573974) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1657386792661942320) (lf 828744803935240200) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473609) (lf 13690830859) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 9150666023434607001652) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 134701180551188) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105589) (lf 738667307118788620) (lf 2105589) (lf 2105589))) (node (node (lf 85232590831888008332066826) (lf 7527172385566955733016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 172627285393434) (lf 109964048269376) (lf 172627285393434) (lf 172627285393434)) (node (lf 1008928926708908190) (lf 16443179040) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 84668301180954) (lf 3277089) (lf 3277089))) (node (node (lf 1351843) (lf 109961632350236) (lf 1351843) (lf 1351843)) (node (lf 117111747289283) (lf 9150639015030982262860) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023753) (lf 134701986283568) (lf 15504023753) (lf 15504023753)) (node (lf 3490125) (lf 891809488611885104) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7379382255801213173892) (lf 900803497418096664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 8633913994989921583156) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713499443340) (lf 1103473177297993736) (lf 112713499443340) (lf 112713499443340)) (node (lf 13651122103079349665842) (lf 101164196823048) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14161207443) (lf 1080987063388209163) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461588500) (lf 9150485880549023481910) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122059885166742) (lf 134705073340436) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293443) (lf 855760899175350284) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236565) (lf 9150566928849641881624) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 126456722931776) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 138004682096672) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 104465953177632) (lf 3522861) (lf 3522861))) (node (node (lf 125905692565667) (lf 8412724189696705167388) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 125358553464916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1117024664420122824) (lf 134705074077790) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3359067) (lf 130854232637520) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 7453376422963449479230) (lf 548869)) (node (lf 12148056197) (lf 123155772080156) (lf 12148056197) (lf 12148056197)) (node (lf 12027736542807803314182) (lf 128657088397396) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 199018987479114) (lf 1103490773108179006) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 42334217805837) (lf 10201653272) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 7527172400960118521908) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 138001058430984) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 74772696530952) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122323) (lf 1053967664244621323) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 8265096208204882935862) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 137998775877654) (lf 53332287332425) (lf 53332287332425)) (node (lf 3482023) (lf 7305703363693911605260) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888305635340) (lf 8855446045267516456984) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144030826654) (lf 136352327729216) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772459235) (lf 138001058660388) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 104458973855776) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3391851) (lf 1071964470836396100) (lf 1335443)) (node (lf 15503646887) (lf 9150395803058917769260) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964745) (lf 8634103170363527299168) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 1103492972668338246) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 900818890580885556) (lf 253969) (lf 253969)) (node (lf 35737416605713) (lf 8043735278220454035508) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071978770998051014) (lf 134699569807372) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2040053) (lf 882806691161735176) (lf 2040053) (lf 2040053))) (node (node (lf 10671562903) (lf 7822122132363240767512) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925142) (lf 126456051843126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1130534358420930582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 108856349032468) (lf 3211535) (lf 3211535))) (node (node (lf 6375596055) (lf 9150359765465805717532) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 9150611991234194735176) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 101166210785318) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309887) (lf 828759099599880230) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 1515697) (lf 8265096202707324796972) (lf 1515697) (lf 1515697)) (node (lf 99739700883462732043010058) (lf 128658162139236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994799) (lf 138004682096720) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695879) (lf 1080969472745799744) (lf 1695879) (lf 1695879)) (node (lf 132503030833297) (lf 8634085131775761973300) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 1103492968776024076) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 891787498379329544) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10268885128) (lf 7527091320773662916632) (lf 10268885128) (lf 10268885128)) (node (lf 12416622745) (lf 8634058113476532584506) (lf 12416622745) (lf 12416622745)) (node (lf 12913153249393756454942) (lf 134700509823002) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 891813891356016662) (lf 3195163) (lf 3195163))) (node (node (lf 87045020344130017658339344) (lf 9150422815860589019164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042021443) (lf 8412724216084984234060) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911015) (lf 1130534359494672422) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 891803991053746214) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9739988966106397196292) (lf 3539325) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128655344124066) (lf 136350985551916) (lf 128655344124066) (lf 128655344124066)) (node (lf 44535388921925) (lf 138003608412254) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248952497) (lf 8191029983444245594120) (lf 17248952497) (lf 17248952497))) (node (node (lf 9731940489) (lf 1053958868151468043) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 8633913996089433210934) (lf 12550856883) (lf 12550856883)) (node (lf 134154714497220) (lf 16443179028) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018081) (lf 882782497342128140) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407060603027) (lf 109961363914776) (lf 120407060603027) (lf 120407060603027)) (node (lf 1126004372998078618) (lf 9150539929242110165056) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332287299617) (lf 134703462531104) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 891813891624452122) (lf 3162407) (lf 3162407))) (node (node (lf 29140078338083) (lf 8855355975473992138780) (lf 29140078338083) (lf 29140078338083)) (node (lf 112713432342661) (lf 8634058127770183745620) (lf 112713432342661) (lf 112713432342661)) (node (lf 2040039) (lf 134702926594110) (lf 2040039) (lf 2040039)) (node (lf 3342673) (lf 104465953390654) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3342687) (lf 909831584239665214) (lf 548875)) (node (lf 125906229436549) (lf 125354795368476) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893181639) (lf 8412724223781565628506) (lf 13893181639) (lf 13893181639)) (node (lf 16040943819) (lf 138001460625470) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136398098442) (lf 864776894657298443) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450159) (lf 8412616116499787612212) (lf 1450159) (lf 1450159)) (node (lf 5302214727) (lf 1130512367248523272) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 738665111585325064) (lf 2056419) (lf 2056419))) (node (node (lf 46732801187861) (lf 1117019160485757030) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161703) (lf 9150539923744552026166) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972287513) (lf 1130500273559961622) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 855760900920426508) (lf 3211529) (lf 3211529))) (node (node (lf 10537353356) (lf 125354526933016) (lf 10537353356) (lf 10537353356)) (node (lf 175926223028272) (lf 112163608428616) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1103490771363348516) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 107757508788256) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3539307) (lf 1089541) (lf 1089541)) (node (lf 12416589991) (lf 8633895976193365557292) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852041) (lf 9150621011627589025888) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929871) (lf 134703462678598) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385035) (lf 12080701492) (lf 385035) (lf 385035)) (node (lf 91882494649641645491191824) (lf 8634031088580233429044) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750395977) (lf 1130488178260787212) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 101164197281800) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 9150287705672744402968) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 136351656640566) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558295504352788506) (lf 1130493676758532122) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 101166210138132) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 8633886960198017777692) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 9150639012831959007304) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 1130507971215212582) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 882806693175001126) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 12550791341) (lf 119858310889516) (lf 12550791341) (lf 12550791341)) (node (lf 113813212455107) (lf 128658296356966) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317913600174) (lf 1130534363252768862) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 927837191354318982) (lf 1008916274136809479) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132504104607889) (lf 8486529193584326639668) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728707) (lf 134699570364428) (lf 1728707) (lf 1728707)) (node (lf 1153058410315284664) (lf 74772696924168) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12349284488) (lf 9150422813661565763608) (lf 12349284488) (lf 12349284488)) (node (lf 16711688377) (lf 9150611983537613340730) (lf 16711688377) (lf 16711688377)) (node (lf 15101321435) (lf 1130525562596212762) (lf 15101321435) (lf 15101321435)) (node (lf 3375389) (lf 882787995705966614) (lf 3375389) (lf 3375389))) (node (node (lf 87046201075363972919787536) (lf 9150449837458353291292) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042086981) (lf 8486529206778466173004) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 1103489672657010736) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424585) (lf 101166881636400) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9740205143287027277830) (lf 105562176487435) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 164929965760524) (lf 8043600170231632674868) (lf 164929965760524) (lf 164929965760524)) (node (lf 1495239061920104516) (lf 1130485978969063432) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958515) (lf 7010456377123196321800) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 1008926169741606923) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 7527136373262611120182) (lf 12550824083) (lf 12550824083)) (node (lf 14967005383) (lf 108859503460372) (lf 14967005383) (lf 14967005383)) (node (lf 17248821441) (lf 76971719688204) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073868947) (lf 112160387203096) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356211759) (lf 119859653066816) (lf 35738356211759) (lf 35738356211759)) (node (lf 17181712606) (lf 16442327072) (lf 17181712606) (lf 17181712606)) (node (lf 3309863) (lf 891797393983979546) (lf 3309863) (lf 3309863))) (node (node (lf 10773348927599370608674) (lf 8634031075386093895708) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125907840311429) (lf 8634085149367948017748) (lf 125907840311429) (lf 125907840311429)) (node (lf 1974501) (lf 138001998348358) (lf 1974501) (lf 1974501)) (node (lf 3490133) (lf 107764488208452) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 999903577189843006) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 128653330300956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503777987) (lf 9150612001129799385178) (lf 15503777987) (lf 15503777987)) (node (lf 15906726117) (lf 1130534361105285182) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293049477) (lf 10469212171) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433767) (lf 109963242962996) (lf 1433767) (lf 1433767)) (node (lf 7449731143) (lf 137997836746760) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 747672310840082440) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 15704580202) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512780695877238806) (lf 8486511180285328752694) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769369) (lf 1130512368188047382) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 882787994900283412) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 9150666008041444212760) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 8855392028460266979400) (lf 141300197744817) (lf 141300197744817)) (node (lf 8634112179769926238370) (lf 134701180911652) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424567) (lf 108857557303328) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 1515687) (lf 105564659515436) (lf 1515687) (lf 1515687)) (node (lf 13490512009) (lf 9150666047623862812768) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833871) (lf 134703731048522) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 8265123228703135580212) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750363153) (lf 1103473177566429196) (lf 53331750363153) (lf 53331750363153)) (node (lf 2040055) (lf 855758701360300040) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768329) (lf 9150359763266782461976) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526455) (lf 7822320309438543102010) (lf 12953526455) (lf 12953526455)) (node (lf 1126021967331868874) (lf 138001058578458) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277077) (lf 5906235412) (lf 3277077) (lf 3277077))) (node (node (lf 35736342749213) (lf 7527091322972686172188) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235326147) (lf 136352864600136) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1130512369261789222) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 101166210547750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 15772115117) (lf 8634103141776224976940) (lf 15772115117) (lf 15772115117)) (node (lf 129207314784459) (lf 131957099724906) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856716849) (lf 891787497707831304) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473613) (lf 13422362635) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 126455917625396) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 137999044263956) (lf 1744981) (lf 1744981)) (node (lf 3113076) (lf 675616911396077580) (lf 3113076) (lf 3113076))) (node (node (lf 50029859659795) (lf 8855301930079440338968) (lf 50029859659795) (lf 50029859659795)) (node (lf 34638576115739) (lf 131953878499386) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321375) (lf 134701314785312) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 82469278318614) (lf 3178785) (lf 3178785))) (node (node (lf 3422855203) (lf 8412616103305648078876) (lf 3422855203) (lf 3422855203)) (node (lf 112713432342723) (lf 125358016593996) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870067985174806694) (lf 1130514568956166192) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 7305793455477668479024) (lf 3342667) (lf 3342667)))) (node (node (node (lf 110511187435657) (lf 702645113813434392) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686285) (lf 7527109350565335220276) (lf 11879686285) (lf 11879686285)) (node (lf 130305886871693) (lf 137997836353544) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 8191047997842755108872) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1026943867054456843) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703204) (lf 8043681236124437119030) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16577716375) (lf 16442327060) (lf 16577716375) (lf 16577716375)) (node (lf 3195139) (lf 7010456379322219577356) (lf 3195139) (lf 3195139))) (node (node (lf 981886983818403986) (lf 8855392002071987912728) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115691405495) (lf 9150611986836148224064) (lf 106115691405495) (lf 106115691405495)) (node (lf 2097377) (lf 134705073340448) (lf 2097377) (lf 2097377)) (node (lf 3440941) (lf 891803990382395424) (lf 3440941) (lf 3440941))) (node (node (lf 11611185315) (lf 8412697168098940895260) (lf 11611185315) (lf 11611185315)) (node (lf 8412634141899923931268) (lf 8634103163766457532500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040049) (lf 16443179088) (lf 2040049) (lf 2040049)) (node (lf 3227993) (lf 111063023091786) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 8191246189211708604484) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 7084360466799689891884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 128657491050586) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177933) (lf 138001863344196) (lf 16175177933) (lf 16175177933))) (node (node (lf 774704907479523460) (lf 1080958476085461003) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452263) (lf 8633995059783214399540) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 1130525561388253192) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 7305703361494888349704) (lf 991349) (lf 991349))) (node (node (lf 10256632912558071889926) (lf 16107044875) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841239) (lf 8486529194683838267446) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449987383320) (lf 137998776336406) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260685) (lf 96760244731924) (lf 3260685) (lf 3260685))) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 140750441922744) (lf 119860189937736) (lf 140750441922744) (lf 140750441922744)) (node (lf 1603345245797105700) (lf 1130525563267301412) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3473723) (lf 101166076264484) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 12416491657) (lf 109962706092076) (lf 12416491657) (lf 12416491657)) (node (lf 50032947060803) (lf 8855473108646722584676) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 1130534361910591562) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 12482723851) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 9150566944242804670516) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461298454544) (lf 1130507969470382092) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023607) (lf 7305793433487435923464) (lf 2023607) (lf 2023607))) (node (node (lf 48930482233365) (lf 8486313005409049673752) (lf 48930482233365) (lf 48930482233365)) (node (lf 136901614297241) (lf 8265096210403906191418) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 1103490770692259866) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 891795194289324054) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293661) (lf 100066027552796) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 9150539935839179931724) (lf 15235375299) (lf 15235375299)) (node (lf 15504007367) (lf 137999850078246) (lf 15504007367) (lf 15504007367)) (node (lf 3260741) (lf 7305766428382346068006) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 102266259734690) (lf 9150638997438796218412) (lf 102266259734690) (lf 102266259734690)) (node (lf 1053962173398221003) (lf 137999850315814) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 202317723467824) (lf 7231799291609604079624) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 5435957257) (lf 1008922873824018516) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 131953475846196) (lf 12282405043) (lf 12282405043)) (node (lf 12544308436063486623812) (lf 134701314785300) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105581) (lf 747674506507747340) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897410068490) (lf 7822320290746845429784) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325107) (lf 7822338327135587500096) (lf 12819325107) (lf 12819325107)) (node (lf 1843297) (lf 16845832224) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 828753601236353050) (lf 3326241) (lf 3326241))) (node (node (lf 1368227) (lf 7822338307344378200092) (lf 1368227) (lf 1368227)) (node (lf 125907840311491) (lf 128656551526476) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892581) (lf 138000521166896) (lf 1892581) (lf 1892581)) (node (lf 3178833) (lf 891809489148756016) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106507) (lf 954846692946640920) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 8265006135112823734324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129756131049612) (lf 1130494775062216712) (lf 129756131049612) (lf 129756131049612)) (node (lf 2023669) (lf 855758700152094728) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 1117015860944044039) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 109963377180726) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135254830104726) (lf 134706147213332) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 891789696731185164) (lf 3318163) (lf 3318163))) (node (node (lf 18143888236557) (lf 119856968712216) (lf 18143888236557) (lf 18143888236557)) (node (lf 7084410014100092207262) (lf 9150639008433912496192) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6778806339) (lf 1103473179177041956) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 108863999754272) (lf 3178801) (lf 3178801))) (node (node (lf 125906229436579) (lf 8486511165991677591580) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 8634112170965712289876) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 138003608961118) (lf 1925227) (lf 1925227)) (node (lf 3440987) (lf 7305793463174249873470) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p31470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b54368829904c6099c01381f721ea3604698819f2286356488e824b18fd443688f910ca2e736e42db8e28a2e3216438d50d1a1a20ab28b7c6d30da234c46a285b7210a3502825c67d0dae412c421516d9c5a13d4722516ba0ea167a8b4c62d183d459e025809ea21b44340d886d90daa092c14c90bea25344a43b55165832e05fc05c808b22c71c9442b8718a2b30134051510d8daa1b4414c826322b244328b0c0d704d60ab24d6c045013d268e4d189ad03d628228afc6d516a51bd601886ff00d6086438680150dea1f0c202515d8926125c71451258f9a1c0605c87010e5d1bfe3b3876f0dea1bfc38687cb2249456e39480b8a2b306c436a86d10532098c1c48279063609328abc0b90e4a1ca437a86fb0e1a1f1c892d12500d5455642387c6a2a7157427d51518ede20343e5514f80b2016c6db514d8432452e0e98266a2931a4434384faa28f038c6ad514581b6356a8a1c6d90daa1a4c3438329221f0e8c1c04dcba1b244f488f8da50516443c0ca81b1035a34d40408dcaa21f1b6436a8299221d44e601382669b97372c120824b2271450602c86d50da2085c0e9913f8532099a89ec6d30da2124c24b913b9bae42146e951399ab6360c641911d1a1d44de8428e32a26b35048428d44a267019c001811aa2630224155912f8e3621643c0512ba25602e2893d127017144b6423873ca2571cf4894c8470e51449e395907f02351e1e37f8786a24b001c202512381ca037464b512190ae1cea88fc29d218543ee02b90faa23b015c01a80db026e446603390cd81724334386474b90661d2a861c6d50da2430a86cc6d50da2380c14e90c383be099a701d0d91c06436c86182771bc9430e88c8da31b8e075486d82690daa1b4414c8267004e43d46a880812186446c0708d7ca1871b5414c86d104ce008c8618485218e033c0da8e4ea2370a0c02c86d50172434c394838b0df60e043b58307042d4466701827921b543ae8758766a22f067c08d51158556420410b511390ae1d9a888c6d90daa443e1c48385066e0e8a86bc8590e8d380e66990db221a35f406a90d7052601fc13486d50da61b4413a82671b46009c015803b21ea35440bf80890e321bd43a28e03070a032c0da81b108c6393c6938e3f01ee149c0ae4e03a1b6380c886c6db0daa1b4413f82992211430e86d86db0daa1b4405e80bf070a0b0c861910b84fe44260ee8266a187436c36a80bd017e0e141618de50716430c06082690db21b4c368809501ce117c7238d7d0746328c71f90d7063201540418dc70506432a883c8570f85441605c87472207216439351018eae072287fd0cd0ead43f636a86d302e943ee07b90f981721ca487bc6fb0e7a047287ac1ad217543ce10b90f18e7e20cc3b650ef8236019c876c73b21d7215c38650e98eb2439e42c87329c070e5470150db8daa1b4486d50e58dfe1dba871c57d0c061c2e3858824904f217c41350e181c6071a86fc76f01721bfc39650dd8daa1b4c86a50db8532098a86ccd7d21af065436a86d3032e06646a88d2721ab03e40bc50d38556434605c90cf8efe433642b8724a1971b4c36880e505561dfc37a87250172121c24490c4a19308f41d150c78da61b4424a8491218b38d48428e3ea1871b54860c0bd017e0e2241ec65b0e0f1c1c41e50bf87460e1285ec209210542ee36a86d302f142e634886870832128427f43838d221a1c2804381870603241c044e78daa1b44150865301960e121f1c6ab07c6139a384c8110ad11b1e27087ef0d8e1c2442950b782520ca285ac6b10d85414642587038e0621748285097a12e1e62859c84b0f17217c3c550ad8d5a0b7c180456b8dae15ac856885c8e171c2c42dc85b0dad204685188108f571c2c3d550a98d4e42a2858c4c30a5942be38587ab07211e4e43487928fd71a9c170834b06011c163f5870510c3218436b50ad90be2042855c6ab21531314274507385f21e3636b90730f19429e0df8391214b1eb4851c70310ba1b5a850c69f0d89427e42787ea8ffb1ff4434874ea13b200c40a87a0a13721a43fe50998ffa425e4348848a12b1b541b382ed04c10b3e427878c85770b3c15d80cea127198437140938126063a848c29904bd423e14b8260a11b006c01483f4a1170d9c0ee908985320982843c4f509de040a82fc3b920bd421624d83b908c5420e356834105fd42063b388570efd41fe419873ea0fb10642df85c90d3541ee17082fea0f3031c01650778d42168c83ac6d7103241ce427886089fb1aec27e806309361062838c49d08c541be25280cea0db1a2434a84fea0d7121c25e480790ae201a834c6d10daa2d52833c4b920cb1f0c831c8570fbd418614a8650a0bf126c22d45038a061a2c27e505d8db215da82dcc930a4e327a82cc6ef0dc5415626784d10d321a0c82a82fea0af1b5c1c7885d10be1eb282ac20f03fe00b281ac8610e0a1e3442e8703109640d2829c6b30a2e1b1a828c69f0dad413e220852b209b1b5c3fe904b90d2216a824c1df04bd411e34f86c50b3e4116425881790be205a136c26d20871b5c3bc883f10c54106220852ea07f04040c6503d820205ca81dc69f0d661b1a81cc4c9099600b281bc69f206b1b1c33a82f68c5f18bc31880b8a0670aa432f503185ba0dac1ac502f83be0a5c114502d855209b2361c69f0d852f2e25884b51795) (ReplayFast.packedGroup 6 0x482666a81af032a032402a86d10daa481c144920d241235e409b9133101a1dbc907d14b042d44ce02a87150e8244ca906c0c901b6034c8f48cb2a413481c1448cd5032a032c06480550da24824419872b0eda085c10e800d0b5e02e4329920b8932431a904d2070512335486e81ad0d261a1c109832d02a2139c0ca80cb0192015436891ff117646a4160864f165a35f4316862f225344a410e520799aa06b40ca80552332358406d813700ce1c3442b873b024148163328d7ca4071b4c58952019ada42146b451ff8e7e06548fac055026e048266ad1f519a943fe05c90ff039d33560d690dd00aa1b646838d1501b60a2466a83a123e20e3446591fda1ba341c0d68d15071a06bc69191f7032a47ee8d590d299ab43740d78d2323ee06b468a82891a0e036c0ca8055019247e405c872510ae1c3466a8033027a019a8fcc07f23d232aa8fbc6d30da2124424a8d19210a345a8fac1ad00aa0c348cc8d6101b604dc033870d10ae1cec0d68d61026e065402a8ced01e204728f9c491017147c66e6830d1a1d47be36a82932341440e00b80b922061bda884c6d10daa44246c151ed863642ba8edc1dd23b51ef642387bca3d71ea43e651e98da21b5413b8262a3cf0a548f2c6650c9d478e8b180b8a3c31c9c05c5063817212fc8318724a3bf036c6ac51dd81e603c469890dd1a19476e36886d504ea09928e3c133238d47668c581c69a3f35d468f51d780aa034c044806923ab462438e51d381ee046a8e8c6d5035a0a4c1c251cf851e099a8e6c6d10daa470a3cdc85f0f35472e02a80db0332071c08d91c9a25a1d6a8e3c13d1a0d47163f391678f521c8a13ec0e904fa459a3d7c84d0f5d1c0638087e6a387077c14b8266a383203437e46c58d8a217636b884b10be21728dfc69109f546e6419872a9aeb35d4683814318dd35d609d813918ed347e68f8d75026e326a8dbc62b0bad1b1e34f84c30a221b1a857c6d5072a0e023ccd0af0f312136427884ca34f1cb405c50c39a72437468a50bfa1ba34da3f4c85f0fd1245e16b82f889cf1b4c36886d5122e139c85f90dd234e373468a8d61033246e406480cb035e385413390c3005607746d784631b160a0c7058083092246da8dcd1a71ac21b4c36a817902ea009c8dc8192a37b128c28251bb8bca194a8dcd0dd1a2a066436986d10daa46a41338279013a0334140829b1b16117c70b8e0b0106124c8dbd11d1bd246b61258c88a34f437436c91ad234e0e8459951a78d261a1c8d351ad8d261a1c8ba91a7865a088c8615175871646e48344b338da21b5459950bf89ce245c36c83a1217d2cce8dc8b32a17f34ac48b8d3509ce34e4368838d1701139e48b84e7217e34d2273d10f0d261a1c86e91ad035a45d42738328922f245c8d3910f0d261a1c36886d514c20af41c083850362091c1198328a34f41a43498687236e34e48dd82bd2372091c8d351bb8da229828dcc6d123720dac5c051b98da22ca28dbc247236d1eae1c787ab0f3146de86e86d1236e0af453051b78da22e043498687064e41a43688de906d62ca248bc91720d146d632a864aa3670b5c17bc6a505ed245e13491a9122d46c62488495091645ec70551a98da246a28d7c1dd04c946b636a910f234306b41c44917922e09a486d8d38922f09a436c86d10daa0da48d0830706d6245c5c091ab04ca098c01381df01920a3c698839d061a0d340968d02a3571b4413491a98daa09941318027019242ea8d0c369235243748d051a984d21b6436d86d10daa098c147829b1a6a35446a486690cae315a8d3c233064946961208d36a347091c69b5035a06a1b5a8d0c6930d0e1b445948327046e0cb28cec57b208d43760d590dca33300cc676510f85420a4c6e547338e662164387505ba0b631ca85fd19905461b6436a910f233246741518dcb05421a4c34386d90daa0ca40d890bea33f171432951958da246528cec2a309cf372c36c83a30daa0e0411384e6a30712542489182a3371b540d8831b071126b607389aca333464c15086d122ea465e06591958ca6179432751758daa45d28c8c05f036246428c9c2a31b95464618d812ca2fb45f468181971a0d446e14c86d50da2098c133826903a6446a8c7c8470ed54636099811aa3171d6c8c4c8470e2145de02c9176a30f04dc0e351858da61b442498497230736e48428db68df7015c37d518190d21e628bac385066e0e228a1c4271c7544361d984829b97447c6e591752286443486c86d50da246046dc829904c6099c1c2826903a635b40ca81b5035a038471e8d450932020488d518185321b4436990850daa1a4434391830709450e8ba910d223e1b5436986d12302450c68c5181a2ea44346e5911f21b21b5436986d12302450e14c82670056450c231833701960e228c1c1b50a09460636a86d11b720a64131826704d2009c0e991431ada43d419b80e1033235141c48081036a446c24c8e3ca2f71b4c36890851c5945e63688b80a2eb45d486d46fb81721ca437d873d024545d6134917b22f245d486c84930106372c36a86d10532099c01381d321ea45f488d80e101ba45fe1258c76a2fb06640cf8d2aa2f745d486c8493010644346e586d50da20a64131826704d2009c0e98d0721ea03846818197223545e688f910d228545de0198066a2eb436488f8dcb221a34342498083050e)) (q (ReplayFast.packedGroup 6 0x6cc0da8d151a0e18bc689838d048e343a317c21b0366343490c82131a0602040da8d150512341c06d86930d0e0cb40ca80cb0192015436986d10c5e08642d786370ca6343c69385b71a2e421468c849301721c9442b871923c918de90c82131a06020468380db1a2a065402a86d905460e845998d871a4e18dc840462f80aa086c0d981b51a2a084c6818d0d1a0e036c68d808105121a4c343832d032a032c06486d90da21dbc3b3880d10ae1cb43bf91ff23e20e841588b330caa18bc3278d26a3ff086c3b7880d0e42479610981b31a06020468380db01921b4436a826323d209a438d8caa9a37020414481950196032436986d10daa48343b7880d0e5a02e4133802b08c634642438d1aa3bb1b4c3688493092e4802319c633043945e606586d101924792840c28b00aa037405c87250e52215c423877f0ed60ac410c862d22f1361e14180cb01921b44329864f0b5e195410c8633a1020ac210dc21b0c66361c0da8d60908b106420d806a8e7f217c422867c8c6718cc10d82130e7e34aa857c2471bfd1cfe186828901ee065402a81230e7e20cc3b6920c9b0f04645a4c6870d2213fa319c21b1ab10dc636986d524060dac5a4436d8da62dba10dc36d06e2086c3198d87060e42bc6d54d8786da0dc410d81b51b86084c698813701b6065402a91d30e76215c3ab81cf0aca36f2319c371036a032c06486d11b96194c08c86870d221714282421b826e036c02a821b0eb6211c388873d00ce04dc0ca80550006047210dc21b036a04dc06d819500aa073c0e3817b1b0e1cec39f885710661c343bf872b0eda019c0178001000a00c43198de10aca376a319c195019602f406486d105060aac15880b9043209a432a8633013e193c6694d87832a036c09b81cf036a084c02a8d871a9e158c6a54d87832a03dc08e421b84360c1c09b80db0426065402a90af1a6e03dc8ed8d87243643de02a91dc86e30db409b80db0426065402a837121ee48248ff8d391b9a03dc8e991cb0e7605ec0bf8857242e32fc386806904fa00d46c551ff832a0dc487b813701b60a2487750f786e2084c1b681371a6203dc8ff91ca86e3084c1b690f71a6236bc1b891ff82fa3382899d1890f050dc68ff8cb9042634c41b6813701b6065406480550da21b540e391330eba0dc4419878504c647a413482ab1b4947fe1098d3101020db409b80db032a032436886d502fe071c3ae88330e3e098c1348031011144ce07b808123fd43de109813701b6065402a830d1a7203dc899817b21ee071a899c213061a34e404080db0232065405e8055242e383c90e802f006200d401b8cbf1b16381404f80a104fa09a423a91f11c160a0c24390d286db04dc06d81190426065405e80550daa0e2c1b68307070244cc1868d390102485490b8e0f243a00bc0188035006e32fc6c58e05014209f423a91f11c160a0c24390cd00dd48761098d3901ee04dc06d819500aa01a490dc70d10ae1cec08e521981921b4436a914aa42f383c2178e12a42b084c36a830707020c3469c80f7026e036c0ca805502f648540e490f7a1ee1d6a90ac6d5060e0e041868e130ace383a909c1372423036c907c05500dd44ce1c586d506da0c1c1c081370426065402a8d311b5e020407b836b226605ec8ffc15b21ee1d22899c6d90daa27240df857716990db609b80db0426065402a836d043634c48e9873b10ae1c348998d8123bb00d4033513381b602f402a8067005e00c465c8cbb84f2027a38dc03123b9086e109819524121c6c69a821b23b634ba10dc13701b6084c0ca80cb0192015436881d521de44cc145880d1aa21dbc10d471b832a482438d813701b601548e9873b10ae1c348ff8cbb0062019a904c13701b60a0c87751ff80aa04dc0ca91d30e7e20cc3b6873b10ae1c3406d80cb01921b4487780670516001401a91c70437086c8efc5af0ca547760bf8088a38f476c6d1436d86da084c0c7871b80aa04dc0ca871b23a61cec42b870d026e036c0ca80c900aa43bc0338283006a47a4884471b826e036c1098195019243bc14191e91a690db6109818f02f604dc06d8119032a032c02a86d30da234c404080f723a61cec39f873d10ae20cc423870d0e561d240ad815d06da36e4842845f08ea36dc6de8db3084a00dc034436d8102065434986870a4e370c0da832d1b5e45d41b684430171084e06580c90da61b4436a81ad0426471c38d91cd23be36bc6ac91f92352099c1348027005605dc231817b1b72020c8ee838d1b4a47fc8f4883319721c7c04451dd826e472c8ee8ce0a40f036c8fec0df1ae11c6e10981af0e3647346e1471ba38e084c0d681950196032402a86d30da21b548e691df1b5e356409b918323f246a41338269004e00ac0bb846302f636e404191fd10b21c6c0448cb923d236941c6828521a547f6393875901720dbc0e351f9806633828c1c6d30da2460a8fbc38d0561471e10990dd239a343266ac565097d22ce2e38652842706bc0d690dd032a032402a8cd5238e341c68a8d2301b60a248fb821323f202e439488470ed64832109d0dd035a471c68a82891a0e036c66a86930d0e084c19680550db20e84687838d116647f28e3c0652412471c06d91231ab5471e66a90dd032a481c14490ef238e04dc66d520d81921b4436a920ea1df0154899880d0ede085c008800521dd) (ReplayFast.packedGroup 6 0x2048e68dc3051616dc3d2830f1c2a068463347a58a4a1e92633cc670da21b4c8428d871c65319e36886d3210a38cc2128e448613149418487a581ba42bc6f04375851e47a2184c5251c7a0c2470a81570a4a372c1abc2130daa0a4c6cf8384861f020410980550da21b548e682991b86099c1c4828b03a60c1c10b876f101a1cb405c81971af10c268e685251b86055c72784930102068402a828d01721cac41987a50a52319c1ab837520d20c3c184860120950d5e04081a1051a0d5c8ca81da8b6b16dc20545b1851a02e439488470ed6319c36886d521a209a413281d30c6e085c2da85b11a2510fe7118089087e054e0a98016a33700d403550cf9c120e141ca8dee9c2f436470b45258d0e1b443698525210a46fa712c0551c6a433c7124e2380620232632c5b71b0d076e05c8729108e1dac31b821d03b60c3c825452582ae149c2928e23241602040d18e3901be015414080b90e5a203441a8e3f18ca1b6436d86d5053247341478e0b1b7219a46eb865716ae18f41ab91958b6a16c48254e238a4e38e406f81571c7e482c0d180811c46211602a86d10daa47341338db9004600ac0e981dd0516365405c80350e4a18dc42b85af108a45ca711c5271c72037c06381570a4e38fc90581a30102084c02a86d10daa47341338db9004e074c0ee828b1b2a02e401a87250e52215c423870d0ed6019c10b812f060e04b41c491b1061a382a0abc6d30da2466c0ab9085093e117c2318e3308ca0e941d98e23006e1084722808100aa037c244919505020a8470a81a122b9465624480df0da2193c32986550b5e12ec832921682af0a6c0ab9194a407121c02a83ab2405485e02a9203884a10120abd19b1c7a39142518e330756109490181571c29367e1ca8dfe82af084c36a83851c8a037c04080550da247341338dc303a607746cf803500d61c3442b86f3002e055c90b5203a336128c7198425090e037c04081a100aa1b4436a91cd04ce370c0ee828922ae367a8cdc29b232a480c29386870d22128c24f919b0a09487602a84250811480e29381a30102481436886d51c72122c8e682672396074c901521b8046031413352179c8a121c04086d10daa098c88d82bd1bc1466e70582a1233637ca902c6d50da20a6c133802b0da6127c231520380aa1b447148e391b72128c06f848b0512194c900c5af0c6d47fe01591fd8536099a8e5c0550da21b546b68e3901b6473414d8267084a36e40ee82891b2a455e05c803522ad45ee246917a8e5f1cbc05c51b19a46149c68c51839a4e124c68c50c58da61b44862515d8172455e39288570e1a01aa89ac055026e0472867c037084201aa831c56520c5431e8c487e29b0f01548ab4311a24a1022185c3110616412a5a4d0851c791c6e09b91ca84274734109462fa2ba38d42478e3e84371c9405c42138426065406580c900aa1b443178b4903621c6c3278655218e086c6988d591b5e370c8c1808101b602e439288570efe361c8fb8da49b0f45e438d421b81921b4438d862f00aa1b5410d90cf1af2036c8bc8d871bc1433e86380cb01921b4438d86530b5e084c0ca80550da61b548678d2b01b644d4133802b03a6118c31b80831a8944d636986d10922125489a50cfa18e032c06486d10e36194c2d7819500aa1b4c04090cf243247f431b8491092a4802867c0db0102086c86380cb0da2032438d864f0caa065402a917923fe46c405c838d219e0ac28ffc0cb01921b4432986d5092a47946c3c38d2296361a8f2c5c51ba546c6109871b23fe020431580cb0da2032432791e5218e065402a8701236147fe8bc8d34a3cb48146ad51b181961b44064871b0c9e195432991790b8a374c6ed8565084a12fa10dd0c701960324368871b0ca616bc5a481b10c5e086c0ca80552186358490c8e150102036c8d88636a18f032c36880c90e36193c5a481b10daa431c144828321023732863c0cb0da2032438d864f169206c436a8daf050a3694840c2c104c51c6e5a481b10e36368e6d1828b051a36ba6d1cdc70512385a38dd2070c5e084c0ca80c900aa1b4436a871b1aa235f472790c7010202e439288570e1a099c0ee8da321ee050c726471ba40e18bc38d90811b8544de89b8e3ca103084c6a78081032a032c06480c300aa1b4c36886d504ce00ac0e981dd08c6367c71e8035092618dc05c85af0b6e1c94719885710891c6e9038b4903621b4c36c871b0742480c8f290811ab236bc6dc91ff1b4948561c68b6ea103486484051ff871a149c5b750818932065402a808101721cac419880b0e52211c3b586d903620e8410b830723fe48548408d6d0a4e0dc28ffc499032a47fc7055215a1020e3490a8370a103020424c86d316de420490ac5271bad480e36c8b4903620e8424c8213032a032436886d51a6234e46958d35071a099c46581d321011c6e24c920704261c6c6988213032a032c06480c300aa1b4436a826723d200ac0e98caf00fe00c405c86370e4a16bc2db88571a82211638688448e371264903819500aa020405c872b1066202c8f2871b23fe35b238dc499240e065402a808101724794395883310161c9442b871901921b4436a92030a4e098c8f482690e363322901c1950a9947fe293854ca3cb032c06486d30da21b5468dc4630056099a689c30920952d263178b488c6f437c10c462f8436))) (q (q (ReplayFast.packedGroup 6 0x5ec910c04d0141479639288570e1a36ca840c0cd02a61b4c34786870da21b5471a85d7183e306c31690811841472e0d08485019a020436886d5093e128c7148db7051202e4392872710ae216438c87d522e7459c223800706ea098c66282690119459e234837519890c4604080550912109418887a51b4645cc70a81a322cd45ce18887a51b461094244808100aa06848b3c0b90e52211c3e384a787fe100c20483a5075641948b98e3e86231094244808100aa129c70a8daf0346459c70b8da30b6e0c428b3c0cd0912054c04086d1093e382c1d58cb92406457e2d786650c9532e63e288590faa1f36223846906ea32fa253c48907fe020402a81a10f9a368c25380b90e52211c3e3872710b21d1c39288570fbe1c340d084250912054c04080550da61b442018409074a001c009846100d2057423284b91a2606f42db8d588f9b127c0d080cd084a122404080550da21b548a180b90512472c1d5837504c6100c65c82690f9a11a48b38e22a287015439488470f8e100c888c1a101020eac8e54153a40e054a0abc757039d054e0ab821302a64172867c2a10426444282ec6d320ba1572709ce0909ea345470980f7033e04ec87c46338426015436886d505420e141c4864f0ca60e2c18386550b5e17148f286331b6d318e05c87250e52215c423870d0f8e318c20141db884a015414d84890da2193c32986550b5e076a6dfc49707fe01546df83a5075641948b991430811419636986d108c536fe24b80550806102c21385b71b7d076e2049065097d054e0ed8157094212940a98e091b96084c06686d503b6055c25090cf02a7076c0ab84a502a6383c6e58213019a1b540ed81531c1e32ce1c283951bf10566212805502b10c2605c8729108e1f1c21281598756100a0a9d1cd02ae12940a981db1c2e12742508485019a1a3c34386d10daa175c1318269087e05648af85b70612369221fc5b50102015421f8dd70cae43422dac287051636920a9d1cd03b6055c2528e17093a128434786870bae16d4911922106ea054c0cb8cb2a4431b6c042846908fe4882911d17322bd488636a8b3c8b6b1214040815902aa48842da837502a7076c0ab84a51c2e12742428153197148860ed8157094a385c24e84851b72054e14581528b6b00c41d5846901161c7442387c70b69076e90381daa43f128471651e980c20a440674ccd86ea3332459c6d1091a22cc86251c7885612e270fc4270842387a8cdc06f232b462c0e7517b8da222ca85cc055217203dc08e813b1c9942e671a84f51a4d14960d080810a4936ce02a8c63800e01aa38dc4a51c8d16d602a85b483b706840ab808103b610f438d920518c645ec8624c63892e1224723471b8da61274368846307660e94012802b210a0da402a86d5239a48141338da3051e02e4392872910ae211c38687c71c4a1c6c8ca8db68e370154201840b084216dc6d941db82ae084c5ab81db23ce18ba0edd1cd03b516d6212840283b71c6c14680810342015405c8729108e1cf40ab81530b6a31740ed8e2909ea149468c41db82ae0684146808100aa02e439488470e7a317429481da98bb01546db84f51a1a03dc08e813b1b7d076e146805501721ca4423876b0e7a1c9442b877f06d21a4c34386d10daa318c062919509ea0cb46ef90b904ca09a415582ad22ea18b431b821d03b20c3462e81daa1731ca4423876b0e4a215c38680550056074c0ee8219042e16bc18690b91a12106c8cd4ddf80aa47c46ef8d0f027604828cac729108e1dac39288570efe1c34146821300aa1b4436a8dd3232a09a4132802703a6077410b8d91060e0c3487b8d17025e04b28cac28d05560e346b44c6384261b4c36c86d10daa098c133826903a607748e38729108e1dac39288570ec20a3402a8c631b2200d40f68219042e0b548ca45b5851a02040d0805501721ca4423876b0f8e0ffc21f8db922e6086400a840a887f020402a80b90e52211c3e383ab087e100c2138dbe887f0eac02a80b90e52211c3e385b482a7020402a80b902ae084c36886d5051e476c1ba826304ce09a40e9815323ce10fc71451e78da61b648e3c4a1196b15dc2ae443f8e4e216437b872510ae1c6404080551b22331401a843e82a7020402a80b90e4e216437b872510ae1c6465a8035237e36e465c83ab02a546fe02a830e996b1c9c42c86f70e4a215c38c808100aa365465a83ab0062054e0a980888e37055c5ab83690d261a1c36886d51c7e47346e391bf0c5e110c27a832d1a4e45d407b830d1afa2b9c0aa871aa37f47346e383691b460684040805501721ca442387c7233e38d427a85251a4d467e1d5919f2363109c726519f80aa100a689c729108e1dac39288570e1a47346e383691b46084c02a86d10daa471c14781d521ee099c10b812f0046009c183830d025a349a5abc6d1094a2d5c459c29f11652d5e2528b5720d2344c857cd9f215d453618690eea15f42bc71484871c5942be24784891c7141a614282891b49344e25281a10102015436880b90e52211c3e3876b1a2641a46338d86a0d312946cfc6d10536467a6c3c0550da21b546db829b2299344e25280550da2472c1d5840b18cf16bc14d865296af12943d2c6d123cd149607b830d0df50c3e2db863686131b6436d86d50cae19a45ab415782ae149472786d10da60c248428e33092e) (ReplayFast.packedGroup 6 0x1b6c1ff81590cd20acc88f8e030bae076c65c8da485674734159441183b6385a159c1570db21b6c0ac86690566054c04080551b46104405c81a11c2e076c6e644118e52211c3e3841083b7195c65e4159856610940a986d30da20564150864f0ca6178c5cf4159856645ec10986d302b20d5c2ae855f03b505660ab85b502b241a41418dae82b30acc04080550da202e4902829b23be05622dac1571b9a481465942b3a39a0aca21fc65718410ace212815702a61b6436d82b30cd216d421f81a11c2e32f432b87111b9932f63698c208e2301546d28cc50b6e1bfa21fc157056610fc2dacda30b6a380a21fc6db02ae1b4406686d50566098c13381dd04fe09a4015808100aa02e4392872910ae211c38687df0f8e1c4465e843f233e38fa65ec42507fe1b4c368846108ca11d425d86571c491c466d291091bca07548df42b3819a055c10980550daa129415980b303460d5c6e18de1070a0e241c58307019a1b4436a826704c6074c134911485671b540668213197a0e141c5849f084a055c04080550da2099c13181dd04d233346b482831b72360401a806b0e1a1c4442b88470f861e0c90182b30b5e46d26b4c0cd02ae01546eb9109075600d468fc06b19f31c3442b87c30805333636880cd0daa084c1c2838b04c609a402a80b90e52211c3b590d3198b084c06686d507120c1c8a08da4997b127c066842502ae020402a86d10daa099c0ee8cb31b5e37346c5828322ad32ce21281570102015483491430171055e8e6815698cb1a441ff85009693128c6f748f1a392073a1abc1a1034638520acc729108e1f1c90192172222382a0abc2130d261a1c36a815705260e141c483950652056424283570f4a4364905849722d90d5e242848920ba392a0acc8f102b2055c109905d06ad05660ac88f182ae1b541498213196505660ac81570daa0a4c1098385072a0d5c8f38dee86af2d2436c857511e20d5a5a4c21305261b541c283951abd23c60a986d30a9b159460a415982ae084c14986d5070a0e540ac81971abd05660ac815721b21b541498213070a0e546d5821302ae0a4c36a8389060e020402a828b0b6e129a0acc21302ae0a4c36a8385072a05646fc44a7a25202e20acc15709461b541498213070a0e546f78157093e1b541498213070a0e541888df30756480c36a829304260e141ca815301021f1442c87d5088e11a41ba8cbc82af0564707815902a6084c36986930d0e1b440d084a7090a15342ae87a50abe23c4716908509ea0cb48c1837102ae46141868b1282af019485c8e4d0e7635d46be885702ad23c624b8e468a9b121436986d10a9a482c727849709262d24478454d890a1e92253c1a102b2020402a854d18ca1e946d180b90e52211c3e3873d094e36fc62e854d02b231940d0808100aa084c0a987a51b4602e439488470f8e1cf42538dbf0e4a215c3ab870d0da615742af80650d261a1c2928cc509ea0cb46838d1f06e2073a662cd691c62050c0e490f702f605fc6c8827d1989129e02a90b92362129a632c1530da61a3c34384a1094a1c6c90f8db31b7915360d0808100aa056463287a51b4602e43958833101639140d081530a9931960d081590102015436886d5019a31946d180b90e4a215c38c870d0ec233348ed826704c600c46cc81d304d243dc0f68089021233e2709ce47197316dc60d4c65819a06840ac808100aa127c2518e391b7a38b41d5828901721ca442387c708160c46368915e82b331940ac8daf0622054c040805519721e946d18e171c261b4c347868707fe36ce2db85d7183532e60a980810942129424e8e091c2e382c2db83ab1972480a689c7c519a321643ea415982b231962428489091a121c3d290c482b30c4410986d30db2056465a4845851e033a208c055084a129a0acc1a10622020402a84a1094a12746d180b90e52211c3e384111b6e05646dc44118102068402a80b90e4e21643ea872510ae1c6424e84a1019a054c36886d5082210948b98e28882302040d0805501721c9c42c87d50e4a215c38684a5094212740a984111c52459c3e6cdb3088d104604081a100aa02e46328d128623054c04080550da61b4418884111c96211470a8daf1c12068c03190851c161e946d180b90e4a1c9c42b88590e1a1f543e683a5002a36cc20d8cd09c971b4c368848b090e44da422c1a108220c440a98081042601543d28da301721cac419880b11e221146e185490aca3562422c6d10da6421404081a100aa02e442291cb0e5620cc405872710b21f540d081530102392a8e5c41b00c602040d08055074a0054668d201083121168f286d10da64214031872b1066202c39388590faa06840a980810426344c6688549051e211465f844709663082478c6d30d1e1a1c3688e350bae306c60f88f10c5a30841478cbea103015405c872510ae1c3403580050c6d32fe36886d504c60b1e16380ce88230c440a9808100aa1b4c36880cd090a104470a8e09034642142518e0b1b4602e4392872710ae216438c87d50f9a001c36886d506ea098c65f826908d20232725c6d30db633442a484af178a0dd423f4cd19c7a111c1ba846919a11046188805502a6472c24280810342368c05c90810e5620cc4058411085e0684242854d1c9548962a68dc288231b4436981531a26307c5cf8411183618b42fc8c20a447)) (q (ReplayFast.packedGroup 6 0xe941d990dd1a7a350470f80371a3d076e1b690690da21b4c0379085087a054c18481db1a8236dc06e90dd0de90c261b6806f0da21b4c84282130d0e1b54348830921ba05e40148463093a1412184d069240a10f40a980551aa234d4698916f092e03741849065076634f421090810dfe003410c430982a612743968d4880df4734317806f06da368c3e190dd06120db4037862f1b461f0c0ab90dd0e4e01bc6d1836d0c5e1f0c86e86930d0e0cb40a984e706e216d424984430e210dc68d480830da61b54109817901de055c86e805501721c943948857108e1c3439e88410f4a0dc48fc8d0d169233821b8c08300aa02e439488470ed61c9442b877f0e3209a40a984e7055a434c31683710c6e0874220800503aa0c340468d0904f232aa3d2c0551a1e33943d28da48f87054c6a88d351a8a3504698808309261f0c0d2843f09ea340a3e1c0dd00aa02e439288570e1a03740a98cd722ee05046a5462fa39a18ba3a3c38d038d18be1b6806f1b4618bc34390dd18c918be1ff862f02a635446a28d310e8e066c69547478b6e020c0a98d3501ba015431b81d5234a34ba184c1a50336341a037c30900de1d1c86e829b0da2194c2e283828deb345c37a8cf28e8f054c6cf8d4080df0ffc03790dd07051c9e6dc8d1919ea1bd6186813321dd01be0a98d450756123c1b681531a6a03746a5815300aa109c20187c310ae1c3403781431a550c261b684a506124374343869123790c260a984a5087e481c251848500aa34d46a28d491a820a14041830886db0db414787cc86db47341b686f504261d1c14787268e8f054c10986d10daa3504031828f04c60afc067436d8dea1b4c36886d506da118c01591ce86db0ffc1b68da30d0e1a443a390dd0a011d1e1ff862f02a601546a88d311a8a16dc1d591db081634bc3e581d5101a1dbc10c47278da61b545ab46f582a61bd406682130da61b4436a87271a911bd611981530dea1d1c21f836d1b461f1a3a3c0cd0426479c3a347c7819a084c36986d10daa1c9c3e3484180aa349c68087a51b8d1f1e06f8485019a054c02a86d30da21b546a090851a8a476c1ba8263010634bc6578269017200d4234916301191bd61b686f50daa033436886d304261c9a3d2c30d23191bd68e681531aa20a3421280df090a34c42db815300aa0dd437a8cae8e5b054c6a88d310b6e0ffc343868f0bae0a3406f848500aa10fc48980b90e52211c3e3921c86db054c10986d30daa0a54903836d1a72383c87e8179004222cc0a990c319da04cc8cc8055090a127c2518e0b1c120eac420436d8f4a054c3438691094a128c62e836d0e5a352262ec4a3052a1d1a396d0dd0a090db68e6849f052a1cb414a82130da61b4436a872702a6129421f8485240e0a543688d310512457c1b64b57a1fa05e401088b39166033a5a4c13300cd22ce07481929083109467c80688fab441c38647cd82a6084c36986d10daa1c9c69c474782a6084c36986d10daa1c9c6a0472d82a6084c36986d10daa3514393d13902f110fe0d281a91a4643746a7436d80aa020c892920286af21043db87b50725055e06e914482a7481c0ab8153087e372a0acc37106d9054e1ab815902ae054c36986d90da210fc2da8711092e124c71683a123ba42143198e0a8e231b6470b83a11afa18ce1c6836c8b6b44f46f2443f86ae10462429205215d0d5e0ab83571b960d5c0ab90ce86af47340ac8e0f0b6a10fc04080550822368c05c872b1066202c39488470e7a054c1ab8c5d24490d5e0ac843f010201542088da306ae055c0a986d30db21b6c36886691c8e18cc8b48cbc8c6702e439288570efe1b4436a84a70c6e0c1c0e9837104ca09a415545b582a6056420886870d1e0ffc2eb86d31c2636f221fc1a1032e3582208c35702b21b4436a8dbd1c1e0a2414d826704c606840e982690e590d5e0ac81571bb505660ab86d30da2056424280b7091212342438e4b218a22cc3198357210a2d5c7054357891a122424390c5240a38a2159c29b0c9d076e36986d1227505660ab82b31b9647342da81570db21b6c159866902b2054c0ed84110342067c388835688230acc2da81570db21b6c334815308220acc2da81570db21b6c33481530da610fc1598da30102015405c872510ae1c340ac85b5218a371c393806b085e3932393c08100aa02e439388590faa1d1c0a9802f000e000c0028031088e05743968cd308ca05ec13480a48e5b020402a80b90e52211c3b5815321a6085c183837083b7076c71a45b582ae1b6436d82b30cd205640a9808100aa1b4c3688dcd1ba637940d09085051a47346eb80b91b4a1ca4423873d0f9a37842da872c8f9b13d46ef472d8342020402a828d01721cb440688350e5620cc405872710b21f5439288570e1a054c2a4863d096a12cc3e645b5983e18b461042b382b2084c36a85b505420e24159917b06322d22159c157056632cc31982831b3e36da659c081094a128c6db8e330346446a2dad1cd02b216d40d0819f06ae3824388c4f51a2916d60ac85b50e2232cc6cf8e089967020402a81590b6a0a1405c8729108e1dac38886d10536367c32985af1b0d1c4604080550da21b5406684a509460d5c6db8e09051202e439488470ed6361c2d7864b0caa434413482628b6b055c159cdd30946367a0acc15702a61b4c34786870db2) (ReplayFast.packedGroup 6 0xdb614280e1071a0aaa0e3c1a1061647240e343118c4e11ea185c1a100b20c348e94157901a1e9a0a2c0b90d261a1c0a290dd02ad08d63d487d6828b09240ed80b90526020c36a839523da0e148be81b5028a476c1ba90db04d209140378c7318ee416c63d8c6b01ee00ec0bf80d50112057438c815990ae1d120a2c0b923da01bc1228c6e817308d46f982351bd247340a282350172076c1218158861301fc06b826b0076022211ac14501720c240378c93046a36e411f8d9503aa382c83490dd1a32015c18682170ece215c3bf8dd71ada03841c691ab05550c26125836c82b31b641d090dd06121a4c343832d01060544273906902b2110c222843f06e20c446ac8d55061a4864906876f101a1bf466d80f106150dc686e830920d210fc36986d502f203bc1888d591aaa336c18681d5007e085c00b91c10edd0c460d2906921ba0c241b883091b4a33946c191f103aa43cc188443fa1ba341c687819b06e303841c691fa86db020c0a884e721ba01bc36c8c89190631bc1428057034a0e848918c77071a46a413490d3088618ca188c0f10262046a05cc06f017208bc1188c86861f00a41fd430b807e005a0edc06f190d02e603781db028a43743498687065a092405c430980ae016468640b982a2139c86e806f0da631fc6498c7718de0164144808303360c3405c8ca3092646a48ed837504d231ec63580d5007610fc2208b128173020c02c806f0da21b5414a8c970612121c05c8729108e1dac185914b043d0c2e14a831084c700ac1fd4145a39a051469b806f049631ca0a2c1451bd2070603791ac82a709ac06b90d2828b0db40a990690d261a1c36c83a1061e05146dc8dd71ada01641c680e106e238f40d9832d1a320c345794145861e032436c815307420db403786d10daa051429f81b304c607041858c770496357a185c2690d261a1c19681590a5241a40d080810b620e340708b3308861b6c30085b518be34341858af28db7371c2dac05921a516c63498687065a056429486d51b4a31848f88af322ea413c575815902aa26fc04e8b04828b1b640a983a106da01bc2d88c831b4a356c2da8de100b20512187c6d902a60e841b6906903420204369830f1b72375c6b68059071a03841b88e3d196a121438d43719ada068404086d30daa482c05c8b6f166a1c940aa88570eae07342b18e3a861f1b640a983a106da0c3c2d883711abe01bc8bf4371a0d20e3437a8dc70db21b6c33483711b791bd6070838d0342020436986d90dea124c65a871b80b21b4436a80cd04c609a486946f5871a068404086d30db232d402c86d10daa033438d826304d2432a2d8c6d902a60e841b686d30e4e1bd41c685b11b8e46146e18527118a051237ac6f51af116c636c83a10e5618cc070805909261b641d081450a52124c02c81a10102391432b85b08e57393c29386328e4f01bc3698c7720b64852187c6d9074241a40d0808100de1b4c6418da51ab616d46f28059028a37841878cb48c5f454410cc05904310c3e02c8d5b0da21b5406684a104ce376c6e981d301c60c3a0e0c6db0da21b548858262828b41a40d080810da61a4c34385270c5e05645b7832d028a25fc0e181c10a9b152405c91b910150dc632b8b8486db1b5414d86d104c609a40a99069034202041b68db91bae35b402c838d01c21044869436d82a61b4414d91970db61b4414d86d504c6099c0ee827f03a6008c134906903420204037841106da129406780e70e4e320a1b6c6d9074241a40d080810da6153439380e7019e128c2ba914f06e236f46ac836d1b850dc604081a120d20dc439488470ed61c9442b877f0da208642d7864b0caa1bd46bc80e123ed1c9e0378c7f18ee448c02c838d21a5153636986d91ab6378429385750a9a376a388c72b01711bd6293824b0c5f1a4c34386d9064a0e740ac437186e2376c6b88e4501c247ca1b8c487017203948a3436d871a149c2b28b6a82a71b4436a836d019206540a98d391a8a34c40418059051245e46a891db06ea098c2498d2f195e09a401d8371087e0354695437188d235220a9c62f02a601bc64982451be5054e3888da30d261a1c0a9832d23b60dd40c78249010201bc36986d118fe31bc6518c7718f631ac02c830d092600ec0bf80d5137a459422089ba82a70db40d986d90db61c9c1b8837508fe063c122839f02a61bd21b8c6930d0e0dc2393c6d90aea01bc369905b193e325c2a68c768e2345e41b646f582b21bd40aa89be894f016418684a68deb1b4c36886d515ce2b942208ae28c5f01bc0ed436da34601bc0ed808106da1b54368828f04c609a41ba91db034209240378c9300de328c2498c7f00b218ba1b6c36d0daa1b441478267004632fc327462f80de31fc64b8c7b18d60a2401d846901b210fe8f1808c87070ae40674371848a0c921b6c4a509464522184c06f18ee038c64b41db849232220a9c30700de056482d82451be6149c6ff406fa39a054c03781db1b95084e419873683b701bc0a990ce82af47448f783950651054e037815304261a4c34386d505260e141c48395217e0ca2037c06f02ae47346d7415782a601bc8618157033235820abc36d00de054c8618d390da61b54109817919da04cc0ab91770e1a215c39d80ef00aa0472037d1cd0da21b4c037908502a601540ed80a7016a10fc24e90650706)))) (q (q (q (ReplayFast.packedGroup 6 0xe2271ac4a520c138ce2bd859e9c630af41d14e2d86920c02714c20105fd38961a183009c470d2c1804e1f85320e1a70bc6150dc5385625286509c270ee420c41898eaa0622707c6a30df1382e3f788289c131b4c3714e038dca1b8a6ffc6b70d9d37ce35185071bdf1c142724de99a9234521fec6a50df10fce1f9801f07f9379637c87070cbd3786026847507660fd26efc2d51bb71e4417b4dd78d2e16b26e9c6a32099373626384e89b8f41346834dc3906a11ca6dfc7e9102e167433b84de9b7b0b841814db9813a064a303c85b0f82181a6dbc6bf0a090c9e35f83269b6714243614daf84120c126d2c6eb0dc5368e03d814e9b3f1bac2bb4d998df21f343044d958d3e1b126c8c5870c25362e1e184ea9b0f1afc09484fe9b071f6c42986c29b03427c2704d7d8dda0b2c1d14d7990961b0a300c6a90c0135d637686e29ae3213427086730d8535b6338859c9ad3162c2c4802c9ac320d42384d5f898e14da6adc169058f133429c42b7856e0b1a6acc67f0dc51ebe3d783909aab0aa41374d4f821e06226a5c34d074535263aa86d69a7b1a9469cc85b05ae46041ae4d37a136341a69ac6ab0dc534be3e388009a570b5c1ae4d2783ba0982691c08300fe345a68fc0831a11346642e86c29a2f12cc2384d15810201fc687c1bf030d1ffe3ff8d0d909a1b0a684c57d0c11341e261852e9a070a641b191a09a0301643e5915521ca456c006821899f3020c249821a99eb024c0674cf388be33b6886846299cb45c43e24ce181be034c06e8f0899b7101466bc7d500d533560c1808886e716343094157a34e055c1b94cd38faa01a2666c045014133160d580f902e132fe31384808eb302243ac81c8997b0e340cd85b099730694186811a996b13342a785368ba3053c0964595806a01aa273c59509cd17362e685d10d3532ce14982d086170c3418590f1042d32be1248eaa9957075487b90eb042d328e16f82fe993f10cc20c4c9b8916086a64bc05f0362033a649d1d50115323e0d9812c991344848804c8781a600c40334c838a46057a639c1b518e50f8e26283e298ff159c25c4c7b874e100a63bc1c901161d668b887589087210c1fc4b35894a2cd2639c2a120dd31be39a871c98d7483c86384b898cb10bc2b3920f18c3462c0e44c5f85ae0d622d3c5a70d353176236808a970b0fd41fc862308fd2dae2b381c896af086c8804b4989ba045259ac2a10ca12cce3c682f695d709a40514837906e483a573d18900d52b962518ae3876210624dec6ad0d4e0d4a4ddc67d0f11245e1d38404918b067c07b811c91670ec421983f890d31f7c25c48678c321b8a432d0750b41218e01380fb0602084242fc5ab07f121668c4806690af0ec41fc484f80ce211e38691211019210e1db83b50d3521060d1821a907f0a841c348378e1a448408e482b81ae00ec135882a906b1f5c39e41238eda41fc091473b826e1cea195c6bf06590c8e191868d065520ce8a884048a530154294482b80fe44c20a9c07f02a518de02c8636904b018c83e46ff80b61bfa411c199223913f627e84fe9037037c8e348198916335240ac28523ed14961448524902701fc8eb480f8daa422a406c1992269202e0cc92089007122490b47fb80fe388a035c05500d5019e02a806680db0154036406980aa01a22d0c6a10b41085e02c8216811b01fc046415d810205720afc08102bd101e02d8406880b016c202408980fe0222224c0830891100e02d84028817016c205440980b6102210fc059043d087602c821c8247015c091411d80ae047208fc057023d048602b81208237015c08d44478106111a225c0830895022e03f808a811f01fc04747f9896611ba17dc6a505f50be635282f885fb1a9417e44e58d461392271c6a309c5138635184e0889b020c22646c98d3e1b2226fc6a309bd168e35085a28b3b1a842ce459f8d42167a3fbc84f10451f3e42787ce8f2f213c3cb47ef909e20623bac85f0ee9005e42380168fa7211c3fb4735908e1cd210dc85704351bce42b86f28f6f215c3e947b58f6e1ed23d1c7b70f451e463db87908efb1edc3be47558f6e1d523f3c81510251f7640a88028fb720543f747d7902a1f723e8c8150fa11d4e40a87528f9b20fc41547c7907e1f6a3e1c83f103519f6434867c8f8321a441247a98f5220da3ddc7a9101d1e9e3d487fa8f4b1ea43f347798f521f023b7c80d10691d9640687648ed720cc405476790661fe23aec8330eb91bde42c86f68ec721643dd474590b21d8a36bc8670dad1cf643286d68df3218c36b467d908619f200bc6f9002d1bde37b80168de71bcc00b45b181b601542d8473b81ee015c88b415b832e056a39bc6a5122d0c0e35683028453018411443678daa0d9a274c6ab09d114e636985388a771b4c29d453d8da614f229bc6d30a6d10660318418825b017c096407d80ba01f22d6c6a90b5913b635584ec89d71aac27546138da2184a180c6ad06010c16356830485ff1ab417f46cf8d4e1b3a0a2c43d02891cb6356907a8e570184817406f80de327a394c06f19351c9e0378c8e8e4b01bc641471b80de31fa37ec06f18ed1bd60378c6e8db701bc639463380de3222300c6230dc516d60a181c88b634764033415b810203cc0be815a8a53159c217919a89cf164c016444584e2110e3c7843f907e1de21b8c0dd22ed) (ReplayFast.packedGroup 6 0x141c85588e88e13018c67787089d3301bc2138f3690bf10847f744a9804a006442f406f80c6017403784a91d5210bc7fa4c6f830631ba73ace751eb6060477f4e75830605f477c44a99cea10bc91384a89cef018c02f8f3f02663c9a436c887096f017c02e8146895339d4215842f00de12a425b841b110e018c0128019203a3e5c73b886d07f139de02f80631eaa06640308fc9004616642d58fa5006a43dc0ea870d0e1e44843a2880d024207c407b830d04d23dc471d900a90db018c0308fc900be3d5406280c3242e1afc436834d070e402a73ac06f00c6017473a85671d0539d6037805d00c63b2248dc5330ab922de3138525813a120a037c4b500de108c90a891b0d92149442547a983aa47e2292c703123501be25b84af0952108c212806f0dda198c25a87a90a4a22dc030805d1d2d22de266852300ba22dc2998ed31cea3b2a45bc0c50186018c02f805d1daa14142db86bf0d760e1c75d88b69ceb0eac8848d13088d149625a84b70952108c212806f0dda198c3d482c701860314030805f00ba399474b920d1cea1afc29283871d71399e351916e8f53031c061806100be017402980250aba3a647338ed5051616dc87d8e770102067c39791eb0f5218ec2ff846322123b3287dc0c70186157402e80611d323b542db806300be43ec75d92390a0a1afc35d88b6a473018c030805f0d161a5434c85d7065a22da87dc02101860d8c0bc406f80de017420e842508463b0a71fc3ab088d16a60cf90fa80df009400c841b00de17bc1fc406f883616a4355806f0dc521b6029830d051221b471f406f818e030c02e86d30aba01ba91bc84b0f160bda91ac1eb0b4516a601280190c3e16a41fb4c6f811631bc08a5233a45e3aa266dc015000a336a918c2d52309395e2bd859c9cab395c20e8e54a45f10942158feca45b1c34883840299cb3394045522b8c4a1b8a914c10d09c9489e031805f084a3d5409b8f96a44b43dc38682150435487e35b9216a43b018c030805d084610bc74952199bb638ca899d1330559483606380c300c6017c906855ca42f018c02f84c50a01485683480c70186018c02f855d0d6e483626685009e7b3abc09c8e5c9e2b3cf409b813d1e293cf679081331e79048e091821e9d77017c02e8e67061a3aea905c169031948260788e4ea40f11042384dd79bae0bfa901c5f107f1480638987c9084a100c0038068a3f743b409051f9850618da37fc6ff043147de1738366a3e70e9c20f8402a3e307548f7c28b04312b9e25c8ae70fc547b602280e700f9479e2518418a3cb11d48f1c3b308b5057e293815ea3bf133c1df869aa3bb14cc82f51db860e0c341c48eb6a3b3070c8ebc7af0d91474e8e7869aa3a30274313847ea39f127c30583bf08b920063e68800a39702440c7492ba396473c495810d13d9473e084810f12e5472e49e89ab02162aaa8e4c84b102e16723fec7fd030d471e36a86e2a383131435f869aa37f1ae48dec33d0d9d46e633c82faa36b0f348d9c57d0b394516339867522890cce19990aca3630f2c2ce485190a21f0c2cf86710cf2428485982fa90a31e3c42882fb0cea42828d6c507079a36fa8d5c8390cbd469635f84faa3470b9418147f9906a1fe21f5c62d0b06180a1edc3db07d600b2187c01b061d468602680a4a2bf1a948af483b8fde20ea8cfc57d0b3e376e6ed881ea3370b3c17b519984020c128cbc6b30d89463634f85131a31461635a85832095460e1e79076a2ff12c432c517d8af61a8482551038756440a8bdc07b029945e61e7859ca2ef1f6c26f51758a1245ce34f916fa14645b642586c8a2371b0c88d884aa2d3142468c51678b3e45963e1878ea2c70b5417c418983121b5a8afc78d236535c634f85090e7a21843ed8d70a2af1104301514f888214aa8a5c50b098613828a4c57d088218228a3c4c30a1604348a2c4e10fe30be43c887f08b7b16f434d514386a237fa8a0c6f90e0e196289ec7cd0f3d44ee37c87c30b3920f641e86f8a23b161434d504d8d6636527acc70b0c093bf62be859e9def3bdc88e8f2303023bf277bcef71eb114b6261904d0a5944e6429903aa26f0b5c8395135899a14f2898c6ad0dc544ae26191299b022182892c70509bd197632e90a31071447e34f8d189e371adc37486ce9def3c6c0c18ef6a23b05f40bf8ee49e030604780511b8d4a428a88bc85b23020d6288ac6dd0db244460f0910d83c61a6a885c3b5098a0fec2ee83f4993f0ec464f510989260eac2db840aa20316dc20450fd858e118a87cc0830922086a5dcc4dd08ce2ee2879c1d503d943c61a18304a04b04ec0904f938ac2152a7c8cf910ac2159c7c94f91a04a15947c850db81d209dc05150d9835a0d8c0b850cf83ba097a865c04700f943161e69076a187168c85fd045214141a602f9068a17315f42d050af8d3e422e42e903aa0fb0aa482b507b8f5e40ea669ccd3080541be777813b1dad41a60318502a0c300c4234808aa0bb17541144089a3aa02225a4c0411691416e14c80cea09f137428d4733885a13743998068a05f0d841c04f0981e203dc76c47338e660452755c0ff02f1393e02b90f89c9b163c35e869a9c97030405f864e9c8f16b431186250149391632b82b09c27126c7094e3f833244ac0904e3d835a0d8c14c837e9c770d8c84843358d720cd43674e398526)) (q (ReplayFast.packedGroup 6 0x1da2437c277009a027a435c6b110d521b616a904a90d715ec8e490a086e316dc8f7405380be014c1b8886b084e10947ab486b80be017473284231cc5213e26184de908f00e463b48118ed2085a405c8110ad91c9e299817289570c1c71e437189560dc4099886c8953060c0be8efa86e3014c1b8841f0846017476084ab026a106c2548727004a006485592028e4f017402f8147110912a61b8850d215623aa1b8c05300ba0dc42448ece86e30dc402e84ab00be051c4358e8711920664030805d1d2e03c41238ea305060384727437180ba12ac0988e86836f0664061c0f1023902ee6e683f480df0aa41c9405380c6014c7bf806f048e3dea037c4ab00c6017c0298f3f01e201847bb88771cee00841b8870d224232e47c2806f02f602ec86c8e74817712ac43b805300c601bc0bd805f1e7e03c473b80611eee0dc4386912119721c543c3828301ba02ec00c809f04d20aac1c887b500c6359436b406f80c6017c79f80f11cee01847bb83710e1a448465c8f850e1e1d1487391710066045426b8f9500c2018c7bb80dd083602ec0128019004610ac77c84a907ea0fe47b984650b32075404581f11dfe09a404f8e3b0319014e43b806300be014c061806f0332231a037c877095604f4031806100be01bc7e38f531fba03c4405406f90ee12ac09e80db006601bc63040c380a621dc06d84ab0066018c02f80c300de091c65d8f4680df157c03740c390ee12ac02f80631ea603c409e80db0066213a029c877095604f406d80bb00c6017c00c817b030605f40298f531e223dbc0cc809f04ee008402f80631ea601847e38e93229a436480440538956060c0bd8877027a036c03180bb00c2017c0298019085639c40618f471e863bd47a680a1013e11d413482471ea23d147498083090e0dc4386871504361e1c0db82aa818700840bd80c3095621dc2158e7102e2060c03180bb00c200643938fb11e0a3f0c050824708ea3eac7e28083090e22041b18f9d1f7e0a144114727895603c40bd8877085639c40c1813d00c61c9c78582471e0e202e42383708e4f21dc2558727048e2322393ce9f1d2602ec00c80a1013e189c061802102e60664215813d01b6018c02e872708ea14cc4378fd7203e1b8c4058565091645341838e831ffe24744394e9f9d26030c010819902e210bc09e80db00c63a7c741848720513a7e0418363229a401a749c06300420a0c14490d91fa53a0e0cc813d01b600cc02991189ce305f40bd813d01b6018c05d806100be014c00c8e751ec23d9c79d8f6b0142066423a8f6d048e020c2438f6306e20a0c8664cbb83323d5242cc8590eb521de031805d09563aa443b8ec880df1594037487f830621fa440c0bb003232ea43fc0d5011521de43f85071d060174031805f1cc204d40618021028e21dc4408e710a06153c0b94e8390fe135c031805d09ba3afc02f8e61026a03c40c9841b00c2018c02e8e9300be39846f08ec51d8e020c24382471d3e0a0c0728e4f03323a0a43bc05d00c6017c73081351d06051c0be887690ff0174031805f1cc204d40a390ab10fd31de0c18c7698df00e406a8c6e9f1b1a542754e819d023a1420e8e829ee310747314f5b861a202a7aac13718c33184033408d84d602321ccc3990dc51c0638084bc9e6f1eec2a34ed383aa085a747c06300be1a5434485049d1b1a643468504895712ac29f9068995742cc17c491d818a030c37783869193018c79b88c9084e243e2128ff890df38ac2158e188cc307ac17e91650b4512ae330886f0aee018c255890f1192018c1238fdd085e3f7a487c425084e3b4c7fc44ab80c212ac21284271f961bbc06280c300be3e647ab880b060e0c341c390108957018c46484ab121d23267fa8875885e3fca255c4ab0506232406e806310ea09047d24875827610bc43a81a5229921d637780c50186018c80483870676221a255c2831192037437780c50186018c25588751f2e04ec2178cab060e0c341c3900890eb0a0c43a88229193018c02f88c79eaa10bc7a944ab8506037437780b50956247446388c8923b1bbc06280c300c624747cb813b229a32ac8048307070d2476031805f1e7d231e14180dd0dde0314061806300be0e348048387060e202c65581431ea912ae37584ab123921be330806300be017479b8e8f1d92243c7638e6104823a340ea85770dde1bac1238e831d3e04e407188871eb60e3443784ab118d3d6e02e8063018a030c75a833b070d3a3e79b805d1eb63b3c24482411d1e15dc030805d1d2e075402f8e65018a030c02986ef048e3a1c751819901c60a0c4378eb9070e0c1c10b918f10ea456a437c2830332014c186838d042e21bc86f4f5b9e6e017402f84231cc615dc37782471d0a3a8409c8887018a030c02e88c9071a0cec1c38eb69e6f018c02e8ea91d5e108c7564ef99f1a10947c74ed198c243da481c67505f1198633089029d77212c3c59162921f018c0308fc9243a3f1a474c5df07f11c26361867d109119862af870900de018c02e86611d8d22e634a86890a011986384806f242a031c06280c300c2017c02e8c951d2a398c76785130a0e3aec474890f242e16dc35f8ed11172194433191db0cc2471a76ac28922993b4e1238fe09d9b1e348b14ebb8a26141c47486bb242d3a6637691c699df1e2c17e470980de485474c87090a26) (ReplayFast.packedGroup 6 0xbe20b5c10d021e24a200cc16b0032077a471c6a3021e22aa46fc6f90f9a0fac56b48cd9a92224a457c6d70df21e8c3e688ae914f014c45348ab8f1a0bf244acf0717f9199e2838509174d169e2838509175d0f9e365869a87330f3485c40198032238c22888df112a120c29a84530da60f9c2d383991df6199c445c5ab04fd0e661cc82bd07350e6636e8399040b081413f45a78dba445413380c5051e00b413f80ff0b4d0f9e47183f9198a22aa00cc25302de120c29a845300320f941f7802d00be13f200cc48308a2114c00c825302de120c22983e720d200b20b6c053119900661fc8019009e222c0b64893837e06120efc1df0a6a1b4c44948e3803a006c13380c902e1237e05f80bd04ce009c0b848ab8866140a448c5f915d5077e0b5853508a2114c369816f04a61b8c0ef816d005a120c027888b857e09fa0efc67f111505ae0a8845108a6021423a809b012a05ac0ef816d159a1a9445586a503122242455cd39167d224669c89c082db093c0b680ce83bf22ac448818911bd05ae13c815102d6077c55a86a51a722d12464c669053646ea454cd730ac2159c6bb4895853243640d68021019d224e66289c28d131a9469c8b40865b2aac55781e38d423c1a0efc43d02de094c01688e511521a9478388e31d1e16b20b5c279010a054436981df0d5216b4371816b03c61a8c0c4889483c716b40f1816f1d1e00b20b5c1e30d121a5c2bc86a90a6a0544369843d1d1e00b40b780f902d6232482d8297065a1a8c6cc8efe83bf021444981de938b19ec17c49c38dc619fc27f48959a722722449c6a302a210f444981891a72271478389c291271a8c0a8843d049e05b406788950312224c783c57d1b31343e08781bf1e523cb47898f1f1e46122c02b828501ca434244ac89503131a8c08781889117017c031850483bf1a8c042853502a21b4c0ef8027004205bc07c816b01fe416c133829711160cb454286d70eaa343c4da4eff935e2a040df8f069147228c2b085671f22137479648a39dfe408c2b18f8e865b1ba4570832d11453c1e0c389ae9e031acc53a48af8c1219e42be835d14f50cb635986af065a29d2445c6a30dc61a9c33f8f1083bf02140ef86dd111622bc01691110d5e228c77dc6b70de1228e35186e91e0e3c02445c6dd0d46054421e86ed0dca222c016911104a61abc66288a310b6428c3e0884b15b61b0c304857d15a5228e77d8f05028e10dc281488b9116228c0df818683bf1b8c33f86850d4e436435188af005a077c1298cc51e230cb47838ae11e17428c4258e49a07629d26b9cd730aca3922783c50915c13c16283850915293c0668c8ae09dff137479c85631e513bee284850b12852b9e06f8ae69df3145c8ec475981aa1d622e8c1b30ba1319606f8c648a53037c29441178082045a423c0d5108d391606f92009b0f13346c34d5181ca39122dac0db0b6935162458f9286170a24185408d807602320afc1a302bd350635591c09a6300d48794cd5892e440262ec0d918b923de01c8cd49033038c40c481581c22052409c031102522160d788848e4f06bc393486f81d221ba43fc03910fd0a7e14f905c907f06d441f47fb868236ba347c0d30ff51a1e04086d10da6020c6a290851a82473469892051aa21a3c34388f69deb1b4c36a817700521b440ba80cb08c606b405c4e9f8d3e414a6c8c6171b213a0e3738dfe922b0a5c824489f8c42185430f889d9d3e3bd40514835a08609c23b9c8350c2a1dcc30b89091162186c44f81eb113923be0258210913b01fc741889e913317942fc8418906b22c43b9883511321194352889d122a23ba77ac01d003e0984066845c922b22c43b989149a3f16dc37f49159a3e20d2483c6770a5d239e0b4853a913b20d4352889c906b2264041807f122a20d430e890703d609c43bd87d708e60f0c1e784ed11cd3b160408d2a9d3f02fc06082610056117274bc4a51cef0a6c0674d1f8d4a020c2f2891311f3160c6cc48f78b6e175c48948ef8c521be404187cd0c12160c2ef8912913b18943108e77121120d648a862111391dce45886a5106a1b7c45888991a3e348c2bb877291c31b7c2bb41879a92061a44dc1eb04e11dce44c808300fe23e430d8617113623dc0f582710ee61dec84d87d708e60f0c1e788e109d6020404184c1098e14bc4774d61849e033a68fc8991ac21c2c68f88a10c4a2432385c6a50e15358635280830c0e020c03f904304de195c6b048999132188c46e48dba08609ba44cc90d0d4a3a5c44c861b0c4e236a74bc07f1d2707ac741c2710efa1a9436b48998d4a226430c8e829d0f0b9c1924e839cee227246dc8db1cef1c2c68f482f905e1df4137411789ba045a73ac00f080539c609b8ed49ccb1a641944d65a1da01a265ec13d006632f266dc2e106cd33361d3840695d7127c14d860f0c991bfe66d86fe855f1f8c32b828722b612fc25d81b908ca2bac1574cbb894a06d42ae44a989523c047ae4a8f975a18b45d8427584ea203a4ebca8f1726043c4eb4c018d7e13d41944bd998020f3c5ec40898062022263bc0e7199916462c8802c98c31bb4334491d8b8a479a48dc1df211d0226069808900cd23ae080853502f12326888869b0c22099a463c31b1a05221624e891a910303e48c848778c32164c22a86128c9706c41c346498c92033432548738e8a))) (q (q (ReplayFast.packedGroup 6 0x19fc35b86bb238e1bac4eb8c450a12309a4ebc6a5154e23e40878c411ae230922f1cc6113c6178c6228abd1415178e35288f91b321cf433b87db09be13841e4810f13ae178c50449e397aa278c55ec10f1573451488d4aa7982227f253ec3b90936117253dcad303c62b624ddc1690a7213541de825308ba41e404b818e818b15f48b5402585aa48da00cc0c5003226ec01280c5818a22c4476808100fe062444b4a798ffe1b0a4fcc0cb070d237e84c852e87db0fb427548d38d563822292c05311a5031600c80c5013a149446f49bb813a237e3638829115f05e40c74829804e00a413380cd08c51b1e06480cb1a3519ae14c85dd835a0e122edc1511a551496062802580320092063c5090d91009601280c70a4a027421e85dd0bb619aa2eec6a5115d080e16a82fa818f301c292809d087a177460f402584a602741018025018d1a2635386e70dc51776352885b21361772336c6a51a71080e10188b68a4b094c29281de8bbb341c2edc1510321149604e852507be080c063c0c708c5080e1ef83ef005a05940c741df887a0cb43518202818b0064062843d0cda1a94363868911be20a40ef8a1b2146181c6cc89f5109618b43388a130bb6177450e8db313b9077e352866b10c236640aa82cf0cf2077c5a249078d76175a414c6a51e0e20a4335815516a1237e352843d115e237c35290a31b32308c5f48cab109619c42ee86c30a1a2e7a46fc6a5115e176c65548af9e0e3062344c0c50cda22bc50b843d16aa055469587a10fba341c34448af803203143368b4713f22f9c08787058d4a44da363c6a5087a17bc3828f0717fa17bc382843d0d4a3c1c60c8a0f087a1a9478386c716a11c166038c1f142e10f45aa86c782aa341c84e8d2a8cdb031400c843d0d8e29e455389a9155e0554335c7050cd619b430488010a5d1c1642d8d992136241a363c019018a1b1c2f7843d15b6177c35188df15bd1b1e21e832d0d46216c84d86c71e0e22bc53d8ab902aa26aa363ca7d157a26bc0aa8d06818b1c1421e8db70d4a03146068c0721463664425867121410afe35d84fa818b36dc35280c500321c1415f843d1ae626ec3638607214621846cc862d10960b3c33886790d86143462785dd03be2772627c1df14252e86284850d17411b1e8428c1f142e1b1c2ef8c4e8d8f043c35886c721422654425878b0a06458c0948b289377421462b8c21143626ec2ef8c509377043c26186a50b061ac436389990a0604a459682d51376458a6b9c6a5087a31644308d99143a0b3c84f85790cee19e40878d729b6f2ad421e80c50e0a0afc5558ae115b62b7c46f90a31b32212c33885dd152e36ce28686c29b0306ac0b9c0f902e535d61de84fa9ae70bec27181e5078616b2494cecd16310afe3828019087a15c415f48958cfe13ea414cf07141d0afe15f86a51ae6225435289291aea28742848829141d35d6352810f1a72366443085090cee36026b9cc07186a285c352810f18b214248958c1e905315f43048829109a1b22608c6a51e0e428c6cc8c11141933b6284916e9207428c430884b059e240c8504c118ce2212c6d94c0fa3be118a382c0191822031c22785f104a642143828483013600b42688c608e0b10f41e18ced181e1a9444a86a51e0e283c3828c1899db2b6c60383c319d933be2bd913a99db1a9460f8a170e0b043c261870509c532ae35288f91835081615e8204982f130c4364c118032305c6084c618d6e13ea60bd08508c60ef436584fa98231a9c8e34c0f865a2e9e3518eba93ef0b3c17e42c5821e043449840c58032031416247ff99de212a3a7c02d05de165e268869a818b127c22780cb018e0b04062437d8afa3c448da40c58daa23240628253210a10f433486dd0dd60df4241809b005a17bc177808504a6093c2f285970e9e0d9c1c384d1025636da3a7c6d502a240f434d86af057e1ffc6038c611a9e1d3c84d8d07183d222e6df884a86fb11d4445827f009e35ca162c2c10032118c1d983bf058a16b413c8482858b0064162827919d90b1621e8019210a03142318025077a0b142fb827f049e02540678d0f13ee0da41be82bf0d4a2e9c7838cab17f92e9e5d38c0693ef0d9c34684fa858b0b0400c82c519d923263538e02858b0064231802902e606ac0ca836306ca054400f83b3077e0ef406286d5087a09a404282791c8e0b146878c1111921b74372869b0d5e1ffe3528f0717fa303c6a789f713fa283468388a30ffd303e3a8874f109a426c6838c0f182e228c3614d0f8dd615d2608c8c90dba1b9434d8c0717021abc32a8c1118c327e450a8d0721324282608cd4f1a1e1d3c69b8c10858b232437282bf9556080e75d8ada818b093c37682c5018a118c01283b30406120c16280c50daa02540678d7506f21a141b3420386c60e82062c49f18c1006600c809d031e356c228845302ce058c04e80c504fe486c15f8844818b077410180c49e23382c304401980320b1a77fc62d18053bee0ee85ac9d773c1c56a40c584ce03140164d738bf20fe269ccf07189932ae5bc8c4d18562c9450781bf0a1241ea5d7cebb20752e9e62c8c351652285c28482d5021e32ac81d4b41841a16b200cc5710031286650c810f18112aae34f86a31565270e33c835c93830fbc24149299e0e30aa472c6a51e0e21846cc8beb13fa0b3c33c81df821e) (ReplayFast.packedGroup 6 0x6455a4471879a46d48bb881c82af07ac83b401982ae0064310861f08be03342388460803317dc00c41e3879e0f345c540199a1e078c00c85ef106923962c58efa906b311c3518adb14c2316441a8c34803317bc0ab81e3188e006460f8c59186a2f7c2618509113f0f3c49441e38bee343c0f1489d809e0fe20f1c5ef03c5224e1e48507109b130c494470985aa1c223f8c3cf1b7d178e11385e28cdb28d43f684de83c710f43f8866d03c61a8c6158509223619c46cc48358a1207ac81a47f183c62b52340c10d157119f63f687cd1a1111c6015826084df142458a4189821625120abc18902ae187c30e86211ab609bc2388bbd13de29240438e9317ed17b616a86a5166511c6137818902ae1a9430e8bfd13ca1884526426f956a06260ab861f14fa1874310843d1ab60624340861f0c3a1884351826f144a043c48388e484df2f44568889d14ad062621e82c70311062e3f884e48313055c30e8d5b141e20d42f6867d02ae188430f889f0ee6021c08786a3087a1be439e8189087e1f1c3a9815108e2062c29c819701c60ef448d845d11f209bc13884850f523b7a41ac1571ab620d430f89e8906b17b433e81570c3e18740878834901f1a8c55e467d8cfa1a8c21e8f068cfb055c30e862114b517b621e81570c3a2e9a2f5c2d50d6a19f20efc5091589055e68781df0bd6077c0ab85ed087a203c3528c0717e630345cd86f9231a1f343388608901f055c55a480b90961e2c17b8679208d077e0ef81570bc32ad45048c0682af343c2f085eb02ad17660e1880a82af077c0ab85e1101e213450e85d913ad203e0b485390d2a1a6440785ad08ea063a426cd0f0bc21aa474c884d112617ac5c34893942a043c42685e10bda1a8c44985eb0daa1b5c3c8916313b22c6a449c10f0d46224a4ecc2e713b1285642685e10bd62b824ecc6a913b121362f0843d109a043c55c85ed142e2e82500c4cd2349213642685e093b313348d286bf223a384a426c6a310c221345668509216a176456b49af8d7e44724d2c7ef236924a635191248bc3280449481df14be2a9c6ad89af134a28540f585e1079a17d44ec4a019252297c6878d5b14010096012903a940345d45004a5f925210f40f18d5b141d24a60ef8ac3179224a408786a3154e241c36a88c914bd2a9e36a88c9188924a65f38d0f154e043c351892895a7246c5694be7821e2a9c55c85111a1e361c4c24bc9958610f450bc6a310c20b3c08782f90cf23662449c6d70eaa285c4494b47821e1a8c4814ad3866e3a1a561cadb0d4610f475d4a9fa2ce26ea53dc1eb05aa467a521c6a10d8928d63e191b2945f1ac48504a0b956a28263528a4d17fa27960f580c48bc31a8c43087ef0b4215ec2f08a1093af1a8c5098a070d6245a24ddc2d505ed26ae0f586071cce137485c490783d622aa472c10f0d46290c52b83cf0f1a1cf48b187db145e138c26091a4906b1a8c36b8791106922760438a17031120d65eb860783d60bf2196c57d22750b1e3518f0682af077c2f78157058e0cb46ad89ee865b10f40f1889d11ca27b2163c15703be17bc19686a50c0e1a9421e82c6865b10f42f781570659181e5248bbd106a2fda163c1e313ad0afe6ef86d682af0afc376860702ae077c2f7891b14fa0b1c340c9af134a279450581eb2305181e0b491c70d0614e2163c43d0d46471c341867f0d0214e40b481e311f2181c8db8a0882af0afc0ef85ef0dda246c53e843d058e043c351889d123629f40ab489585ce0ddc1b345e38d7a3a1a0abc38b06aa471c3418cf119be33f465385390dae016c24a807f02a20d8c3aa8791030a33ac8b1819d01aa0a240ab42c7944a1a8c3038d991e0e18ac2bc89070bc50afe0ef85ef113a246c53e843d0bee225415f86a3058e2854472c16903210b1e7838d990c0e28342bc85830c5605a44728c40857f22540ef85ef123629f44d58d5b058e279450583cf10d60afc50842c7887a17dc60882c6935729f421e89ab1ab626ba4d5c6a30c0e3664783862b0af226ac2f1816911cb175c3458538912b077c2fb85ef087a22544728b6116fe2a0c5bb8a350afa0f3c68481eb1c161682472c1df112a17dc35185ef087a23944dd8a5f17ba20d462249bb93761b5421e88c90d463c1c6878c28937706fc21e86a31e0e043c44e86d511923b6c52c808717a923963518a7b144a3c1c2f085e2906b07ac0438834912b10f40ef85ef153e05ec56182c794fa1b5421e82c70a6a225427d867f0d761b8c3758bc9184e26ec616489591ca1bac44a86e2958710f453e8a9f0d46246c36a8ac3144b1a8c5124ac39e0e181c6cc8ac30bc618ac2bc86eb1ab2175a54fcaa70d462b4c512ca2515a22a7c1e780871b852b4e5538ba6959f15f48bc4abd8e7a1e3417c87db0cf6138a553c10f1ae1077e2f781de942f054416349e38dd6471a4ebd0a31b3223e4425867117ea17848508bfa857f133415f49bb879e21aa2f1cad111f22b3a0efc01914fa10f40ef84cd0bc626ec0f18c0693771a945fb88f9057e2fd22f1c4cd03be1a9400c8a7d137610f42f181e313ae13ec33f86b7238e1bac4f183cf0dae1cf43c887db142e28542848a00942f043c4e2c9c509c5278e5ee85091791275e63081e313ae0f3c4f1810f142d278e3528dee93af2f7455e89e48bc713340ef801914fa26ec21e85e309f6)) (q (ReplayFast.packedGroup 6 0x1cf43ed84c30552243448585430a8219743188393038a158c8f084e122e221fc46d465da1461eb4154865d0aca0e4a1f1c6d51b060f8c2f0c6a114ca315c71689e515bd176608688aa87c71a840638a3707c642ac2ec8a61149a1be43e191b50bf628fa2ecd0ab0fd61a8436b86f90efa1f0c2f085d903d640b2536c43d05521a8436b877d04e6021437c87c321720f0c23e45d995b646d42fd8a9687cb391c56043e3946e1a845468a851c5a0f9449c8a2910c2427c2ec8a3f07c629b452643e59c5a28dc35090a30f5a0f944ca89e512890f9615483e4950b1a844bfca4f12fe0aa45d34a37970228dc3508e2d13ca2a12716c2e11c5937be0f28dee9c8f1a844f28c1e888b07ac2224d838c3e23223bbc57d0c0909c60f5877704e12a3635381691b061adc6ad84cd0ab6156429e8e4708ba0b9c00f8a8d017e028c0c74d8382d21a9c35b84cd0a7a48542298e471b060bb2723c6d5221a285a70fc33f0d9d360e04c819091b70aa446d4ba783862e9a599c6a503d62bee43082cf0fde197e17b86790b3d0d5e1ab865e90030aa48198d83071d176625a85d88c07341c4008602957b07ac59946298bee18a2548c6a3134b26944304a3d95f628f455e8a908cfb11041e7867d109d380e35080c49bdf0d24396446f896211ba063d20b018d362e28a8b989b071c1c3d848938552224a695c33106012f0e1a38300818f17cc063489390b6415c84d8369112634aa195c2e12179031e2f8832b05c242f4063497d899e1a6a449c15119b5031e2f88d8b2156031c5f980c70be225f2063d0ab0be20cac5e180c7183e224c5ef40c78be2031c5e28c23173e0f242898c339866447a5e6d0e70f89031e35185f1179a2c140638be4979b1a8c0638bb697872f046068b9b16d212bc34f85130bb2422c4bd833316212e96154883c8cbb0aa432e4abb841e0c0a54dcab515362aec5484a9b8a0e2a6a55dc44109862aec54b489391262ec25cec04d03212db670f8366957f18b45e44ab78c5a30c254ec10d14bd2a361c3909494e3127422e4a6f896640ca536c10d229529a616a8a5e8d030cec85b44df8a221a02195c5f3065513061a6814e87cb070c1c9432b87ca13048558db7065629c45348aa3152a2acc55f8ad90986110426f4a6989820f94855832b14e236dc5558a6d14d2422c5374a6995562a3454e908b14d12a7626183c909be213c22087db227229ca54dc4c316da137a546d08b14d529b626090ab065636dc555885d207629b2538cdb7153a2a345388acb15522a6c55b44c186560f942604b058986110455dc50709bf0f2425784df08de1f1c3f64a9b87921acc54d44c1a156130455d8b0518462f944498bb6960b14245fb8b130a122fdc4268b0507922bfa55dd0ab12fa130254dcd83109d25f65d28c3a89832fcc6068e0317ee2c42195d0ab065636dc1f2897d15560b9c36a873d21461f744258a9b09822afa54dcb9d151705440c644c195362a2c1e490b51252130455d4b9d9a0e2a945b6c44115b525f68558ab486570f945e690ab181a1a9419588951bde054419c8bab0e7a1f6c3ee8e4717862e744be83c924510cae8558c0d0d4a30ec48d818d0e7a1f74173815106c6391c5e18b6d173a12bc2ec897d02520caa723cd0717ca110462c4def9236313e1bb8c4e9a57130c8204c13803a00ac1fa44c1898226ba5e6c3e5179a304a619c673125126be35489ae982742ac3528b9b17e6428c289916c979b1a94063d0a3174a212c0634ba5974a30545e6850d10992f365e683c917492eae723898893831424286851112c1111622282f68b4f1acc3588b0a87cb06341f28623013227021f2c1691b1642ac69583631bde0f0c1f285df15a6169c6db8ab515c2392442587e9109e2b022d3c6a51cce30346098c23098624a46e185070b4e0b548c28baa98271a9458d8c2f182648c46194e679d1e35247334e8f9c16399e6b9911a9c8f142c2878ba29c172fcc701c513173537be31185ad1bbf090411e839a9b872c6c2838afc9a9314242868ba49a5705940b081690b16162483c8d491a5536fe3588ad69827304c2618bf09b6f36dc54a8acb0a0e2aca6dbcdb71e0a144c5444db7951a14345544db3960e143457c4d8b93ee17bc378498993122594283897890fb014c43e4d87804609640674019803211ea6b9c6b30d622c9a543c4b3096a2a1a6b8c5830c5a18126acc69f1e1535262ae8e8e9a730bb41b34d2b85da00b40b28a169a3703048ac4d0f9a1e404c2b38f8a9a1f158c2b08f8685df3e248088565202d0bb617682ef005933c608a90e9039133ae42d909b208132ae35286751a31176628a85d8989f1afc7434c45819206d484a49f78d52188c8e3477793ee1dda613c67923352b4e1bb86bf15a53046042819097ef1acc88d4be786d247da5e8c4b31bc92f26154865a974f42941c94b198d662ca258ac1eb218648d4568c6751bb52b0e0f585ed16312af60f582be957318848e34aa78d4a35224f4c1eb13d1297e352907294af1a841964a35859e46e2512c1eb0bd9285e8448366942b1a7c8458b249413187c74c49ef90c21fbc2be84c5103927a643087ef0b43362c2d0490789d60f0c48349d9a08a1b0a4ebc6b117b523e635d869a903b362c2ce40198bee0064606801911f22072483d0bf236523e62f286a5180620d635886c4903b) (q (ReplayFast.packedGroup 6 0x119c5734019a1560062336c3411af91786384886080331fac00c44518c520092063c3cf018d006600c84510bc2482c6068c23109a0f3c5f245e1804a18a417382e10d4217843408c228c631b7c23d45e194962acc5128b0e88a3009417382e10c5211442fd85e1180d114601282e70c520b8416985fb0bda19f422884c30c6219b41e68a3e88a31144527467d9582130c33683cd152d17b655a919f03d629322f0cc1f0986239a228c1eb0bc207ac2f68af6818b2ad453d8b108033009400c84510c52242c33e8c1d0986031233ec01908a2242c01286290cf9242e00c8451181918a62a78d5a88a3009436a86290d110066228801891c3298c0f58adc80330064012852b8dde15da00cc6a1004a14ac6068019183a1a0642d884d21360f0c470818c803314ac6068681004a187c37586d52262308c26186a110b6213484d83c300311a0660686810a56308a483c5710aee155436f86dd181e11fa340c4c30d0123860a88d07087a238423d48e78d4224a41e68a3c913f0cf4741482f804a0d2474145e1879a178233ecc230cfa2f923fcc22d065105860b08c448d03299c5c386a118b60aa42d08c230e7a1f740c681510a5e29b40f281eb06062b822d0c02502d20d9c14c80230aa6239c0c7843d010a20bc6844451804a024e3738576804700940b48a170126008c06784510aa2239a063c3cd17190316602889f17b9009601280c7185642ac06385a105ce0b840628025120d168685585a115a6031401280c7120e25fc2d0c0c5004a031c2d0869905c20b9c27489068b4342ac0628025018e14ac3fc89070b421afc56a8bfd183232ac88d91470d62263c3408c42920f2b542d081c48ff334ac59286b30d3e34642d0c50917f907165fb8b24804b00940e282e10b422b1c52982e7158516862d089e9038916862d08a0b004a071417387f9004a29523fcc5f51355168601281c505c22b32012c1c50d3213a42d081c505ce0b8406280250a122abc5868a25149100960e285a1018a1fe41738a6103d6009459447f9838a0b842d080c505ce279453945a1838a0b9c34c80c512161fe42d08a310d66241a485c1c50d3213a448549e98d3213a23fcc0c513d21fe452649e992160714318c2d30c61242e0e282e1018a0b9c48585091569242e4858ab48c631a8455e45a18afa1a844f441c5838a295431884c50b4228da2cfcad10b3d296e35d869b0b23163c2c84631838a18c461a45f58d4207ac43082cf0fde17d24d5ca25160d18c60e28a37018a1a845f98a5510c20b3c3f789aa8a5718c42954a37a156296c51b81c517e62b342888bc31315296e51b81c5159a1a848458d2b163928de0e28a36945f1e943af4a0b8fd603124f2c6a1211518c60b484cd1ab60d9c50b853d0ab615641bd8023005633d422e452b82d214ac6ad45e19bb642e20e2d0ab0389168635081eb10c21fbc16782f70cf21682222c2d5088914ae2ad8b6c86f307e4103802c838b031429581c50bc20de4569863114c219765948a2515b518c6284869f0afa18c44f28d588c63293c261869f145218c451845e192fe14aa1bcc3790a55071629580c5018e301c5058c071c4a17844bd8b110a2e1acc0e281e5210514ae062869f19da197200cc61f003211ec29f843d0a55242e34f86f90f861b5c3c890a3109639245fb89ab1461197634f8b69149a428c36b884b0f22197455a81eb144a40dc5178b110a2e300c4bd86bb0d03089c340465d8d3e428c42587ad12162c4419986bf12f6070c1c883690cb9242e74f8bc312f5031606280c7121631321bcc169142e05a4015836706f2356c26685590a7a361c049845c94770d346be490b818a299c0628c59018a242c35089e515c128de0628c3a8eeb1dd43d649ef85c225fe1a083009237133c726490b818a31646de81e51c0517861bb832f0d7e1782449d1c509711fe628487eb8d4245ba38cc4490f6e1c62384c7ef1a1a19c42cf465d86621782318c6b30e1117d685c854389ba0bf20e2c6c3208a3bf2062c0c5038a031c61540c5818a071461a40c58d420714062854313de291a2a1c6a10df21f0c8da8542818b03140e28e0303d62b322f0c91b1d0d150e2fd8a3a818b1a846f780c489c31a8483e43e58132064a1c9cab718710d3e16a810d05f107160e282c7869e3c6a0e2c0c7151a07141638b79183238b45eb8c470726312c2fa8ba9160a42ac5fe439395aa1a94851883914de296a163c39309c207141c98e2d07ca1a8437c87c30a860b1c53285f507c628fc5828a4c858f0f940e283931c5a1a8437c87c30a86110416385e10bea0f8c54d8b9b03d60f2c85c4543954a2f7c5f18a4503d617d485c83e3171e15061e68bc089c317dc62b43e5951a38b41f243e38d4227ba1c9c1c5151a0e4c1f184e10d4215045228a6108821fe41e183cf09da29322a0c6a1055215045e88bde8a831a844f286a1154a11043fc82c7078613b455a44e1951a0e4c1f2c3e5149d0f8e3508b6316de2e0422087f9058e0f0c2768b688727071454683e321521fac35084e10a8229145308939072629322a0d0a30f5a01bc0e1896f132a224c4bd44e18fd625fa1f1c7eb21522d8c5b78b8112b62da41c9c50b0cf9071606386d51b060f8c62583e3018e11945468e2d16f230648558c4714b62b545fe86a50e7a1f740e28a8b2161071635290a30f5a) (ReplayFast.packedGroup 6 0x5443ca879b17dd391e093814693fb1aa435589ed0a1227f2722c10d132d38b61f98c8a982f010460b486d8afa21b257bc1eb0b3d288e2158fda943f2bdc016499d943e26740df8a2299e3037467842d985b20be2678c0e101ca3a12651c565039920ae1c6828510552b6635f81290a0126e6078819919e1199649389b908a2274a2bfc04515b10f163328aea800f09ac00a80070ed245c43a2808d03e215fc1e2913a8c830cc465143738c820dca68fc4971a3d387e0cd80e30e5d1eae818836b0f5506060c08d29030632b20c0c18102fa32c2705c249074537be7778f1d02fe3caa3c2c75d0f09376e888825e9b87127429991e290b321640e84dbf893a478a6d9c28521fd367e3ae81ce9b170eac24784049b0700c4034435b85ba0d6a6adc1af02e123c60cc88f09ab306646a888f191e2046a6a8c1311dc5343e0ea82188ef31de43914c418c361a22612c5fb23d92dae0718b6a85df343c1774bf5984a2fd42848c409a933404202800f801e18de00a8636940f281c5ba895b037a2742503cd49140e06ec4c54d49838606fc4984c7f884631fa538c3b314e1202e8f6824c86274484189459f901619c42cf480b90164282695c0dd226601aa131c04f04c608422f0c04f04210c5e35085e086270c4c18b81a50239232636988c89a33127422d4d0d8d321a3427f483b8cb220ec2ce4cf588b214da676c4d10a010cbe19790ac99b70cbc6514cd38f9a1dda65fc04f153532ae02a915c991f00cc079817d01b6057452a80688187069c0614c5d892a47ca62bc48923e5315624783ab08053116079819702b930d62b1819d0b69307607c87268e6700cc3994c17874e107c607c4dd07a50ace30782b2980b3edc1868fe697ef03740354bef86d62f42419c49703aa20ca5efc43d0c252f76307845c97af043c8b14bd185ae0d6a5e1c10f14bd2eae3588d94857f1a7c15f4ba78c4a3e342d64ba1850e35420dbc131036d035e04e8cbe811b035c04648f781aa23da546c6d515192dfe35c86e71c3d0abe3c182ae90db1a944364b6f80b248925b6c057224d2d5606d8ed0906716dc4198370966f10ac01b8068962b04dc722842520fe2034009800319a516a604085a893c7278c0124b0f821644a239bc10f0e6d1ebe3d790a0961b04a40a54b0597422e542898bee95fb0324065864e95f304ac2808a6f09fd2bde4c98a2095b71a2c346810295a30bb4016816509a22b4256cc0e70145295686b870e8ba7174c34d45a194aa16824d5c3f1135529b65368b8695a7133c1e04ad1824a040a563c2e70bd925f635f897c9587083c5294abd9e2a3cf473e45978d76165a139c16704e52ade147825e955f00f462e4aab85c20c02552c1ab01f204b2550c1ad02f12a6e1d9802c945b14245164a9388c216241d985ac951b00ac01386d302f243d4065906501712a161de845a94ab36cc2898a5495030da41934a7b8d4a2aaa539ce1314e213ea150c2a10ca529be250841894db2d641b58b2e94c7114c23d4a5595ea2be42848afc94a7282c1804a498d7a264c34d4a3d86d62d5251bc3b1141528b62898b3694530ca407e869a944b02fc05e838494431afc2cb46438c86097a505c2e305ca00b24d5c3e110a1269634f8d731a31264e1748992932b14dc0bc499385d600b24c4c98912be145c5c849898a2214244b04907975626246c58bf090a3468c18182e30059197635f84d105d61a6a274d03909d1150e2a185f59a92382a2f6c6bf216d0c8e09483228b43370c5874543976e30342838c3a89c73f9c7e7838d1f050cd61b58950865b2ed42578be2818b12bc062427389aa14e212ccdbf2141058655084af152503161e485072041008e012852b004a367c855832d14c20064062832d0046301c0b08adb03d62c5426e885082c3301c28883331329008e062832d0d7e0094011825918a9008e0128019018a008c35f832d02c20cd427182e70d421b54154854315b207ac37c843f04e60214483454384b20092271c6a1150207ac4309077059e150a19ac6bf004a0964602432d818a009435f802305ce1b5435085770ae20cb436f86dd06691146094833b22f5096637391bc80470b9c0b48a170bea09640114161804a058453385a1004a058419986ad05ce1a8436a84e3180a31545bf899308a230722d0c2e702d2336c2fa837b0045138e012816106661ab417386a10daa2e1c62d8c0d13360aa42d08c2308a31afc261873d0dae1f6c3da806f027e15dc2b884e30dbe0cd62aa83c3181e11ea0b0c6e70669031685581610bda03142288a610d4215f45268a291462293c3598c16818b17b432e80250ae214fc90580c515161a842968b1314f62b02499c9a50a1a144449949a59472146449a482f905e14342888966905f2e6c314c51912f517b600c816105c22f0c2f68c070a2226522f6c6290a2217b44a64629962217b6359857d208e0794181416182c217b462c89ab15c117d60128c450ae117b685585f502c229842fd85ed0d42269451f45ed944228b416a85ec8beb42ac0b080190bf618a42fa8adb176207ac86245f58bf617d435089a5152d18a60628c0682c342ac1708025105e15c4606853f02c22db40a886290d4214b461149e59e9e397c2128f4c9357299c53d8b2e92ff0ec4485c501191e13ea473c6b316591c2613580888d0302fc05e83868cfb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92c1d28e5f0d4e17f41218239049216bc6c28da91b9237b46f881d50506123c10c915108150256036824b012a37ac2148df6812b01b404a824b1bd5025603680890d0a1a9c355869d09ba2e6412582390bda465c57a406d825e041c72f8089012a053c0c085eb00da1c4c3b3870d2226441c19d86a90d4e1aac34e86ad0bfa08dc12082470b5e101c2d384dd17322a245ad8b9315ea146c35982d50abe42842cf8af7109621242cd8a390f36209c3c99031145a095c58287770e7e47c407a83128b4f16bc70c8db11b1a17142d38d0e8bd710b42178e1a8b4f0a2c1418de28a3b0754207c2830431101e6668409080e36c405b80150431061e8b8887e83031aac35483f308ca04bc2f5840f085e06046f0851d030d0606370847f0cfe1b7435386ab0d5a1a0c0a38577032636dc4ed85a709f6142460e818113a5103e0978e5f012a17ac207870f22e21aac35483f308ca38ac2138241048e365c6ec8665011a332a2f5c6ab0d520fcc232812f0dba1a9c3568e49009a051c2bb819309ea36dc2f585a7085e35bc6658e43033a211a2d3cb91021e2752207c06d03d310bc2138e2a820f022408c8107190a322c26e8c791cbe1aa435385fd0b5e08dc1238c7d19020a0c0ea82190ee247ac0f4840f08523252207c6a90d4e17f42e28ca119021aac5cb8657192907a66458c8d1d0a3332083c11918f2397c04486a90d4e17f42d786ab07e611946428237048e31f4640828303aa08643b4877122e247ac0468c69009a041c4598c8c823309046424107820e108c64a41078d521aac666840719160e941fc40958d521a9c355802f000a00cc01c8041007e322c6348c790bfa22cc6f0822d047a16bc6468c9118fa320464a848f0506108c3178408811301ec0a78241011200cc01f8c78811301ec0978147029e0cec0448241048e02542f4840f0b4e10ec35486ab009a106c33283fb030e041c2b38e2b192a3a1c3ea806c820f01ec0978147029e0cec0448241048e02542f4840f0b4e10ec35486ab009a106c33283fb074a1a9c36e85770d5a20cc08c8bf1120223fc28f8acb185230bc58d87f5020e0b5437b81e9243104663548c2b0d561ab44358ac517da2dc458b8af709b61acc528886d023230b412b8b4a90671a9c47b8a0510d627fa2d3c43309ea2cdc6b18d8d1c4217ac0ce8b54881f1a9c36e8577028e017c35486ab0d5a0f0c26e843b09ea17ac4f58b0717e22fac5b28aa91c8e103c2d38af70232291c59f80911ac117ae45485eb1add025672f807b029e0cec04485e90482091c04a817b046e106c09786a90d5610ec026818702fa199491091a107f602fc0608269074a20cc019806d0e1a1c5488387871d0e374469f836d1c7a381a419cc7d18f232344198651194119960c3846508ea14746408c951922323467885670912419c62a451d806601b438691070a3a31547158567090e2b9a28ece271c6e159c2448ae6830f013435486ab1ace31d4019806d0e1a441c62a8e8702e635aa04ac17b028e017c20d86e1086613d40c3846508f6126c72386650a3a228c04a8d61198919966bb8d6318ea35bc02088a90cc9228e0be85eb18e2351c6a680330ccb122c573418782f61a0c0c385371b0219940be85eb18e2350c6a38d4d1a7600cc245867c8ccb1a0c29b86ab1aee358c6b58d291ade149c5dc418782f6021434e868314fa417c29c8151198a095c0c3851d8d4e1b742bb86a90d561ab428e85eb15522fc45f58af7148d17ae2b185671c85147636e857702f61ab426e810f1146373c4ce8ac9055229fa0b9c47507f50226097841b00f6053c2f5803300da1c4c3b3870f22e21c3488380890326051c3418241048e14740c081ab02e614dc27a86651346060c6b38c551ad519961e1843a8a3b1b8413f803308361aa435586ad0cca137428e89a913da2bdc4cf46659342268c06986649347106c6608cc708663154661466581160c2433249a18836364c6c68c55086627f2332c41b1b9e37542198c5508d238aa2f5c1930d521a9c35586e10d5a31d463485e90482091c0c18c7904fe32044d1826b1342269c4cf84dd10d5022603d814f028e106c097803300da1c3c8b885eb141a060433280890482091c27a89fd9986363c1848dd0811300cc20d806d0e1e439c079811316921c4c3ae81930dba15cc4fe88f7086602246614a0d8326017c33f86830356307466280f909f6103c20684330482091c02880ed1b0e00b24fece21186a358a2f5c19300f6051c33f868307fe17ac60e84fa8bd71b742bb8181025e106c019806d0e1e439c03d814f22e219940798113032617ac26e88f7011232c40cb8c65199502260ab808891ef1aa435389fd141919966948cad0482091c47b8d2d04d634ca2f5c03300da1c4c3b3870f21ce1c3488386a90d561a74356851d0cca26a44f681150d66428400980f51092101c2bd85ea99cb036462a846919c93a1e62a83a50766100c2448e36966f10cc6454a9581be2cda362c69d0d89276e35386ab0d5a2e6454a810f13b53a167428e191bd6109c1258c8a9d0b107c2168ded049632323d7c6b30f5d399e0a3824b0291397e5f785f91cbd199e5fd86671851397e35386ab0a85393619d8b0c9c931aa4355885697df1b742bb49b397da145c4ba49838a1214444c1479593e604344d9411986d60b5408c818d062a) (ReplayFast.packedGroup 6 0x3f407d80270452329c65486bb0b821a6a00bc28101623bcc013801704c2171c1144261802e08bc770828513810916013829f0c161972058c017050e18f2057c2cd0c9902a62e785d2802f0a040108027023a3b7c14582831de63b8400b80cf0152098415b8e4a81533b7c1448ee501520d8c014802100360bb41458ef3004e32a4653860d015e3bc4268874f09ee040a057cedf05163bcc3078eeb05123b9405483631db20d5476d8eed016e02cc07785650a4e057c79b874c81533b7c1418ee1023a0a0400b82891dca0084067828b1de6009c6548ca704ce424430682c30cba0dfa00bcedf1dda0a0c77082891dca0a2c77980a9050203bc013811d1952329c2528ef1002e0e241c28267060e0bac76d838b072a18342b28a290642356476b401785163bcc24f8eeb09463ba41d584a51de200841418ee105123b9405b80b1015e03bc014801b06aa0bb41b18ed90a4e057c3a4874d046a11342ff82751dba075400b8035048927f624f860b21f91cee02a85610916085410d87df10361cec232905f0a461532478c19d155121262468eec8e8712e423284a720bd1cee10a8eeb1092121c25c44a78a46151a093c0db028601a208ecb37023a3bb42178eee823b3bb410a811d09163bc40938b531ca1049e77789671dbe3bb408e848b1de206d477281b31dae0c3476d81af1e1208542b3813913fa23c208eceed032a3b6c0938ee5036206b40da8ed71e123bc42538eef023a1d0c3dd8d44894f04e477741279dda0854093873b1ca22bd476d89671dbe01640ca82890e221d742538ed703663bc42b289fd160a073a4fec38d13f9129e4b38edf1dda085457a81950512129a57aceed042a259c76f8081015e3b640d581ad1dae0044772473b9db63bb410a89671dbe1cec040800100163b640d581ad1dae3b9409b8d6519711cee76d8eed042a049c4b38edf032a32945a990811de20a2414185651dca2d2c90787130eba415c0e7421581be2cda093cb37024e259c76f8289042a3b945a58b550e75049e2d781271dd2032c57a8b71993e3b9a57ac03715e9049e5b8812696cb107463d41279dda2d9476b8edb03663bc42b28eef0ae22c14211812712c12dc6776848916ca3b5c0d58ed9010206544b38edf00b23b6c07181b11dca0a248ad915503663bc406580c908362aa432a840919aa16bc3288ef2960b2c147774b67849635425b2ceed1db612240718b15166d09161228e5096ab43b49074b4b836241ba57acaf512ce3b7c02c81952232020476c81ab035a2d2a5a9c9671dbe06540d981b51dae2cfc7724b4b933e3b925a0c26708c60d546414b3f9ce23b6a06ec0dd166d1cee0d881ad1db61cec76b49c193823b9259bc8311ca12c1676d8ee30286092c7284af59dde050c76d473b8e763b62117c22f1dc52b2e24383a9089118f61198ee088273b841238ee282473bcc32b848d01ca16bc14080cd082618f476b8011052e3b7a008c1a500ae0c34091915b0df6463c008821e8247002c00681228c7b105c31e4ac9a1d601aa562c395107d051e76d8eef028e159c27a8ef1091606742a54a21853a32a4653802701fe2b1434d8a210d7608a2562c027053a173c4e082289553122c8314a899db639447778a7f8286483a115cee304563b72528c5ff04cd08fe11f8edc948f017407580ce9473066c142821a843b43ac10e4a2d842e43ac9074a0d8506122402d80e5094a127c7788eeb01063b6c0ce915b22aa27b462a4a058022085a4ffc0df00d527f67708245848a3b8a4f6c4231ddd276e18e8ee2939f125c20449c186323b8a4dac5b7092e45548c78405135300541b849a381ca0a2c2128d1e847f08fc77149a19dae13d4778499f9dae41bc8a6499d84563b8a4c4cee1050e03942128d1f12eb3b7c4b3c2371dc5257e77784231dd9256e2138eee918f3b6c0cb819b1db2231c772483184963b8a31ec28d091a106427a85af1de23bbc0d4863d1a8a1dac41845bd8b8616f248ec433123924fe49f8ec3084a408249fc41d08423b3a483c9071312270428c851312e124f6288851717d524ee5be8b5306d62c9a480cb2516f20dac5a84335929a0cd44ad48f781b6461a451cb67139e043c541486d831225ea435c4f90d3521264248f3508d63bb2424c46d08ce3baa423c199024120d62448567084612fa0b9c04d0d521aac1d9817286170754185483381be10bc25f90c700d11f568e284ba858b01347244189858a06244da47ab81fe05c23bbcb11168a0dac5b4473f803a00ac1fc46c58b06455a347c2a90f55199681d9097206112a62548dee840b1894102462f8d42438a2d3c48f2205167e0bf81c88b370eac247840a880f384c23f42f1805600a417843138a7a356c29b42f984a600b40b78d3883b318941f88b4083030b6c08282f8820f475434740f58d4e1aac3568add1c8a302204ac0df01ba3762044c1d503b20bda036c09500da1374044810d01ea143434e89670bd220d44c840f58d4e266a044c6a70d5a2b8435686a90a1a144449d80891279025604a806d0d4e1aac34e810701ea25e2083c13f028235741258c74812b2fbc355806d0d4e2fc44b88519131217a404a8bec81eb144c4af85e9106a25d204ac6b10d89022635686a7128617a4435893e80db01b41a6814f069a1b74705406d80da022403880951c921aac35483f90766)) (q (ReplayFast.packedGroup 6 0x48603180ce823f00d4564411b8912107448b41019dd23b7c5068ef313462cda030ceef085e1284030811d052e033c080800f023a3b8c08d812f20de0c74096411b82363b5c18e872a82371c3408d8ee52242069439583070241046e18c872a820308ac01a80d100d503e614180dd001e04748c4918f241e057c097906f060e04b2057ced7034a267a054c5870b59008686c8ed8802f0ec448e40158756102a008c19d21f1003e0108ee90ba63bb4008800f1de603e42e080211dd2005476b801701de3b6c0cc8b151c9e2d9c728400f80423ba40548edf0b6e170400a8ed7002e046c007401181523b7c0108ee9002a3b5c00b85c105363bcc2db801105323b92054c297015e3b6408080ff002a3b5c00b80ef004e32a465385c1023e3bcc05480f904520c1c37d81a514423b9208fceed0472394401082751dd103e60578ed90052009c04180f91dd503f630791fc81f3127c307826702de118a007cd01001e102a057c01502a22b6c676802181fa03e400a8ed7015e0c34772829901fa17242df80af060e00a400d8021004e04746548ca70e9e0e2207eceed002a3b5c07e811b83323b6a07ec02901fa005408d8e5120de085420c841b1dae03bc41b411b805208fc07ec0151dae005c07784850942126c7788eeb1dda069c04182151c9e20c48378e50815f005476b801701de02bc24284a109363bc47758eed034e020c10a86fa81f3172c76f40af9dda00a408d84190b5e005400b82151dde20c472880f901fa41bc2178ee10e8241fc05790e50e263b7c0348005043d03e6777801501fa41fc837842f0e2603e208dc0150836046c83f87131062394408f8edf015e3b8483780f981ba483a057c11d1952329c07c829123d221240578eec823f20c4728811b20fe1c4c3a090e50836005c0af811f1dc202ac07c411f8836005c08f806a82bf2fdc08fc005042d046e4188e5101fb005476b80ef20de047a07cc28f002a3b5c00b80ef0052008408e8ca9194e033c52380d11ca23b6c09b819902362db483f808100021c4c76c806901fe040411a40b1845e3b7a057c4871de63bac2ea8245015d0056058801505363bca00ac0b1002a0a3c7704015802a3b7c14b80b0802b03740af80b1019a03e476c8081005206847788499002a39440d18ee901fa16bc11fc437083103f606e80fc834703742db80fd8f5208fa00ac15f00b203e476c8081002e456c8aa91a721ca03f477485b7002a0dc207ec15f01f23b6404080170162033407e80fb005232a465381a3046b106c41241a3a10232ac2d7803716e1068615b80dd166e057c02c80f91db2020400b915b09ea3ba44ad89b482bf02c405f80f91db2005c01080a7034606847788ee518e620c414e8ef31ca23b7c27a8ee912b6347a058cedb05423bcc15b80f91db2065c14f815f1dd60a847798021023a08d406780d101623b7c02c8081002e03bc01480270e22469c3a5876f0c7e17fc5a0429f853e3ba411a80f91db2020407d8017005216bc20c90870836327c21b8eef1de23b9c776873b1ca10a7e1508ef30042047411a80cf01a202c476f80f91db2020400b85b7092e3b6c0cb8d0106fd005600a840a82bf0a8477984930042047411a80cf01a20a7c77280b11dbe016407c8ed9010203ec00b80ef05763ba4095908707123bc41aa81a3220a057a15dc2a11de602c476f85b705990a8607e80fb1952329c15085cf046a0e543288655023a03e414f8ee50542183c7758021019e034476c801701de0c841c4838706aa0e2c15d8ee105621e0486b815f09ee3bc21cacca7195203ec07e82a10c1e3bac2d785cd059a3ba2150c235053e3b9407e80fb1952329c2de82a0859b008408e8235019e03440588edf01f23b6400b848f059a065c76d42cd92be352211ac5c1046909868aa8c54846b08d44638ee2846b12140588edf00b203e476c8081002e1c448d3915b0e5e1d2c8729155046a098477982cd09363ba477685b7135212144f68404859b03e476c8081002e12140588edf00b21c443a5872f046a0984779915b22aa03bc0138eeb059a099c1aa815f1de2128477485b70756257c20242cd9dd63bcc2428081002e0164397823522b646248aa91a70ede17fc6c882cd0a4e3bc42508ee91dda16dc1d5863b080a12c422442cd890a00a400d844d08960eac1d484651dd23b9c1fb841b086a2a22130c48501de009c25184a5093e3ba47788eeb0a4e057c1d58260853f02c476f805901f23b6404080fb002e009c1b481a1059a170414f84850946129424f872f1dd23bc477582350a4e0eac1ca844c853f0b3407c836901fa03ec0138ca9194e125414f860d11f11256166849501f603f43298ca9194e13dc2e7c60d0d35125616685c101f23b640408017034202c476f8059005203ec07e84950e5e08d41b480271952329c77885cf1dd6149c14f860d0bfe1a6c22683ab09f23ba22e7c60f0a72118a24acca9194e173c778849509223ba477589fd10d5174e2448eec8b9f3bb424484f51dd1171e2458eec859b0b342e0c2151dd90e562ff829e859b3bcc07c8ed9034202c476f80590102005c15b871122b61dac8aa82cd1dd216dc1bfc63708150b3607c8ed9034213d4161cef11dde351477642b781f603e424c84971de2421c774429f86ce099a058c9db016109d6119898884c311341aa8a508163) (ReplayFast.packedGroup 6 0x188489848418d4233ba41dc69b06ca376a41bc9e91c4920d6309829b1bb50c4663b8311135905560aa8d3c90631b741d145318a62127454240118aca0042157c48d055d1a4635f850111721a4434c882290571a843518bfa904725f450f481d8da61a6c26ac4d509a600b23f9c48d0cae12fa3bcc5d514aa1de23d7c49f17b91ea604088408023121c071801110d11e565c48bbb079a2f3a32fc65f13911cee39d906c8f1707ac8af4785834224b408789408a1730342858c3a8f0306c409647798066036c09e80668c7718ec6898c548edf0cc4856476b8d321324265837906051d962bd91b0864f04a419d83268e9f023489791608e931a7c48147418b0a02c20c4c18910da27d40848ab4820704ac081473b94de22e2345c68b0eb51cbe4df810f16211bfe02785ab11651bee07082ab0f0a073a345d12d1189197e32f89d0830b2a9c0c246778cee1e540858109156519de4bc892f021e250a1adc36b06b5197e1b589be8ca70424231867b14bd193e16b8a9c8c9b261c4ab81bf1259167e0cb859e8643065c190463f8272211a31ec19923e9166607188348047166401140198b32006231dc48f1c7d18de2338aca8c1b12245b2460b868e46622ecc6d118810ace0698d82826b127c15940c3826a030a2eac17d18890dce30a83728ba706ac86a42af81c20aba2e7c3b91ae914a60a185288b9b006c43145c98c26128c73b459f81aa167a2e3c3511d051706896918f140a32e21fbc04d076611d41fb45bf84923aba2d3c3970dc5167629990708aab1a2c7324123824624fc2138423083e3b02091c1230aaa10b42148ec68aab406c2178ebe8247048c80e454ba4663fca296c69f0df2428c3e1884b214219c440e44ff8d3e218488f87ef0ce246c2255c88b0d91126615286350cb5125e3108d34892b1be449487c30cee1672249c4a50c9d118e3518b0e85b7189c8e341ed8d5248aa091c1232055061608781848077314c62d862d18b1001e0ea805904d600ec03f8769000e45c43a286f7061207b416d810514bd113635086a31725112e30984438536194214ec24d04530a74114441385fe1a34367440b8af645e2204c6a32251101630c91c68153185c054403d807a0f4c3bc808a87ff1a9457d43c583d6205c3c5865e872b1a942ec437f833207221aac13f16d50c8e09f8b48864304f4647406380c628da0bbc17102ee06bc29b40ab8a361fcc3e991070eb6100c05a80ab03910c761b58b5c863304fc5b590e916910bde0b7848924590b3666b8c548587020c2d342bb844217b215bc5550ae10a86302913d06b10a7e37582348527281c7c140478d76089c85b832302522b1c34c86930d0a1a5c27f8501144a12840da8417019e29241498071008e093214bc9d90b450a46015825f04ca0a6c43b4275868e0c12122c61f1b4908fe1b581bb0f5d08d63688e16845f06ec8eb4047808e052a115c2010c81069e313827e83430684085810d136106864f881091561067e4c189b2828f1bbc1cf4123927e10ac764411d8af620ea080c44305ed03e636a910f070902c631285ac815f1bb489840ad8e6a0452030c6a30a5900860c1882a801f038c64d400d92ea3b8c0068283048e3b82006c831015e018400780b501623b5c00680d1106239444248eed1db63bcc2458021026e3bc476f8ee3158a3b547724061801e0c1c0308edf016a02c476b800d01a220c4728906f21dd018618380b501623b5c00680d1106239444ce8edd1db604dc8fd90f68043174c77488311ca2122c2468ef11de61754030400f92ea04040588ed710623944007811d1dba03e4389875d015a0e2c76d819911ee208c0bd8081004102b64188e51023a3b740ea800d01a2040407c870d2226085c1838b05043202c476b80ad1c7a2dbc0cf8ed8823b090477140ad81623b5c00680d11062394404080ad1db212ac877410192ea02c476b8ee5034a00340688831167e394206ec5650a9502c606e80b10202201c76d8eed023a3ba427a8eef1de206746a2411d8202441c06e8eed10623944212848919aa31542048ef31dd616bc1e241018e1a03e60068edb1dda03444188e511dde10bc53f40dd906202be076800d82023ba400680af0942068477840af82023ba4031811d015e416c77240af801a04040d38ee8801b3bb405781011dd2018c20989671dbe0a0c4188e5101ba003c08e80f91dce00dc215821f19561c34041800d2226201c775821709360c1c82d8ee5061a3b5c0a3812c81f33bb405781011dd2018c20989671dbe0a0c4188e5101ba015408e83b101f2456c0418eeb0936416c0678ee50536048c0808ee901063bac24d8c9e81f33bb40808ee900c6104c08e80f90456106482d80cf1dca0a6c091422b8826259c76f828301ba20c47288055015e0404774849b1dd6020c39787bb09420b0a07cc8311ca2104c4b38edf083603e210fc037085627fa0d3c1a503522682057ceed0b8e3bc420989671dbe0a0c06e88311ca2069c0578ee502023ba4031848d18e63bca0d3c1011dd213d42e38ef082033bb41ff841312ce3b7c14188311ca2037408e89a3020210942448ef30dfe16bc14d80cf00be3b5c0d381a3010621c44488eea834f06947728ca9194e069c7788b35042b198c84941a380aa318a0d0cee3118e069c76b416f884a27fa0afc1d5006a27fc0f887650e29))) (q (q (ReplayFast.packedGroup 6 0x4dc78b84211e3124ce4998a4b0a1e24da34dc68d044e105c65d869a930f05248f6496d99b61cb41c44963a1560fca4b0cbb3171a12cc5d1495d92c625742598960921f3ad420e8eb690eb21d4487496b92da261c258896a93cb282c748439d93ca0e747b88e6092db12bc25a896c941b11544da413b9f6e04ec7a040c597962f8460480c5186d243e7fa890f1d5d282e7d884251f691ba614d825e868b0d1437483a2940f288c7f0429d85fe0b8c14e4a0581aa43fa500c62307be375a4ffc033006200324edca8f1769217e06d81ce873b10ac2108f52853b0a741ce454ba1960c121f6c54b13b6217c75643dd87ba0fb243ac8751d5a108c7544875884e21d24fec1d5000e103a4f8c697078127b62578be093b748bc20e8ea693b30f3424ac6a30929273636981ec937f245c4dcc8c71a811ed65d68c5114ba1ed45ed497790c236543f78d6c81f303e44dc49758c562e9207cc0f912d3177c1f4cd731b2903e61f48d9501f235ca1f4d04d215625a48b98a75162213743a4426f84de2c220fdc50d1121072e27683e903f6072a1f6c3ed060125a652b8b2492cf0f7c531495b8376239a45bc41712151e1645b88f923a11d965ff8bbd0eca2e520d0c785034225da4a9c68d133d250e346899f081a2352160c2c10c42202a4a0c72b0499246e071894091ef1ab46d2476b8ed613aa0e8c20903a1202e13f872b1015239e4e681c314050fb634c83ec91a316144ba47f381ca1fca06ec48b01b9215607188548e67038c39941d191a20742415c69f10550b0e02d82c290b3036c42c42f7884a0bda439c0e11471003e0ce800e81bb067406e428b8516347a42ac48918fd1cce0ce8ca28283050439945cf8d6e173a426c8f706091ed625890328d7b1bac55c422b8456144428689528457255428c8b5a81f308ac30580f8844f1aec34b822711a91a3e15a827e8ce7069c15ac2b504cd08ae07c822b0bd2191c8b98d950a321acc4a64503a0423f6c32b902688e321cc10c4331879a0f2c4b440f98bbe179407c4329a09a16820b6c3cd07962cea07cc16d065e03e40b6c16d11ce36520ffc50d0a3225da0b6c1ff02d9089e20b85d683ff03e44ad91af19b503e616f86bd0662089c1928329036203e4320812b85be1af4198822706521ab4095891b06f105b62f486470ce611c43da85032156264c4b3868f03fe0f34594884d02d91ed6286868e8a07264c281468fa156264c5a28a4d16221a3c5b485039292250c1a189b51c72105c28144718bd2191c855847082db2c4c0b6837c83ff1acc361884b10aa07fc3da8a61137e2e020ffc79b102e46d40ff447188e218a628686288ce717a432390ab0bea11c688f86730d662c64588847116492746103830493930de418249c1882e267a1f6c3ed11a926fe1548a3d071d118e88f86730d6625345888463137d26e658c8d94936b0d1c4884517a09a145a1f4c3e909d1083e129802c83ff2d148188b6883a30744275820f03fd163e2c78ad2929706d471c4949840e43c228bc94b0a12145c4a449b38a1230b24d8c16500591de635986b1163d149e7b28fe31d4a3fa47be8f310a4e1de24a5c94b0a222c1a4d5c4c3229d26a660185111321268e60185091861077e0ef8aac933b2c5c2848b0a92cf2674592493d927a259a1ecc84906020fa41ec88d493430c141038910933f1a64172890a8a0706d40d885028f5714341e48c328a7b043c0c541ff83fe101213ac20904e9131e26285370a7a131c2ad87aa933b2de43328b5093330f245e94993868e2aaa4b9c5190a1a25ca4c4c02d122e25f24c1c4d112f1260610486408cbb1aa436885870cb925e635f8af892eb162439d4967930214244b9469b898a1412263c6ab0da6131c34d437b864a0ca41bd8c96808f0cec02344df89be26624afc54f1401256e1bb83370bc5248e267892292870d341a74941826226e227ec50309fa105c709493f976e191e8268afe8c8b191432380ce863b24fc576893f063a2cc249fcb3906d62bfa497d11104c91ff6350913a8a5f1ff4297452d898a14b2496c51722e524a60d6818c87070b241c1405380a63a5a348c0530d212076029881c9047014c411476b80a61daa2e4c0530b91214602988508b23014c2c8492380a6296a023c053008d24760298cbe85f3014c17c491780a635a21c1c053070524460298a529207014c56848f980a62a6a47bc053158513a602984e891ab014c50548d180a626aa463c05313250de6029837885db014c17643db80a60f6a422c053108922e6029905a916b014c63948a780a64152067c053019d00b6029802c880b014c81c42db85b6101401142358d5a08d2448c7f11af1118e288846291172a2c5e8488789ba297a43ec3cf108121c61f884ea89ab014c26a8cf5005921b634d84e780a6139a435c61b0dc5218e2f983fa8f1b42f42fe43438686051a1a7c6ef074507461a78302815f187c05741cb93d20c0a053c1d1014e072a292d1130e1a2fda25bc48908050d3e34c84ea80bb189469a405380a6017448885e911a905b621e8cb480bb2eac49185fb10c62eac02e80530a4a0d2419e88b5069e487c0b6434f914e014c46886a1096e21f43c6834e90c72eac2f985f10a49069e04e81a680bf06740e4405d90c6017c02e814d110d21a66028f4a90c7017c02e8abc909313ac34c8300908f) (ReplayFast.packedGroup 6 0x1ec53682b5018a0c1410383810b9a076a112c0c50bca0ad427f41db84120fcc2f2893f03f206c4709824307390316182820903ca076c1d1807b03b629b41828209127e0ad41c080a50c2a0fcc06290112002142433341db80f60c14104893f03ca0ad41c080a501f20c5c30a83f30652400c8088341044a12d40ed4615840e07e450685970b9b164c48845978c321ba430943179202150c18b455785fe0b8c132452787920f345ea450987960f345df44ff9ae60ca488f437986f221843f78c59236a3132189c31308b226d2271d117169d12a65e58960873f02a430b88f910690d0627f89d9178102961828207068202921cbd19d12790d064a18300814b04ac05241778b9a04b2052caab23320294180868d02ee0a7637386ce82ef01ec18282090602081c46a82d30d2607e405286ad02ee09141cb8abd053a0d021cbc30105ca1a3434c8381154a174414e890b01f229f4536852682ef08240bb4379a22e2d0a195c6d110cd0bbe536803b1fd50ad64f483008527404475c8425201502968cc80a484531b7c15a880a82ef17f434689c0814b2aac1958229060a0c04121820711aa0b9434686990412079403d82930bce1b3c11e82ef133e018c1dc81770c6202941bc42ef87022af455285d1025a02f404f839f072e0bbc77b89eb0a1e27521cbc39712010e7e1c084e309520e5c4e54293920e0a4a1cbc6a10df21f0c1c082df1c6615f449d8ef714210de61c083351dee24c21a1c6990d1a0b944bf88d4868303e419a894f131a1a8488b432b868207e4103891100521014180832b09d50d0617f91a30d321a344e4897f09d508a68cc8228865f243c75c42e185c20a4446a427d863a3f9a114c305040e08a4180827d0d1a1b7c36742df8d4245aa114c305040e08a40fc8911053b164c1808aab0d1a06c41dc899e84fb1b4435683010d321a3434b82e111aa267c1dc883484530c14104820703f217f4356822911aa165a114c4cf04fa17f20d8c6150c86184a0a3c95305fd01ee0a3834104520d3c1a182b9015e01ec0a681b1047a25b2114c3411556051c19981470cda02bc2fd88370be60a7411481e50bd20e8c6b9911f05be20ac42d86f90f821f0c1978bf51ae2311a197ce03180e38cc4d94229828e25244da802b015e01ec1a090830bd20cbc114824d072e0e7a197c0af028e0a743368949136a0d0441b85f30bf620ac03d85e9081a10ec1cd83c305460cbc1bc8c5b007620f21bcc82b05be1be43e187070cb6268c72b862d188d0cbe37c89a50e0e316c01d865a85bf302c2848c38853b27bc0a3834105be0a740a38949136a02bc1a0840d065e1b7c864432f8402051c4a489b5015e01ec1978556853b02bc0a3807b06820a7415e85e912810a768418147129226d4057807b06820de414e839f8d1a1a6420684fb12960e7a1bcd0830d1a1a640a38949136a164c36880af00f61ab436f883507720cbe1d9843a853b190405783410bd20a720a3c34106020de41978207028d1ca6121843a8aaf164c2ab469b8c5a310a2abc6130536433a263c50b133511f61e78c0887db41dc62643a398b2380c6264379815e0d0417f8cdb06f201cc4a14379815e0d0417f8cdb05c60de412685e9126d0de615e834105721cb417f834585c6097a105cd732141051e4a180af868202bc095c243060902be197852b068202bc3498e250e520bfc11e8344815f0d0405781470256082c182432b87621a3448541478dda211a057c147065602bc1a08147109a007c014837907360e8c36f8193125206341c48aa1017e259c05143798682051c426802b156d09f601486bb116d051e1a0814702561bb41d1412b86820c0426082e50d1a1a641a089a11e3604aa0a3c23d028d08964cc8bf883b72fac1e48bc6828f0d04182412b828e242a057c341015e04ac1a74147882e17f2095c23d015e0d041a7812b057202bc1a082ff12da155c0d88d0c82570d040a380af8682076c1a08f1b0cda04ac05789810bf904ae09580af844a02bc1f6422584fa131c1128341082e268213ec22507da0d04182830104fa0b943fc847d07720de2112c66d044a0fb43c686990d1a0b944858949136a1a6c1a08a010bf908961f68341044a081c18088d513de0804148422593de1aec1a082ff0d320b8c27d8225057a2ada112c24d073608940da838887db0d0485683ec825704ac66d47819e923f941868fb487db0d0478d878107da0af415c866d06821ab411e85fd0e5a0bfc453868d1bb51e061f68341057227bc35d82bd0d5a08f417f86991bb50fb633683ed098f131c34dc2090bf9131e1a082ff049a0b8c49b43ed898e0d0418283010ff6081c1f9893f11aa105c1f644c78cda0d043fd85fd060a081c0fc822d06020b9434b868d15560c1441b84ed123a131c1cd88d505ca1e0434d493784520e6a2c8c6bb0b22175a3fcc9d100c50b7e66d82df02521fe2491c03705ed1fe635f87f88c77394c7678ecb1d9211a431d46f58dea248c216842f1fb1248e75084291d391bd65038ea28db7065c0cc86db21ba1bd2394d0ab120e1ca2487d0110856400a210c5870c2e17221cec39d121e10842159008873b400475984251ffd04c6098839c8b2f1b442c68596826324dc7408131143d165e2cb89230059282e8f1844a926f04cc49b8a0a943f395472c4a0b9e4a10847934937827a)) (q (ReplayFast.packedGroup 6 0xcba0bbc93302ee265c83e895882ef143c6064123824601340c9416d87020cbc3bb89010fe20f342818be2828f012403e412b81f22d645c39031165d029632f8777014a078a062c0c512020f343bb40c5818e03144b98462818b0cc41e5816d079a14640628b5f047e277a062c9b71606251c1178aee814b042c19a402b95560c0405289a1003e1a3434c802b018a0c14100812385ca064c170818d014602f40bc40d787ae186422a847a818b32d42a789a1077213ea015caab005501ce06689f88057268406280a50056048c0398265003e00a40158877028e116406b41238bca0a5a06bc25f017e032405188ae818b0314052802b00e621dc14882010ce50316062840d018a01cc0bb841701ae06c4091860b040200ac1148412824701cc0628177082e035c015826481af0eec6c886130bfa1b7c6ff40c580f6031407c80730702035c2fd85e905dd035e0628073025606c42f88963018a01cc09581b10be2035c42481d105fe07941218123033d074634c89f0836301ec07c838114da17f401d81d104ea241c80c412b836208b418240d781ae17ec09541ef83de00140fa412b80e6035c2f385f10766212421e80c500f60e04103829302560e72149c38113b62e6c5d4862f200a0f3c5c5420780f60c740958122833f0e645d440d787660efc03980c501ae17cc03d884901f229b44158317040d035e03d80f914da0e0406b803b201a4054802841d12c103160398593018a184c36f8dff00e6164c06286130c3624540158ab7014a364412f80bf003e028c149807b0052032445784d307820f6420d85910786148c21c824d03ca067c83b822507d9067e0f2819e852717f40d8c01f00521642062c1b10bce0ecc10a85fb02562124091844d060a079406241b187660ad418240d7927e1aec2eb8239024501ce052807302ee06c44d083b101ad06c64d0807302ee00ac1dd829323fe0dcc0d882978402182c2fc82c0852701cc05282930b8a1922149c3bb003e05dc25184170346112c30d80a30325085610480a882ef0ee44d0407380f60e0403981770172085430f8292842b05dc03980a5042a0a5c2f38648852f17c406b89d107ba0a5c2fd83f8852f00ac01483b70f0a165a06bc0d70522268210ac07b070205dc05c80a500e61ab4378832b2262192410a8479032508562c789a082ef01cc0bb86ad06021a4c10a42938cc644c20bbc0a51342115407c84530052192457e82930bce01ec1c08a6d0de205dc898429382f211dc0c741778d2618cc12182fe80e701cc2fd817684df2d345ba836b163905de03985f102ee42a41f94177874605da0d1c0bf018219420bbc3010d321a5c0bb407380e60c14121814e833f0e0431d829319c227fc80582cd201d05de1e089a080e70c4c03941478b2606c2039c3a304de051c039843904860bfc34c8697078224420a3c26f0be601ec85585e908360e8c21d83c3061e27441fd83b5074a051c0f2823d045a05dc48586af098e0e5c0cf417783ca0e04149900b201e404475c8fd51f820a0c06f8083091e31540d182f70f96065400290e502ee21a410b429392020a5c536426f80f642ac1c083a30172241c13782930486152c17f80bf06890a4e03d83810d5a048c14983f3211a27442d283f518260ed4536820901f20bfc346839e8747029424f89a100520e8c2fb85e70ca21924064845902f206321d1c30513420ecc15a4329910a141214bcd73052d0c4e4a98e28856b1ca449f8243024509f600f802b23be2074368845e84df0e0413e424598163bfc60340c597362ea483a85a31c660f3c3ca40a5814a264c06241f99d7a40142159014818b466406241e3920229b43bb8341079a13943f687db0f86214c6b686c2818f14242938bfa818b031c2fb85ef018e031403d8381014a274435681e3048a09bc30f89b50da602e407c844f19e629b44d6863283c701ec15a80c7065217e449f83f310560e041d180f903f229b40f185091c0a0c4a1d1c0c5018e0a7e356829e8653179406341f981f229b410340c7814a274406381f9041228044da41f9814a0314063826f056a07e474183288733380c83b82df17620f342bd8bfe865301ec07c882b0076299c62d8ba5170d07e62f3807b014a031c0fc80f9056a20ac536820701f20c140f28e0318b107e64e88a0d0b1a0c140fc8596818f36bc0628e83018e31348268b2483c7079435088611c0641dc3f781e30ec90c5e07c86a110c21fbc62c8c0d159e2f92063c0c7056a0c5c2fd830503ca1a8443087ef20ee0b7c71986710cf22f6488f832909b20f3c1cc917d17b24134580439993ae2f6435a8b02862f031474185fd018f17a415a85e7127e0c140f2831707321434063907687332c448268c0c868329b42868329a09a2c4218bc3410a1241da062c0c5235e155a189c6ad05fe1a64346892e818b031405291430d6e1b7c4d086d10d5a00ac014801f0b26133c12f8313106a032406683b922a5031615a807b060a0794104882b018a03e4536820710c21fbc77e8c58818b0314052826f8c2a0c12103cb4f16460b7427140c5860a0ad4062820903ca081c2f4882b189a21843f790771c662f62112d04d04dd081e06281db8bd20fa2062c3050412079415a893f044a03144158c5910c231343f78399181903160628305040e07e405281db141a17340d841db844a) (q (ReplayFast.packedGroup 6 0x13bc412421183ba00ac10842dd8c5a334a169c6a51155046e236906702350b36243846710350b061b08eaa857700dc0348a9501b63de204dcba901362e3a15bd1df08b5009e013801b0421040e35483df07de1694463802d10463bd4081412393aa048c50141d98d2a0764202410385d6040a15ac6b905390a8662c8c53053f160c7ac4293941e0a4c56a429787be0fbc4634293821e2ff2148c8f908fd0a2e525810f134d0a260f5839484ff0e4c4c242758b261cea136c09b0a8109962548c3713da2eca112c1eb0d42089211fc2e90575040e2688102824304a42f685551a1a2b645378415024108d6368886a845f025c0c9422b87ca0fe20e8c1e31b7200ac0e8422784e61352112c861146a0b7a028d0ab00a1071e07181c684330974016405180a21fac1a6852b1b4617d2028c52b00a10856440818c840f1a840f5826c83ff1b0452186b322e6018c2f485a083a307448268af71461067e1e6819e83c708041e184ed03c607fa100c69f12ed078e6ca86b303c507fe0158f01148507d62bd81eb05bd077e2f481de836300a44c14131861a04c20b7d1a9107504de07188f082630a242e040ed844a45ca04dc3cf07962e6a03bc07701d901762ef85f30136089c0ff86c10bde1bc40d881310c9204dc0fa862500ba273454980b91b96443c1ba816e83eb25a40ff8227013606c409881370bde192427684c50d7e0f841038a730172372c5128cb2826f04dc0124131826206c604d85f522e504de5d383f10163094c274409ba15645cc04d80b108a225a2058c1ff0bde04dc1138969036245cc10a882f040202c460981f4842b1a7c37c8d950e0e08620fac6250d5204a415b8c9f0d1e025c34841b192d245cc10a882e826f1b444b481f5044e17bc0548969026e089c2c385ef0152185c12b822e826f161c30b865d045604dc219895f036104de6098137196a37840c9422b84aa0f6c115422fa416282c68d8192845742342c386170326063404b8de107ea364422583b5019612944ca4229a2fe11bc3158bde844f42ac11341f58152161c0fa4227805636543588a1315ae2d1c60142198d621ed45be421586762b1c11c8e4c84130b9c19341ff8be642ac0ff4207898a0f844bc83f107c226fa0ffd173105e07fc4b4833904922c320ffd0ab22e61b042a1896922e607fc4174201825223420ffc339069d07e6094814883eb0f841f889b88263161c05483f112d20f84463813083c71cbc3a441d19e023652083c107190d072e142838d0df507060ea800706e106c615b8a0a833f143442741798da221b2031c06322e505de3168f5882df17740c7416d8d42219209bc25f019a282a098c6d11a8104ae23e8be0824712d425889e0810f292c5df808713e5031e4b5895c818b00d40b7409b975626a2015c76f005501ee1d3892280c7365435886b31339014628b87ea805701442f7807b0056031c031834914da240402885e50135018e062805100c61bac03d80c7070200ac1a48c4d024608d430f812b18b22f943cf87cd1a12452421e8cb51845048e0e088f6818b0144031829f01f1018e015834900f6031c1a3806314da0cd4496826e80c700ac1a480631876018c015807b018e0d1c5ba8b4d13162c74359866520620b743ce879b0f2e1eb418a81390721018e0158349018e018c03d8347170e2d644cd8b2f03861e64818406380560d2403d80c7068e03142898063127d031606281231df22532091d07b0cca070c4a840c5a15e2bca04dcd731485018e2fc805180f600ac1a4806301f2026c536805100762d6462c8b2f18a60b742c182a080a3177c028406380560d24091807b01360e0402885f30bbe08542c3861700c600ac104824b046e091c1e18349068e03145368bb716b2314c4cd8b87165e0b7435a813114ce0d643ce879b0f2e1f3c3d68315072204dc0dd81390862287425881a717c904c61548801071e3ea474d8fd30f62037c212870705162f22091cc5b018b25a4028409b80a208246de405180a201ec0158349018e048c04d81cb18b629b462680c514cd048e063807b00560d24415809b16b22e1c59786d70f4640c204dc09b07d1031e01582411b7903162708b86813717a4028c02b069201442fe40639c262b9430940518056092c04d8063040200ac0288247034e258a031c051013600ac1a38241046e36f418190ab07e6031417286970d1a1a641f280630bae2bf40968500818b0b8c34b859708ae048a028c07b00560d2402882011b7a24fc1c0809b060609a43b585af05e6091c11b81a7018e03e406240c7840200ac12382370c3609fc04b88d5044e105c09a81d0818b29b40638eb31f423ef47e88d3103aa0a0c238405180a2026a052cb7705522962028c76b00560d1c1a4807b048e090411b8dbd070224fc028839d066a0634552813080a336f4181893f0b8a089c02880990702029453680c702ed029637a8381014a0d040b6916c814b0cbc0fc81ff045624cc32b8800813700ac11b8241048e01ec1a483472156026c1f98dbd127e02941c080c502ef400c759842f2001026e6de830305a6026c49f80a501f220ac1bc409b8d2e1a3434c893f014a0e042d786ad0c3205dc13f809b11aa0d0c43b85c5073905de30c8381127e02943198835127e0294415838102f218a40bb41799f823f547d1828303aa08640038f0f07ee) (ReplayFast.packedGroup 6 0x217c1c5838d1f5a300434040ef890e3eca047cf7501ba3a440188fb7000209bc7da8567024e050c387871322e21d742cf8f5f01de3ebc181846508d2023a077c0dd1d223edc018826f024e1c3c8b88fb508da0c0a06ec0e71e063dd406e81831e5d03760738f031f6a03bc7d7846d01ba3ec47db8f750ace000413780d1155e1c7c391875d0f4a12e405a8b6b027203de27a8f4081df03747d88001018236a46d583b1086a0b7a06ec0e71e0601fc7ba80eb1f4e3edc0008fb501a236a406e8faf0092046c23284691f660ecc2988a711b7e029c2918f5f02fe065c09b815d01de03dc0bc84f71e8104de244805b0ace1d343a581590f4a1c443ab8599054a073208dcfb51eea3edc42a87e101fb45c407383171e0503767ba80e71e063ed423688550fc6455462b40c59ebe023e6e18fb280f3039c7488fb104de034401b80690e1a3ed4008d1070c1900067da8fb9000215847db40019f7200047d880791e063dd4008807f00b63ed4245826f01a2023c00787df09721194234846d02363eca047c0111f6a122c13780c51d2203ac7d382851f5a03743f187e122aa45c40478c551f65023e7da80d1017e183c09b808d1f36077469380fd04d20d8c193808e826f1194236811b8f5e0ecc7d740dd84de3ed406880c11b5212e425f846508d2195413e8fb2818b06747da848b04de034406080c50fc6202425c846508d211b47d98faf094e478a062c03104de462418e401180b63ed4245826f01a23eec7ba80c51f660eac23484b900221f8c3f0821f19a208f2062cfbb018a3e9c0758f7500b609bc7da8137023620643ef880701b9046e7ba819d1f6a122c13780d1018218d408d8faf043e1f8c40484b90a92119429191e2843f09bc8aa89ce826f3a440188f7500fe3ed4137800f0e1a0c72062c07f00b63ed413782870cae04dc7ba407980023ec47dc80791f66039c7488fb51f7209bc10f80c51f5d087e24580370cf903160268fb301ce3ed410f80c504f216ac10840c59d2203147cd421f87563ed4245826f245901e60748fa71f6a122c13780d100f21c3438b91070f4a087c25c87f3074a11943d78fba80f303a47d38fb5091609bc06880c11b5201e425c84bf0fe6119432a8fbb04fb473c3d78aeb0b8609f210fc26f1f6a122c20140799eea016c7da848b04de1f8c3ef915500f239d4007407981d23e9c0738e911f6a03041438fbb0c1e01e422e83a518ce200a03cc0e71d22087c7da40019f6a3ee4245800100f23ecc1dc82ff1e06039c0748e911f4e0a1c1828fbb0fc61ebc8c4821f88ea087a17fcfb91f6a122c195871d0e4646243d283051f4e03ac17f8e9086573ee400080791f660ee41958e9101d63e9c7ba82871f761ebc2328302865701e47d980b31f6a122c13780d105fe1c3438b88070f4a1d0a193c17f1ebd0bfe7ba803104de0c7203ccfb5091609bc03c87e30fc246248b882ff1f4e03a40758f031eea3a44018831d824e3eda17fcfb5050e0bfc7818469062f0c0c7ba42ff81ce3a447dd8fb5002e087e10f8fae80f309bc7da80d1097211a42338f031f5e03a47d38287062d00067da8fb9091601e478180e701d23e9c1828e911eea3ed413780d105fe01543f187df2312003c0008068860b09bc7da80d1097e1fcc32a83051f7501e603c8f74862f005c7dd40799f72067403f8fb5091609bc0688079043615343ef852309721194234831680f309bc02a8e9100f215c4467426f9f6a03046d48dab08363edc217842908463a447d78fb101d6039c1d880171f4e3c0c7ba8fbb0cae159c14383271f7209bc0ce8825063a13c402b8f40864f3ed47db842f1d22108c7d88f750ace039c78180d109ea3d0409c831383320c4c797426f9f6a3edc2148faf085e3a4402484231f620ec446382ed1eea159c0758571061e0e6c1378fac863b3ed4245807f01a21c042a6846508d2148c18bd05f1f650c4e0c18c89036d0c3e05e80bf05da231c1c4430d885a109c7d7830b802e3ec2182c5c503450c0e43f8f2e86033dd474882ff827a3cba165c971037e249a0c8c5db032107de0fb8226813302641f78480837b06f432641778b0605da083c133020d0b2650c8adc857310bc573423b8db61bf2119c6d50d8e42ea118c6a510b64604445414d8d461b5a098c6a51eb219e452f40a78a663462032c249029a01941a6887480cb029c032834d049239f2053c065069a029c124814d1d51029e032834d05920ae416582ff014e092475885b704663a42053c2cb05720b241a6813105fe0194097817b0716362c3e487cb0eba439405382310ace16fa118cead1ffa08c411d8fb523e23e7a17fce35092619140d7818c829b0d34250814d070504c60328131069a32ba032c34d00ca053a11ec639089105360d9814c82630d3424e8383036604c4032814c8263092409841c7965601445904131871605ec1a6849d070606540da81af036608cc09781c7047a397417f8e691cde39b487081310eb50bfe34590e11cfe0c2c73d423d9d2a3adc731830b1ce5071e1a6849d070606cc1c581b5035e08cc0978ead02f608f47458e891cb639ac0e38e7885ef0a2c51342ef866e0ddc1cd83370466313a175c6a913110ba619e85e2841b42843588bac83fb08340fe802c85cb016c041848f22b50b8e1418ed285c31b7c24141bd91ce06f44ad8b7285bf))))) (q (q (q (ReplayFast.packedGroup 6 0xf47da80d90072000c000884500ce1c34387910722e241847d98139093612dc7d8401d807a00c47da8f2f007201fc00180011b4e3edc03e83b3015a029c7488055017a0acc40984650e1a1c3c13490e7022a044c26b84db05e602fc7d880fb1f3604dc17a81eb03ce0a3c37982d1075e01741f983fb0bd217ec00e8ab705de046c3bc904a823713044c6405d80ba17c42f9814f12c903ee2d58262817f3cbc01c80031f6a00f47db807d015a029c74882b30e1e439c08a84d70e261d9c05e8031086611945da80bb07e612cc027805d0a3d029e01e807d0092029c21a8e13215602fa05dc3b30176417a053cfb5007a3edc03e80ad1e5e00e400180fb08ca046c08a87310e7205643d380a71f72158428d40a787663cbc0538dbf1ebe148c2ea8f74823701f401e83b301f6119402484d708720fd207dcfb5007a01f406c8f2f0072000c045871d0e6a045426b811a815b108c07d8fb080fb3edc01e8fb501b23cbc01c80031f6611a4045871d0e461cd43d2811500fa3a4405684230a0e3ec48358249002e3e9c09dc6571f7502b601e80031e5e00e47da8fb71f6611a403e8e910092135c0428ce51f620ec421a8b8480fb10bc05e403d9f6a3ebc01e807988523eda01ecfb51f5e000c7978fb7155e1c7439a80d909ba2d24009803c80633ed406c8f2f0072000c7db80311f5e10a426e8aaf007a1c7400980ac80633edc32a8fb501b23cbc01c813b076200c47d98469090e022c03c872308361e9425e85e50ac229bc7dc403182760ec47db86551f6a3cbc01c800301f600c47dc8561091601e441984651d22417c0248435017500c609d80fb1f6e3ed40008f750ace00c47488049086a01f409fc4f5029104ee7da86551f6e3ec42448f2f0072108c03c84691f660ecc09d8f74823710e408d413b89123cbc01c842300f211a47d9846501b2000c2b385990fca1d740e4859f033a3d7c0538fb8827303ec4f241379d223e6c00187091f4d04b6855812d009a11d41d98862825b42ac6f0411b9bc23c0c1d98fb11e5e01241fa84651f6e3dd443f91c510a903f62118fb681f7106c70983b300ee42ac02488e881df06dc7a040eb81c21d1a074cc5d179a2d22073c46508d20fd40268f0281bb3cbc00181b3035e3d047ba8f5f02fa0dfa069ca95218e0b32068c68d0539031601b8126811f000c20d84351d22037c04740bf8bbe215a02fc46508ea03bc25c403181a6000c15980310e263ee43ae805e80ef01dc7da40bd8566034c64940b58502033a047c46508ea3ecc2438c6a8063038c001803105661c3c38991710eba022c830859f08ca0312001c0031ee901e606c87d5011501de748842f1f6d004600887b8807b11b401e40039e5e04fc7db400180f23c0c073830100f23c0c0738e9100aa03a47d380031f723dd40ce8fb50aca01dc245800104de034405e808f04d248440e5870d0e261c5c7d6875d0f4a0b040e788191ebe0a943d4408f80f23c0c0738e9100aa03a47d380031f723dd40ce8fb50aca122c00086970d1a1a6406880bf1b52078412f816f06be3d7c7d68081071a36ca03ccf2f1f6a000c7dc8f750aca122c13780d10072060c0478faf00f2224c045407980ee3ed4060846508d2478c7d940778006000434c85230a7201dc0bd8001017a03fc1b2817080ef3dd47da80031f72122c00080d1017a15940ce80791f5a01dc7a085470f761d7c0e481391f6d023e2368893155d01e60018fb91f6a01e4399838d1f4e03ac7488c351f6d01e60018fb9033a3ed42b2848b00f101ee02d8fb080f31d5c403854680ef03ec0ce831f025a151c09787bb0ebe0722001c0011f6a01dc7d7807900f63a4454a870d0e261c5c88391210eba1e943068fb109ea3edc7a08003118a3eb47af81a501fe3dd42b385b5059a05ec3938fb280f701e47da80d101ce01ec7818f751f6213d47db8f410ace0c4a03cc0791eea01ec7d884f51f6e04e47a0407b80ee3ebc0738f031f6a11b430680fd0f8901e603b8faf1f6a3a4403c807b1f6101e627a813a80ef3ed403b848d09120c2c7dd40779f6e01dc0478e9100f2050c7ba408f80021a3434c8049011e14041d8830e811f3dd40738f03009200041378fb5063e13d47d88f2f030600e46728fb307660bb4860407980ee000474880791e820c7c07d85d080f33dd4137800320fe1c4c90840039eea0664000826f1f6a034431e880d118a0c1c0018f5f205e0e2c03c40779eea3eb405a8e9101d60e6c7db80b51d2203ac7d3838d050a066c0478f0304de3ed42b38077027e3cba03bc07f140a230403b887a816b066c0478f0300fe00041378fb501a201540188fb70ace050c03c81270e1a1c4c890821b0eba0dbc2cf85b5204a3d7c0bd8f4106ca3312047cfb501ce03a47488fa71eea0e340cd85291f6d01e62b38143232a049a000c26f1f6a03440008fb701ba3a440478f0301d23e9c7ba8567028601e47d78137016a046c0938fad0e260e340cd8d9e826f36a46d5848d0912121c7dd8fb11f6613bc279847523a5046e0478f0300f23ebc0268fb701ba3a447ba81431f6a159c0748fa7000209bc0688da91b5602d409388330e2e195432b87a51f7612e459a8465221616f205ac0dd1d2200cc79740799f6e0374748808f1e063dd40a18fb50ace03a47d3800104de01e415d87130e2e1d743d28305016a) (ReplayFast.packedGroup 6 0x36a46d5828d1f5a436c13b84790b4e0b4200dc0391e0600247da856500163ecc248819d0006119c0698e9100f20f0c07184b90fca1d740e4817b0621004e0048fb50aca038c0058fb309223cbc20d80131f5e01041d4846709721f8c3de8c0f1f6d004e00d8fb1083600e478180091f6a15940ce8f2f000210d47db8e910026023c911401b883600e478180091f6a1594071819d00163ecc00180010756006c7d78fb7096e1f248aa875d0fc6007c5b5401b80163ecc1d580091f6a1594071849108ce12e43f19155096d004e0198127231616d2004c00b1f6600242438fb480133edc7dc80091f76006c1868e911f6a00e40098f02803700247dd8fb71f723cbc000801b1d2200cc06d81270e261d7402980dd0ace3ed200dc01b1f5a0084014801d050a00c2014cfb900b63ec402b80f6803b3ee40048fbb094a006c7d6819b00163ecc0418f2f0002469c3c380391e06011400e817b02fa027c7af8269035e033c14a836d1f4d00760cd800b1f66020c10d8757000603ac0184009801200e478140099f6e3ee4004801d1d22004c7da401d885e3ed2004c01b1f5a0a340cd8fb700163ecc0418f2f00123a4402a803301b64334093400980123ebc00d8fad051a3edc7dc801d1f62016c7da819b00163ecc04180030002038c2b38e1f16ae1e9400fc17b00be488200ec43509ea261a004c01b1f5a0a340cd8fb700163ecc0418f2f0006137400e8e91003e015c004805b1e823ec401e8f030052012c2338fb48097002c7d983a91e5e010400183d30f721efc3db8213088e0454291817b02fa36047af403d88d631ba00fc00b1f66020c7db801b1f5a066c146801d1d223cbc00f841f1f6200a478180d508d6061c8f0402988363ee48f684f51ccd007e0058fb301063edc00d8fad03360a3400e8e91003e00860708030803f002c7d9808303360a3400e8e9107523cbc26e80410006456c67c87bd0eae0f4c232846b1e06011463b817b01d6436c7d3401d80aa10b406d90cd0189006e7db8fb900163ecc797800300023ed401c80e30ace3c0c45a8fbb00363a4401980d3085e049c4198faf0e2e195c02687a51f4e017c86d401b849200e47818fb91f6a004c00d8fb100b6011400088b51f76002c7d980831f4e0984157401b800206d425088b880273edc20d842323da04fc7d84011902a21cc3bf400b80263c0c00e80450022002c7d78475086a02ea005c02100263c0c00e804500363ee40058f5f1f6e3cbc0018001014211d47da8faf0852158426e851b1e5e03cc00187f521ce00a45a4401180263c0c00e80451f6e3cbc0008fb1003e028423284751f6a00447d7401f80363ee47db8fb11e5e002c7af80f300263c0c001817b01d204b47d7401d80363ee421e801d1f69006e797800b1ebe03cc0098f031f6e006c23a8fb51f5e007c74880df0052050200fc01b00263c0c23a8faf1f6a11947db8f2f003e00447d8401f8036004c781801f013a3cbc7db84751f5e13747da842909da002c7af803d086e274a01ecf2f005305f47ba401f80263c0c00d847509da3ebc0008f2f00163d7c07984651f6a007c010809e803f3cbc7db84dd008210a4001804500963a447cd8a950e1e1d8c8738c1707aa045c7d881eb126a13d40a5401b9e5e006c7d7849d00163d7c0098f031f6e00a400f804508b63a44291842d06423dd2014c01b1f5e004c7818001014200860bd8f751e5e3edc0058f5f01e6065c18c8fb48037004c0968f028023004460b400b80263c0c000800b1f7214cc0d7802102f61c9c0ba801b0052027c12b859c80433ed47db80131e06002c7dc849d0a6647947d78f2f09ba01040108f411eea159c48d402180263c0c0058fb91eea14cc2e9849d23ca3ebc0d78001019e3ed47db802108ca00f412d859c807b10a479784dd00820e941dc83d31f621ef43f188548043004c7818fb71f6a002c7dc8f750ace14cc24e91e51f5e10a479784dd000634648ee83a501563ec2005cfb500263c0c7db843d1e5e000c2b0801d00ba3dd40ce803d01c607243ad87570ebe44b43e987a501863d040d5800b1f5e11d40568819009e126c03d8020809f0004067804f08b9002e0718561000606740e4875f0f4a1d6c3e987350eae10f4797800108520c8c40c80090016008405a800e80bb004c781843d1f6a00740228fb70ac2122c7978003000205ec63b846508ea3ebc02084dd0852017425c87e322aa44b43de87d318ba030c1e983d50a423ec47a083a503c6126c66284f9118e0dea02ecfb501c63dd200ece9101be0072027c2510afd00f62b18f2f00060e941d983b91f5e3ec426e841f0155004e79780131ee900e679780138306004a018c2491f4d00767db8fb31e5e3a44019805500063ed42178561091601a4419870d0e261d9c010801d209e3eba010c807220e122c2b08fb30006126c24f8fb11f76273c2d984b70a3e18d48508545075a1ea446f401d9f6e3ed42b08e91085e122c0018f2f006601a438b87a5097211948f185231d223edc7da842f1e5e000c01980690e1a201c2b0848b0a89004e00e8e91007a004c02780030b5601dc409826904210076121801380263e6c7978fb501b200e4001800104923e9c13583091f6e3dd439085670eb200843c380b3033a3eb41568fb9116a04ea009c1371d223cbc00e80f11e8203cc7af81ab0026)) (q (ReplayFast.packedGroup 6 0x1b042a185e91345004605988108007000c00840b9800621ca007c003001d02d60018caa8167000c37b40a180061c4204ec0030435025e00190d280a7014c6fd4083950e0582040c1eb153d01fe05984ea80df1e3c3e18e3300dd01e6080902c80df17a4629404f809e01bc5cf85e91756306a037c06f009f308c02785f1183101be8b9804f183201bc2f88c2280df1434037404f809e01be8558be8809f013c03c8c2300de2f141e7807d0bf22e7a03cc5f7009d01be26b86c100f200ac037407980562b0457b8db9149d013e015804f1846135c560806f15ee293c10083cf1b722f12027c5fb009e00ac560404f98422e7c1e6907703ca07ac527807f00f22f145488c1f0c36013c707407f804227ea03cc6270d4e069c15180a1182a1b9c2ec868905b6307c8e1814506f901be5f489fb1582043c3a48c2280a701b4673402d8dba0e844de4003800600b442590a10d62244c36490ab11da14342f488d6805b1c0c001c02b005a014c855800280a7030c016802b154e2292016c02d00de2282016c07900fe00b40298d550ef61d4c68a890480a700ac49280db124a00b402980790d4a37a2029c5f711f900b64928053005a020c040889f10f102064928053005a020c04080b481072dfc2f888bb121a020603f8444805b014c03c892500fe06ec084802d04e20362001c0030186020403f888f114a353c461406f80de249400180c30102020c03f809711e6225c4658905215623b468384c3100a14bc3aa81bb1a9e2224458834b01a2388a04bc003112e030c0378081010601fc47988cb037e14bc26190ab11d901be029806f00f2030c465809d012e241204ecd150ea20b3c5eb8dcd11d901be03c86a500de249406188bf119622ec04e86e50dce247c4828d15037e1d4c3d9839106d2095c174891902ee244a04ec0c3119601e41798081012e24140df80bf030a23b204bc2f3124a000c06a80d280f3000c44b406f800601bc01580bb111901be6e6808100fe23b403787a10ea6353c029406f9d8a014e01588b08007249406180790056232c00185f700fe2284458891f0d4a236a016c07f00dd000e0c980030d0e00b43728621092e2324040808311e60314476402d813a00b448f80810106241447988dd1a4642ac3ec8d3711d900b60018905123e027401684b311b900b6353808104f638243668f688007000c36f86e5005a02e4482816302ce014c0b4809d11ba02f406e88bc80a7024404b84e70c260954029822681bb0274040891f11ba348c3ec87c723021be4337835c8173000c3728905013a0204041807f11ba42ac48f88f311da345c6978d06805b0274442802d01ba29f4442853518c100b605c8885012e07dc0018885013a00b436c88850ba6417c35386b71d1a141415b80cb11d500b612a809702ca173c01640b98172095c00180b901be1b2c22c85d307720ef419440df800602e436c80970d4e0954308802d207e03fc1f340dd8b9e118205ec919010601fc68b87d90f8246040408609138622fa05cc09d012e02e4230885102d2020445f8d3d116102e644285ce80071a9c11a8003017a1b8a03cc0df0bb20374001c08300fe1b543698687000601e466440038d0e2a3436986d5013a000c13380b9019a117a06fc0dd23521a1a06ec02b01a5036e2fb88ac81b317dc2f8890880df35543ba806e80f320a403c40d59dea1a1a069c7730d1103166e98d0681870b1c49240bf8ee6234a05ec02b0ee502ee0408d3c816b17c444140b38996132412a822f0059018e2f490ab00c502c657b8201078613b401586c11b2a45cc35881df1b6d02b667b8ce30cae33fa01cc039159902ae6738ce90dc5029e16589548147043440740a1896a46b48d5409f80560d4a047c6a50dae1e8c62f407d8a1a12aa03dc19b01d501e6369823280ef0cfc0fc40698b1a09d2033c33b047d017e4d88a1680af015c5d4405d806a149417140578be21a945db85df10ba0832027c7070f8e1f0c8d883cb0af208a2025c6a50e79011615e8377066e0e6a020c3cb040100f633b81e3125500e65348b1a806323846244029944e292c17b880e8043043c407401f8b1216b200ecb87187606fc50e401b94f63d62009d1ed0325002e0a88be6801302740c8400180023dd2001c363227d00060018001001206747da803901c61594781801b1f5e0074232922102f607243ad8021001206747da85650006038c01c8f0300363ebc000801d08ca48840bd81c90eb644b402680a3002614fc0058fb31e5e0ec40738d5f031a03bc05885d2803b00e4781801b1f5e004c0048fb50aca14fc000801d00aa016c7488fb123da0ec42b888d90492005c7d38fbb0cae23ec44c85f70bca17bc06680cb11fe04840e888f4803b00247da856501c6002c7d98491033a020c7978003003a456c5ab817b02fa3d7c010801b1f5e3ed4071800b1f660024248819d01063cbc00183b1003e48247a0401f800200e4781801b1f5e013404f8d81198a0d8c17c401d80723c0c00d8faf00123ed42b280e300163ecc248819d0006007c01080171f760a1c7d3801d10de19540bd84bd145e0722010cfb51f6203f40058fb30756455425b8fb4803f00e4781801b1f5e01340048fb50aca038c0ce800b1f66000c000875b0fc607240e7906b02f60a9404f82771f4d007614080391e06006c7d7804d0002) (ReplayFast.packedGroup 6 0x1c343db8027069a0cec00280b700621aa435385e9006600f4629801d1aae354c02e801b014a011e00a802d0d3a001405b88610fee1ad432b806d01b20254097920f0e1a441c2bd88410c1a16e200dc6571af6354c35586a70d5a09a40af8aeb0af6006c6b586370ff900765f7801d007b1aac35480d0803b2fbc01e86a7003900f606c8095025e483c389876702f6063465e8e3d1c22159c28f4033802a0364018806d012a00b4097920f0e1e1d143868159004e0d3419d8005016e36ec6b78033007a05ec0c68cbd1c7a383201ecd970d4e1aac35688a305520e346988e0d1c7a351c047815a80671aa435586ad0066078c14940339ade05ec0c68cbd1a063832016c027000a01b400a8057016e00c435486a70d561ab40448033048217a40168dbb1ade365c09e805d13360c1c04f803d01a20e2c0bd855f10b100b606c8095006601ac38680550d521b7435386ab0d5a195c0468d571aa635ec141805d060e00b401e8215166a011c2ba813301a2266a046c6a90d4e04f44cd80bd1096205c4c786ab0d4e266c356894501b22bdc0c4897b132224e420581a712dd02260138241004e0014036801500ae02dc01885e919be33dc06c809500aa0a0c0568cd919ba165402e870d060e003c0168b3519f9011e6828d25001e2cd469040378bd2015a013c0470e2a1e1c3868031016e0054036800501b2093402b85e91bee195c70080010506025402a86a90cfe1a1435680371aba0aac00782691bfa009c59a8de7064a17447ad8d10808f005403680d9012a1b74370806b006602aa01bc2a505521c543c3870d1bee357432b800f06da38046fe8b351bcd001606c806d012a005402b80b700621aa435386ad15be001412681e50bd20004141808901b220c46ae80b50d5a1a9c56f86ab17062da44ab8b7b0a2204343588a78800b1a9c3568adf01b201b404a8015016e00c435486dd011a0a0c01b838b066e0e8415881c706d21e0c16a9189231e165403580050066103c10186b50f121e4c18a921319b100de05b8031002a01b404686a70d5a2b7c3558037137a0c1c02e80c5016a2e0c5b48957008e04343ff40c58482354a05ac6ad15be1aac05a84df181502d635386dd1336070c2bb8c36806f03640368095016e00c400a808d050604bc90787150f0e0ab419d80370d4e1ab456f86a916562bdc590403781b201b404a80b7006200540468283025e483c38a8787055a09a435386ad0d5200dc3568adf01b201b404a80b7006200540468283025e483c38a8787055a1aa405a81eb189502d635682bf15bd023606c80951b76355c062808d00d61c3438a871722421e1c3d28815103236b46e080db067620fc6e28287091a1fcc5d081b90169036e4de8307063618f468540c59aae015c06c86dd07160e84046806b0e2a1c5c3c387a5174220646e28dc10bd22cd2046c03319bd00de62488e10d4e1ab456f86a91892023401b8bf701b61c3404091130b02103a01bc033006e1982046c6a90d4e31243568adf0af638cc040881f16561e4419d80f505f90226097920f0e1a1c548898787055a09a40448c4918a603a42bd81d3010228b2044c2bf042e02f4859808880db32640368c6c802b02dc01886a90d4e1a7420d808d192a31f40628c8b01c631e42fe81d50b5e103c4fe877118d247ac1628173191a3244244801481c7023408c40c5811a32542148c98811b023406285eb1c810316046841b018a09046fb40c58d521a9c2fe85af018a38ac0188dbb016e1a746cb851d13fa1dc466591eb02e6166c71b40c58d521aac1f980311b7602dc34e86e107620b1444e84071996365c2d789fc811b106c05b80310d521aac2158425011a36c46da83f3058a1bfc00b8465196e35fc6e282870cae1d3a046c425085602341208deb0d561bfc6f6408d816e10bc20d86a90d4e17f46cd85af084a10bc215841b0a3a1da48b88e1d0d521aac1f98465011a38bc1628cce816f0364671806d1bb901fe01880d9192a36ec6ec8d97012a047c28e4031806208dc6fb4031846e08b406c80e3012a01fc395869d018a1aa435385fd083636142ca87170f4a1c34883803501b23724110822318a600c405b86571c02110c09a84a31be231546f640b78d521a9c3558c09016e3122018c6a90d4e1ab4134825f05de037c154803081bf1aa435386ad01be2dda05bcd2b016e21f425d40e98d4e1aa462486ab0dc21ab42f088ef1bd6120c095407f81c6172c2f4823700fe015a073cda11b122cd46ce40e3846e321206fc1eb1505036e141821d17ed0366123805281ab311c3168c4a813730f434d8c3e80ff37dc2128dec80af036c5d6802b152e015c0158a970d4a01fc5d880d50df217dc16e8bb480ff037c12b802b152e03645d480df16720b5c42083c301c636e403f809a81c700ac54b89dd178613b45cd40df81b22ea406f81f5147d037e0158a9681bb043405040db8bce035206cc5f101a9020e0418acc81ab2edc32380b3176d034e0c980851aa903460ff80ec818b217402340c3a15625ca032c0651a9502fe8268b08817b011c10540a194be19ec204407b83360a1403d875d0141007e1f0801e8177094c0ec40b3a0a2011e85590a10d6219d433886c9008e300c05e850d175a02ec2f98c42808f02cc36485e9008e20ba05ec02b04b102ee44387fc816714ac36490a10d62))) (q (q (ReplayFast.packedGroup 6 0x11e17386a300960aa483e87dd06d20d9c0a88d07040e10f401885df01d605dc04d89751b2100f60c680f9005629ec02380ad00de00f437885ef0062023c0f582890dae03bc3c889bb005a0254228801c808f02bc023802b14f601bc01280b5015a018c07783e5069a097471d89030736035c151812b1bc901fe085818c80df42ac12b806f006206340858085013605443508ceb0afa1a846cc843d23a202ca037c5df00de17bc015808d04ae026c6dc80eb0076050c059406f8bde01fc36a810b00de07b437881190236063c048809680ff01fc085806f049e472c08a8117019d05062ef803a810b130c056407f81e2095c2f785af0076026c2c1852b1b7208142f9808501ca181441680b30fae481a037c10b00de01fc0278695077a05020a1c70b0d890506312820f03fa2e742d6406f821601ba052c337014904fe8b18094814b029452f413d811a043c04e40578862015a09dc40100ad04e62118056826f109402b4135884e015a099c42b00ad04be2168056825b143c02b412b896a015a093c41f00ad04862178056823f141c02b404f8a72013a08dc551009d04662a9804e822f156402741158ab6013a089c54f009d042e0b4804e8213133402740998c460262083d1350ab9040611583f281ff177c018400b919a002c85340fd82160ccc07740fb878637cc02b40f980560232052c2d705aa029207bc4af00ad016652b809a80731bb43108059007103d62f7809b07c600c2079c5ef166600c2078c5df01d5028e051820901dd00c60188c4c80c700c403140878062021a077c031133500a6018802881db00c416440eb8062314a074c0310541039e018828a81cb00c413240e3806219da01dc0310075037e0188a6c81b700c445140d98062248206ac031170503460188aa2818b00c45b040c380622f8205fc031150502f60188ab2817700c452540b780622e1a05ac03118b502ce0188be4816300c45ac40af806230ea056c031181902ae0188a32814b00c457440a180622d0a04fc031138d02760188a1c813700c462c400990b6460400440238062008c4fb8c4c812f093c067409580622cba047c03114cd02360188ae081130d8c335407f84e6013a03ec0d5013500c605981db006101ee070807a80df14ec027406d8a6e013a033c06700b901ae1e4805680b3016436c824b1c61016615e91cd0db209a41c587250e360164141823b0742448c8c98411012d00de1e6803680cb0b9c36a80bb135d018e57084d7021a142c0504005800a08d202fc0050d790176002882280ab00144f14053800a210a028c00512f9011e0028a088083001482c403d800a471a01cc0050dc500c6018869f0bbe217405e4031805600c201ac26d00ad00c601c803500ae00c40f180f9007a36e40c6815100821acc850884b0f360d6c02381fb04ae2cf2023c0f904ae2d12020cb11079a01f201ec0411622074428687ab007a45b2020c1e303a2010435990a110961fa43cd8047033e013c9058051206229da028c3c51489011e54c83c5148100f653583c5145500c68558057006a00c45b4850d007a07444488b62807b1acc57940398a5a00d68558057142a14345fe40318062014402b80c300a2071401a40318062014485580af006a015c01c850d017d00e6028829300a22ebc5924031a15600c40684035815e014456a40338a2a015a018c6ef00ca15d2016c6a110c2309c0b640278962015a007c3cd001d00761e680568037161c7c685890b160fc402f4005800a092c02940158852015a002c0150bf2001200ac01d002a015c0f4801a803b005402b801b000a036436e86e10cd2005c2f5401b802a015c00280d90dba1b843348c95084610a464680171915005664c801501b21aa4355801d004e377470e83f3058a0ec427a8465199e227468e8cfb0036366a013c0570856390200ece2f00ae1094720401b84d6041a00ac01b002a326200dc0151c82001400780d9000a1b743708669002a19fc341842b0036387200ac0d9003a005404a80e5190100760028c950dba036437086690cfe1a0c2fc80570bd6006e00b84fa802b1b742b78015193a006c3f2875d0d5615845f986ad159a31d4636819d021e0d5200dc5610916001432a86a90d5612fc25e841b085e10a42328e2c802b0014217800f8bf2015a002c01500da036404a802d025e483c38a8787004e0d3419d800500ae02dc0188bef003617a4007801d0066195c35386ab0d521ab401a82ab05060a146e28dad01a200e459a88a8806b1aa406f80b116f100ce018801500ae009c016833b069a2fbc00d800f003a0364019806d012a04bc90787150f0e02dc6dd807f0506017415586b51b2a037a007c01500ae036401880330bd2006c016806d012a04bc907870f0e8a1c340028055016e0aa400780351b7601745348d30806b02dc002801500ae00b45f78027067601b406c8095025e483c353801b00aa1c3403182a50d5a00d401c84ad0372027201ac6a7002a015c06c8031006617a40168bef004e0cec05b800500da0254097920f0e1e1d1400d80550e1a003c01a803d00c6314c6ab804700b900f615481ef03e2075c52f400f854a354c6cb838d0cae003c07340338482009a00ec6a90d4e1ab400e8b7715062bc40378202803b1aac35481ff16f1006e0138241002a015c0168bef00da036404a812f241e) (ReplayFast.packedGroup 6 0x3c7c08ff9005600a44a2802d2156029c799811f02d500b674180048053001400890ab1d063fe4013c12d00662fca012c12b0659008685580050be22fcc615801d000a179c4208c308037006c00c8bfc803700ac002801b17e63a0c19e801b17e62ad458880050b8e0082011c33d0009006e007800500462da40df86a100562ad42fd85e70256300c1ab82a9149a05dc6038257168a15ac0aa853f0035008e00285f71815008616a818914bd003600781a10019007e00e818a803317c400240118bf60012007c2c7000900360de8f208017179c00240098bee001685580f9001602c400482f300aa1a9436b8791000a0034022813e8017002417980550e090026004806f004a02c2004c0050a56002c352800f0bbe002432a8046801f004416b800f0d4a002439e87e70fa2002c0bd8005071602bc09580ad0082047c3278111003215a42b681e5033a16c405483c300ad00668af8011802202c2007c5f30017014401680308013001405a80390016002400880f9001e02ec00f80a0801f03e400c80b5000a0434042400980560014004800f003300ac04680b5000a00e400680a50011003e1a680e2801714ac0024009816a35f4002c009015a001407c86a30dae1e4404e87370161001600280370019002601080b7015a002c047814d0efa40b400480b7004202b4059800b011e383c38380f903d600c42f9800e8017002c058802b004a0232007c02720650026015808d003202b432780ef00460024007915f03ca02a414b83ef0b0e1b440334009801200c4014802d83d6023a014d15f003100260158a7b00120062011c02b14f60064011800980120232011c02b00320084047808d05ae008c05b806300f1008e04d80eb1ae2209c41c8abf016d006600c80b08043001405a401980460062007c00f00de0032007c0df016208c407c4005801e001405680af0bf217bc08f849500610016056802b011a003c0028021013a00960c681511a7900162f78031001e00a40358005004a02aa002c5ef00621bac0028058804b17bc0124029801e00ac010802d013e07ac0058028804b055c018401f8bde00f2007c0ad0bde003c018401b8212013c0368cc509f9004600d806f0049002e01b805f04ae03d401580af003e02b405b806f013a004401886a1001603f402a403784ae42ac05a8011013600c4350803701d60b7437c40378056004401886a100de218484f82cf011a02b402a80371389004607c801109ae17bc025401180de02742f782570136017405686a52146216c3e080b510c20b3c41c8821060e043c5e188e30042060416c86790cea079402183c30e8202dc06c80eb00760fac2dd84990752004202ec2f3003f007c056404b815a00ac0468257016a026c17983fd00961f340328d7101d5012e00f90ab0159007e037808d013a043c025400d801a006c012801900c201ac30e86232156017401580d1003e2b7a030c1090226042c027405d801a006c01286a5013601ac00c86230dbe42ac05680b30ae6216c29f8113213626aa020c6a510c20b3c17d81e50be603ec054400d801a03e417990ab0082039c07980ec8083023c00680f9016a17bc020400d80fe023c03082e701f21a941798089011603e4169808f00c20b9c07c86d5215607940f5825d0062161c054805d0786040c026880f010e0032045c07f011e0184173865501f20bcc352809b10c20b3c0448607006205040984089a156038c06d812906762a0483e407f85de0182031c1eb01fd018607c86a510c20b3c09f80f921560bcc02ac13d015901461ff8030809729a404a4047807603a2020c225006100f63c58030803f026c22080bd098629ec42d86f919d61f043e3815107d603ac2ef80630061006e035861700331b5400d8047008200f400f86d5008e010402580e500d6006403f801b015a1a8c0c681511b8e10f46c8862b228202d2025c5f300d5011e00f801b015a1a8c02580b7016a1be421f80d28033007c00c807f003602b426186a300d6026c04a802b011a0b548c280f0803f17bc0354019803602b435182e700320d9c1b4804b112a02dc83e80b48033007c17386d500a2006200fc16502a20b9c00d80ad00de01fc03585790b0a161c48b809b00aa2aec01d801f0c0610f404c401982a2006c056807f00d61b5400c86010bde0bbc37880610a7e15c200cc16502a20b9c03f801b015a1a8c035804b008e17bc10c82ef15761be46e38707087a3644044862b01162f2400c8ade811701ac21e8d910c56006c05686a30bde0bbc37c8707017e0354062865908ce028a023c1510056007e03780550daa0094020809b00fe006c05684c30d46012c67580c501a2011c061401b831a00ac046806f00d6022c0f2801f003616b41f881650432026c2f786a50bbe03ac01d829e80371a5c00d408b805601ac037808b031a1b54020802502ca131443883630432377c00f408b80d617bc025808d016e02d435286d70efa40b2042ca3b01dd01ae015808d00622ccc0254063879e304423940238dbe01bc30c8022809701bc047401985ce01fc351806f02f60d9c0a8804b006207ac016820710b61be403082d3079e0f441e382a7213610fc26e8d0711360064248808b0bfe1c62025c07f008e17bc173836702a201fc351885b2136341c21e81650daa17cc05183c300d62394061809905d5)) (q (ReplayFast.packedGroup 5 0x15ec00a8004802700440078013025a001c00bc0190006263a009d0ab003200245fe857b002600560408b10802742ac00c8bfd001a00040088005a156001452681a7006a2102007d0ab0022000c00c894515aa2ad4096801d2156125455a4001848e0002006c2410001000e00180008013008c0004005803627d2000c001002200b40028020800f007442040058012002c0028011005a001c8558019005604ac0128c4b165a302c56f857b05aa047c00e80810a7a29946dc8a1a800f30c40958c50800b00640058011000e1b7c85581b1000a004c1e1873f07e6003c01880330182003402688b3006e04847fa400d8016004400c8009000e1b7c0d88005002642ac39f83f3001e00c424280c1006611941e180170056064c23f800d1c2623e409580371fea00bc15c400f8092003c1484013800a42ac0088009000e005c0158015001e004c17080c70052020c01386530035005601c801502423a9a01ccff102663aba01bcfed028e3aa2019c139026e3aba018c0311d5e04cc09b8ff115c63fd2018c015024204e47538ae31d5100a609180f70256279a002c0770009005e15a8004801f30940024007a37e0012001c3510009000600285fb000a179c00b814f000a000470990ab002e37fc2fb86df00ea01c42f880071166003c7f78ffd0006184c273812500d1003e2518650800f001470980170192033420c8ae30be2450c1dd8fef0dbe17243248ffd000701f400e8244800300147fc8ff3026a049c7568fef04923f3400385f10472090c1fb80011f3e3fdc001800f05c600cc14c8fe4801f00147f98ff9026a3ab42f8823904863e7c0938fef07ee3fdc00180cd019201246fc802b060e024c85586b700a60fe434c82f109f60d940834003801e00dc183848f1ff204d4756812704923f34000828300523e0407080031e921e042d48387035a3da2001c00f01c2123c0ea828300b600a43258f331fca00fc05c80310336000c03d82c30ec214741b8811d020a07ca01bc00f1ff204d475682491f9a0004141801705c61db48c7907f00663f947c080e10c7e0b947a481950c962b1c1c24033850600c40708f808063463c172819b1f01001e0028ff9026a3ab42fb82491e1a3f3402d8df504863e7c11c8001050607544fe80071da60dc409d8ffd0536003c18380010506194470a80731ff63f940d48153071a3e0200bc0051bea3fe400580171fe604d40938ead1fde47b40a382491e1a17dc11c824303463f340008f9f03823ff200bc031002e004c7564017800a002c70990ab00623fe4014812f1fde2b8c1d880170182032c2508e830bee3ff47fd8f810202158c210827e8063) (q (ReplayFast.packedGroup 1 0xc007800118862c9c0028990800f42ac6014005821a04b416a801e8003004c00680010022003c00290ab001e00645fe80dd002d001600480072156) (ReplayFast.packedGroup 0 0x2200ac00c800b0006000400340038012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31470 : (runProg 6 (evenMask 217) (s31470,get4 s31470 0) p31470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h74 h80 h84 h85 h94 h104 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31470 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R Z7771 u104 104),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),Z5038,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1771,Z5781,Z1771,Z1771⟩,⟨Z2731,(R Z6566 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4022,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5348,Z1129,Z1129⟩,⟨(R Z1975 u110 110),Z5986,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2951 121),(R Z6785 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4667,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5459,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6168 u74 74),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3328,(R (R Z6942 u80 80) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z657,Z4883,Z657,Z657⟩,⟨(R Z1601 u127 127),(R (R Z5649 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2516 57),Z6352,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3546,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,(R (R Z7808 u104 104) u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),Z5198,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1822,(R (R Z5836 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u126 Z2813 126),Z6618,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4251 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1175 71),Z5370,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z6026,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6834 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4729 u63 63) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1386,Z5496,Z1386,Z1386⟩,⟨Z2268,Z6222,Z2268,Z2268⟩,⟨Z3378,(R (R (R Z7072 u28 28) u74 74) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z719 7),Z4931,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5689,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2585 u54 54),Z6398,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3595,Z7531,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5258,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1879,Z5855,Z1879,Z1879⟩,⟨Z2852,(R (R Z6674 u104 104) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z322 71),Z4421,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1221 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨Z3071,(R Z6858 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z561,Z4796,Z561,Z561⟩,⟨(R u84 Z1431 84),Z5547,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2403,Z6268,Z2403,Z2403⟩,⟨Z3428,(R Z7217 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z775,Z4972,Z775,Z775⟩,⟨Z1706,(R (R Z5716 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u116 Z2643 116),Z6438,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3641,(R Z7601 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5309 u63 63) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R Z1922 u69 69),Z5910,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u116 Z2905 116),Z6757,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4563,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),(R (R Z5417 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2159 u46 46),(R Z6120 u74 74),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3204 126),(R Z6890 u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z628,Z4842,Z628,Z628⟩,⟨Z1485,Z5606,Z1485,Z1485⟩,⟨Z2459,(R Z6316 u80 80),Z2459,Z2459⟩,⟨Z3488,Z7325,Z3488,Z3488⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5005,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1746,Z5750,Z1746,Z1746⟩,⟨(R u116 Z2697 116),Z6524,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3690,(R (R Z7723 u104 104) u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3753,(R Z7777 u104 104),(R u1 Z9 1)⟩,⟨(R u84 Z905 84),Z5042,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1790 u43 43),Z5786,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z6576,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩⟩,⟨⟨Z268,(R (R Z4047 u63 63) u127 127),Z268,Z268⟩,⟨(R u7 Z1146 7),Z5353,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z5996,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z6793,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z452,Z4683,Z452,Z452⟩,⟨Z1352,Z5467,Z1352,Z1352⟩,⟨Z2254,Z6180,Z2254,Z2254⟩,⟨Z3337,(R Z6987 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4887,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1605 u127 127),Z5658,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2541 121),Z6366,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R (R Z7457 u80 80) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R Z7819 u108 108),(R u65 Z32 65)⟩,⟨Z969,(R (R Z5207 u63 63) u127 127),Z969,Z969⟩,⟨Z1829,Z5841,Z1829,Z1829⟩,⟨Z2821,Z6632,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z305 7),Z4274,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,Z5375,Z1197,Z1197⟩,⟨Z2035,(R Z6032 u74 74),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6841 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4744,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1391,(R (R Z5505 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2313,(R Z6234 u80 80),Z2313,Z2313⟩,⟨Z3385,(R (R (R Z7077 u74 74) u80 80) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z725 7),Z4942,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R Z5697 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2598 116),(R Z6410 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3613,Z7579,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5273,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1894,Z5860,Z1894,Z1894⟩,⟨(R Z2872 u127 127),(R Z6690 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4466 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1225 84),Z5400,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),Z6080,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6865 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R Z595 u74 74) u80 80) u108 108),Z4803,(R (R (R Z595 u74 74) u80 80) u108 108),(R (R (R Z595 u74 74) u80 80) u108 108)⟩,⟨(R u84 Z1435 84),(R (R Z5565 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2425 u63 63),(R Z6276 u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3445,(R (R Z7252 u28 28) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z780,(R (R Z4978 u63 63) u127 127),Z780,Z780⟩,⟨Z1723,Z5734,Z1723,Z1723⟩,⟨(R u116 Z2647 116),(R Z6494 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3647,(R Z7614 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z163,Z3881,Z163,Z163⟩,⟨Z1076,Z5315,Z1076,Z1076⟩,⟨Z1928,Z5954,Z1928,Z1928⟩,⟨(R Z2928 u104 104),(R Z6764 u80 80),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z363 71),Z4582,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z5429,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R Z6132 u28 28) u74 74),(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨(R u126 Z3303 126),(R Z6894 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z635,Z4849,Z635,Z635⟩,⟨Z1553,(R (R Z5616 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6324 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3500,(R (R Z7357 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z873,(R (R Z5011 u63 63) u127 127),Z873,Z873⟩,⟨Z1753,(R (R Z5767 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6536 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3708,(R Z7738 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R (R Z7787 u104 104) u108 108),(R u1 Z15 1)⟩,⟨Z915,Z5047,Z915,Z915⟩,⟨Z1797,Z5819,Z1797,Z1797⟩,⟨(R u85 Z2764 85),(R Z6586 u108 108),(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨Z287,Z4094,Z287,Z287⟩,⟨(R u71 Z1161 71),Z5359,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6006,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),(R Z6808 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z460,(R (R Z4706 u63 63) u127 127),Z460,Z460⟩,⟨Z1360,(R (R Z5472 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2258,(R Z6194 u28 28),Z2258,Z2258⟩,⟨Z3353,(R Z7017 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z4897 u63 63) u127 127),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5665,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6376,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R (R Z7464 u80 80) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3822,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1844 u52 52),(R (R Z5846 u63 63) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2829,(R Z6640 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4311 u63 63) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1207 u20 20),Z5379,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2042,(R Z6042 u80 80),Z2042,Z2042⟩,⟨(R u57 Z3020 57),(R Z6847 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z547,(R (R Z4750 u63 63) u127 127),Z547,Z547⟩,⟨(R u84 Z1422 84),Z5509,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2332,Z6244,Z2332,Z2332⟩,⟨Z3412,(R (R Z7128 u28 28) u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),Z4949,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),(R (R Z5704 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2626,Z6418,Z2626,Z2626⟩,⟨Z3617,(R Z7590 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3862,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1053 85),Z5293,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1899,(R (R Z5867 u63 63) u127 127),Z1899,Z1899⟩,⟨(R Z2876 u127 127),(R Z6713 u74 74),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z334,Z4490,Z334,Z334⟩,⟨Z1232,Z5404,Z1232,Z1232⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6092,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6877 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z599,(R (R Z4825 u63 63) u127 127),Z599,Z599⟩,⟨(R u84 Z1440 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2429,Z6292,Z2429,Z2429⟩,⟨Z3454,Z7272,Z3454,Z3454⟩⟩,⟨⟨Z784,(R (R Z4990 u63 63) u127 127),Z784,Z784⟩,⟨Z1732,Z5739,Z1732,Z1732⟩,⟨Z2656,Z6506,Z2656,Z2656⟩,⟨Z3658,Z7697,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3927,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),Z5320,(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5966,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6772,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4646 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1282,Z5441,Z1282,Z1282⟩,⟨(R u107 Z2230 107),(R Z6142 u74 74),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3315 u127 127),(R Z6898 u74 74),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z646 u69 69),Z4861,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1564,Z5633,Z1564,Z1564⟩,⟨(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110),(R (R Z6332 u80 80) u104 104),(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110),(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110)⟩,⟨Z3506,(R Z7379 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z887 u20 20),Z5018,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,Z5772,Z1758,Z1758⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6546 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3715,(R (R Z7744 u28 28) u108 108),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R Z7793 u108 108),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z5054,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1814,(R (R Z5827 u63 63) u127 127),Z1814,Z1814⟩,⟨(R u126 Z2806 126),Z6602,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z291,Z4211,Z291,Z291⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5363,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u7 Z1997 7),(R Z6014 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6815,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R (R Z4719 u63 63) u127 127),Z493,Z493⟩,⟨Z1372,Z5490,Z1372,Z1372⟩,⟨Z2262,Z6212,Z2262,Z2262⟩,⟨Z3372,(R Z7046 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4902 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,Z5670,Z1650,Z1650⟩,⟨Z2560,(R Z6384 u104 104),Z2560,Z2560⟩,⟨Z3589,(R (R (R Z7479 u80 80) u104 104) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5248,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1860 116),(R (R Z5851 u63 63) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2838,(R Z6656 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z317 7),Z4362,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),Z5391,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2052,Z6052,Z2052,Z2052⟩,⟨(R u121 Z3048 121),(R Z6852 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z553,(R (R Z4783 u63 63) u127 127),Z553,Z553⟩,⟨Z1426,(R (R Z5531 u63 63) u127 127),Z1426,Z1426⟩,⟨(R Z2344 u110 110),Z6260,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3420,(R (R Z7164 u74 74) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z768,Z4956,Z768,Z768⟩,⟨(R u65 Z1698 65),Z5709,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),Z6428,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3632,(R Z7594 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1060 85),Z5301,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1914,(R (R Z5871 u63 63) u127 127),Z1914,Z1914⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6743 u74 74) u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4525,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1244 57),Z5413,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2138,(R (R Z6110 u74 74) u80 80),Z2138,Z2138⟩,⟨(R u126 Z3195 126),(R Z6885 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z615,Z4836,Z615,Z615⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R Z5586 u63 63) u127 127),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R u107 Z2438 107),(R Z6300 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3470,(R Z7298 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z825 1),Z4998,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1740,Z5745,Z1740,Z1740⟩,⟨(R u116 Z2693 116),(R Z6514 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3671,(R Z7707 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3991,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u85 Z1108 85),Z5330,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1969,Z5974,Z1969,Z1969⟩,⟨(R u57 Z2946 57),(R Z6779 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4659,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5447,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2235 107),(R (R Z6152 u74 74) u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3321,Z6925,Z3321,Z3321⟩⟩,⟨⟨(R Z651 u69 69),Z4866,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1582,(R (R Z5642 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2507,(R Z6340 u80 80),Z2507,Z2507⟩,⟨Z3531,(R (R Z7418 u80 80) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u84 Z892 84),Z5032,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1762,Z5776,Z1762,Z1762⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z6552 u28 28) u104 104),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3729,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R Z7772 u108 108),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),Z5039,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1787 u43 43),(R (R Z5782 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6568 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4027,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5350,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5988,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2952 121),(R Z6786 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4670 u63 63) u127 127),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5462,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6172,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3331,(R Z6961 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z663,Z4884,Z663,Z663⟩,⟨(R Z1602 u127 127),Z5650,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2518 57),Z6360,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R Z7809 u104 104),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),Z5201,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1823,(R (R Z5837 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u126 Z2815 126),Z6620,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z296 u69 69),Z4262,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z6028,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6835 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4730 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1388,Z5497,Z1388,Z1388⟩,⟨Z2295,Z6224,Z2295,Z2295⟩,⟨Z3380,(R (R Z7073 u74 74) u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z720 7),Z4932,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5691,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6400,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3596,(R Z7535 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5264,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1885,(R (R Z5856 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2855,(R Z6678 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z327 71),Z4431,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,Z5397,Z1222,Z1222⟩,⟨(R u57 Z2089 57),Z6074,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6859 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z564,Z4797,Z564,Z564⟩,⟨Z1432,Z5549,Z1432,Z1432⟩,⟨Z2405,Z6270,Z2405,Z2405⟩,⟨Z3430,Z7220,Z3430,Z3430⟩⟩,⟨⟨Z777,Z4973,Z777,Z777⟩,⟨Z1712,Z5730,Z1712,Z1712⟩,⟨(R u116 Z2644 116),Z6440,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3642,Z7605,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5310,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z1923 u69 69),Z5926,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u116 Z2909 116),(R Z6759 u104 104),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4566,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),Z5420,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2161 u46 46),(R Z6126 u74 74),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z6891 u28 28) u74 74),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z629,Z4846,Z629,Z629⟩,⟨(R u85 Z1487 85),(R (R Z5607 u63 63) u127 127),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2461,(R Z6318 u80 80),Z2461,Z2461⟩,⟨Z3489,Z7346,Z3489,Z3489⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5006,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1749,(R (R Z5751 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u116 Z2698 116),Z6530,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3691,(R Z7735 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R Z7778 u108 108),(R u1 Z12 1)⟩,⟨Z908,Z5043,Z908,Z908⟩,⟨(R Z1791 u43 43),(R (R Z5787 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2757,Z6580,Z2757,Z2757⟩⟩,⟨⟨Z269,Z4058,Z269,Z269⟩,⟨(R u7 Z1148 7),Z5355,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z5998,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6797,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z453,(R (R Z4689 u63 63) u127 127),Z453,Z453⟩,⟨Z1353,Z5468,Z1353,Z1353⟩,⟨Z2255,Z6182,Z2255,Z2255⟩,⟨Z3341,(R Z6994 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4888 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,Z5659,Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6368,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R Z7458 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R (R Z7823 u104 104) u108 108),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),Z5211,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,(R (R Z5842 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2825,(R Z6634 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),Z4286,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),Z5376,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2036,Z6036,Z2036,Z2036⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6842 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4745,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,Z5506,Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6236 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,(R (R (R Z7078 u74 74) u80 80) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),Z4946,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5700,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),(R Z6412 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3614,Z7581,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5275,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1895,(R (R Z5861 u63 63) u127 127),Z1895,Z1895⟩,⟨(R Z2873 u127 127),(R Z6692 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4467 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1226 84),Z5401,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2119 121),(R Z6082 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3102 116),(R Z6870 u108 108),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4806,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1436,Z5567,Z1436,Z1436⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6280 u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3446,(R (R Z7253 u28 28) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z781,Z4985,Z781,Z781⟩,⟨Z1724,Z5736,Z1724,Z1724⟩,⟨(R u116 Z2649 116),(R Z6496 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3649,(R (R Z7623 u104 104) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3895,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1088,Z5316,Z1088,Z1088⟩,⟨Z1931,Z5956,Z1931,Z1931⟩,⟨(R u57 Z2935 57),Z6765,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4586 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R (R Z5430 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6134 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u126 Z3304 126),(R Z6895 u74 74),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z638,Z4852,Z638,Z638⟩,⟨Z1554,Z5625,Z1554,Z1554⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6326 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3501,Z7370,Z3501,Z3501⟩⟩,⟨⟨Z882,Z5014,Z882,Z882⟩,⟨Z1754,Z5768,Z1754,Z1754⟩,⟨(R u116 Z2703 116),(R Z6538 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3710,(R Z7740 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R Z7788 u104 104),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5050 u63 63) u127 127),Z917,Z917⟩,⟨(R u107 Z1799 107),Z5821,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2766,(R Z6588 u108 108),Z2766,Z2766⟩⟩,⟨⟨Z288,Z4098,Z288,Z288⟩,⟨(R u71 Z1163 71),Z5360,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z6008,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z6811,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z461,(R (R Z4707 u63 63) u127 127),Z461,Z461⟩,⟨(R Z1363 u28 28),(R (R Z5487 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,(R Z6196 u28 28),Z2259,Z2259⟩,⟨Z3355,(R (R Z7038 u74 74) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z4899,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5666,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6378,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,(R Z7465 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5233,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1847 116),Z5848,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2831,Z6644,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z314 7),Z4319,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1208 u20 20),Z5380,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2044,(R Z6044 u80 80),Z2044,Z2044⟩,⟨(R u57 Z3022 57),Z6848,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,Z4772,Z548,Z548⟩,⟨Z1423,Z5517,Z1423,Z1423⟩,⟨Z2336,Z6250,Z2336,Z2336⟩,⟨Z3413,(R (R (R Z7132 u28 28) u74 74) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),Z4950,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5705,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2630,Z6420,Z2630,Z2630⟩,⟨Z3618,(R Z7591 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨(R u85 Z1054 85),Z5294,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1902,(R (R Z5868 u63 63) u127 127),Z1902,Z1902⟩,⟨(R Z2877 u127 127),(R Z6727 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4506,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5406,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6100,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6880 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z606,Z4826,Z606,Z606⟩,⟨Z1443,(R (R Z5580 u63 63) u127 127),Z1443,Z1443⟩,⟨Z2431,(R Z6294 u80 80),Z2431,Z2431⟩,⟨Z3456,(R Z7273 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z811,Z4992,Z811,Z811⟩,⟨Z1734,Z5740,Z1734,Z1734⟩,⟨Z2657,Z6508,Z2657,Z2657⟩,⟨Z3661,Z7698,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3947,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5323,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5968,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z6774 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4647 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R (R Z5442 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u107 Z2232 107),(R Z6144 u74 74),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3317,(R Z6900 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R Z647 u69 69),Z4862,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1574,Z5635,Z1574,Z1574⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z6334 u80 80) u108 108),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3527,(R Z7404 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z888 u20 20),Z5019,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1759,(R (R Z5773 u63 63) u127 127),Z1759,Z1759⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6548 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3725,(R (R Z7749 u28 28) u104 104),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R Z7798 u104 104),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R (R Z5055 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1818,(R (R Z5831 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u126 Z2807 126),(R Z6610 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z292,Z4227,Z292,Z292⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5365,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u71 Z2016 71),(R Z6016 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2964 121),Z6830,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z514,Z4722,Z514,Z514⟩,⟨Z1373,Z5492,Z1373,Z1373⟩,⟨(R Z2264 u43 43),(R Z6216 u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3373,(R Z7059 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4903 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5671 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2570,(R Z6386 u108 108),Z2570,Z2570⟩,⟨Z3591,(R Z7491 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),Z5251,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5852 u63 63) u127 127),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2848,(R Z6660 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4367 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,Z5392,Z1217,Z1217⟩,⟨Z2053,Z6060,Z2053,Z2053⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6853,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z555,Z4787,Z555,Z555⟩,⟨(R u84 Z1428 84),Z5532,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2345 u110 110),Z6262,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3422,Z7181,Z3422,Z3422⟩⟩,⟨⟨Z770,Z4958,Z770,Z770⟩,⟨(R u65 Z1701 65),Z5712,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),(R Z6430 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3633,(R Z7596 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1064 85),(R (R Z5302 u63 63) u127 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R Z1919 u69 69),(R (R Z5872 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6750,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4539,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R (R Z5414 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2140,(R (R Z6112 u74 74) u80 80),Z2140,Z2140⟩,⟨(R u126 Z3197 126),(R (R Z6886 u74 74) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,(R (R Z4837 u63 63) u127 127),Z620,Z620⟩,⟨(R (R Z1470 u30 30) u61 61),Z5588,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2440 107),(R Z6308 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3471,(R Z7300 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z827 1),Z5000,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1741,(R (R Z5746 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u116 Z2694 116),(R Z6516 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3675,(R Z7708 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3997,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u85 Z1112 85),Z5334,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5976,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2947 57),(R Z6780 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4661,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),Z5450,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z6154 u74 74) u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3322,(R Z6928 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z652,(R (R Z4867 u63 63) u127 127),Z652,Z652⟩,⟨Z1590,Z5644,Z1590,Z1590⟩,⟨(R u57 Z2509 57),(R Z6346 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3533,(R Z7437 u80 80),Z3533,Z3533⟩⟩,⟨⟨Z895,(R (R Z5035 u63 63) u127 127),Z895,Z895⟩,⟨Z1763,Z5777,Z1763,Z1763⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6554 u28 28) u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3732,(R (R Z7760 u28 28) u104 104),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z7775,(R u1 Z6 1)⟩,⟨(R u84 Z903 84),Z5040,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1788,Z5784,Z1788,Z1788⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z6572,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩⟩,⟨⟨Z247,Z4042,Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R Z5351 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z5990 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R (R Z6788 u80 80) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z446,(R (R Z4671 u63 63) u127 127),Z446,Z446⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5463 u63 63) u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u107 Z2241 107),(R Z6174 u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3333,Z6964,Z3333,Z3333⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4885,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1603 u127 127),(R (R Z5651 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2535 121),(R Z6362 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R Z7454 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R Z7812 u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z5204,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1825,Z5838,Z1825,Z1825⟩,⟨(R u126 Z2816 126),Z6628,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4263,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1191,(R (R Z5372 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u71 Z2023 71),(R Z6029 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4731 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1389,(R (R Z5498 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2308,Z6230,Z2308,Z2308⟩,⟨Z3382,(R (R Z7074 u74 74) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z722 7),Z4933,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z5692 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u116 Z2589 116),Z6408,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3610,(R Z7548 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),(R (R Z5267 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1888,Z5858,Z1888,Z1888⟩,⟨Z2863,(R Z6680 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z328 71),Z4437,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1223,Z5398,Z1223,Z1223⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6076,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6863,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z580,(R (R Z4798 u63 63) u127 127),Z580,Z580⟩,⟨Z1433,(R (R Z5550 u63 63) u127 127),Z1433,Z1433⟩,⟨(R (R Z2422 u43 43) u63 63),Z6272,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3441,Z7241,Z3441,Z3441⟩⟩,⟨⟨Z778,Z4975,Z778,Z778⟩,⟨Z1718,(R (R Z5731 u63 63) u127 127),Z1718,Z1718⟩,⟨(R u116 Z2645 116),Z6446,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3644,Z7612,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5311 u63 63) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1924,Z5930,Z1924,Z1924⟩,⟨(R u116 Z2911 116),(R Z6760 u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4574,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),Z5423,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2162 u46 46),(R Z6128 u74 74),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3301 126),(R Z6892 u74 74),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z631,Z4847,Z631,Z631⟩,⟨(R u85 Z1490 85),Z5610,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2463,(R Z6321 u80 80),Z2463,Z2463⟩,⟨Z3495,(R Z7353 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z864,Z5008,Z864,Z864⟩,⟨Z1750,(R (R Z5752 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6532,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3692,(R (R Z7736 u28 28) u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z7781,(R u1 Z13 1)⟩,⟨Z909,Z5045,Z909,Z909⟩,⟨(R u107 Z1793 107),(R (R Z5788 u63 63) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u85 Z2758 85),(R Z6582 u104 104),(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨Z270,Z4059,Z270,Z270⟩,⟨(R u7 Z1149 7),Z5356,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6002,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6799,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,(R (R Z4691 u63 63) u127 127),Z456,Z456⟩,⟨Z1358,Z5469,Z1358,Z1358⟩,⟨Z2256,Z6184,Z2256,Z2256⟩,⟨Z3351,(R (R Z6996 u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),Z4892,(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1614,Z5661,Z1614,Z1614⟩,⟨(R u121 Z2544 121),Z6370,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,(R Z7461 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3808,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5212,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1833,Z5843,Z1833,Z1833⟩,⟨Z2826,(R Z6636 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z308 7),Z4303,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1205 u20 20),Z5377,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2038,Z6038,Z2038,Z2038⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6843 u28 28) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z540,Z4748,Z540,Z540⟩,⟨Z1393,(R (R Z5507 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),Z6238,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,(R (R Z7079 u74 74) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),Z4947,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R (R Z5701 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2611,Z6414,Z2611,Z2611⟩,⟨Z3615,(R Z7588 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),(R (R Z5276 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1897,(R (R Z5862 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2874,(R Z6700 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z332 71),Z4474,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1227 84),(R (R Z5402 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6084 u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 Z3115 116),Z6871,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z4812 u63 63) u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u84 Z1437 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6282,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3449,Z7265,Z3449,Z3449⟩⟩,⟨⟨Z782,Z4988,Z782,Z782⟩,⟨Z1726,(R (R Z5737 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2651,Z6500,Z2651,Z2651⟩,⟨Z3651,(R (R Z7692 u28 28) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3915,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),Z5317,(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨Z1937,(R Z5958 u74 74),Z1937,Z1937⟩,⟨(R u57 Z2936 57),Z6766,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4587 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1279 121),Z5431,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z6136 u74 74),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨(R u126 Z3305 126),(R (R Z6896 u74 74) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z641,Z4856,Z641,Z641⟩,⟨Z1555,Z5630,Z1555,Z1555⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6328 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3503,Z7377,Z3503,Z3503⟩⟩,⟨⟨(R Z885 u20 20),Z5015,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1756,Z5769,Z1756,Z1756⟩,⟨(R u116 Z2704 116),(R Z6542 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3712,(R Z7741 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R Z7790 u104 104),(R u1 Z17 1)⟩,⟨Z935,Z5052,Z935,Z935⟩,⟨(R u107 Z1802 107),(R (R Z5822 u63 63) u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2800 126),Z6592,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z289,Z4106,Z289,Z289⟩,⟨(R u71 Z1165 71),Z5361,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R Z6010 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z6813 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,Z4711,Z462,Z462⟩,⟨(R Z1364 u28 28),Z5488,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2260,Z6200,Z2260,Z2260⟩,⟨Z3357,(R (R Z7043 u28 28) u74 74),Z3357,Z3357⟩⟩,⟨⟨Z705,(R (R Z4900 u63 63) u127 127),Z705,Z705⟩,⟨Z1637,Z5668,Z1637,Z1637⟩,⟨(R u121 Z2551 121),Z6380,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3574,(R (R Z7469 u80 80) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),Z5245,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1848,(R (R Z5849 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2832,Z6652,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z315 7),Z4322,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1209 84),(R (R Z5381 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2047,Z6048,Z2047,Z2047⟩,⟨(R u57 Z3033 57),Z6849,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z550,Z4774,Z550,Z550⟩,⟨Z1424,(R (R Z5520 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2339,Z6252,Z2339,Z2339⟩,⟨Z3415,(R (R Z7158 u74 74) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4951 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R (R Z5706 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2631,Z6422,Z2631,Z2631⟩,⟨Z3619,(R (R Z7592 u28 28) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1056 85),(R (R Z5297 u63 63) u127 127),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1903,Z5869,Z1903,Z1903⟩,⟨Z2878,(R Z6740 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4510 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R (R Z5407 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z6104 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6882,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z609,Z4828,Z609,Z609⟩,⟨Z1447,(R (R Z5583 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u107 Z2432 107),(R Z6296 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3458,(R Z7274 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z814 1),Z4995,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,Z5741,Z1738,Z1738⟩,⟨Z2658,Z6510,Z2658,Z2658⟩,⟨Z3663,(R Z7701 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z3971 u63 63) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u85 Z1103 85),(R (R Z5326 u63 63) u127 127),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1957,(R Z5970 u80 80),Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z6775 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4649,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1296,Z5444,Z1296,Z1296⟩,⟨(R u107 Z2233 107),(R Z6148 u74 74),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3318,Z6910,Z3318,Z3318⟩⟩,⟨⟨(R Z649 u69 69),Z4863,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1579 u63 63),(R (R Z5637 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R Z6336 u80 80) u108 108),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3528,(R (R Z7413 u28 28) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R Z890 u20 20),(R (R Z5020 u63 63) u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1760,Z5774,Z1760,Z1760⟩,⟨(R u116 Z2709 116),(R (R Z6549 u28 28) u104 104),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3726,(R (R Z7750 u28 28) u108 108),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R Z7799 u108 108),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R (R Z5056 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1819,Z5833,Z1819,Z1819⟩,⟨(R u126 Z2809 126),(R Z6614 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z293,Z4239,Z293,Z293⟩,⟨(R u71 Z1172 71),Z5366,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z6018,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2965,Z6831,Z2965,Z2965⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4726 u63 63) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1375,(R (R Z5493 u63 63) u127 127),Z1375,Z1375⟩,⟨(R Z2266 u43 43),(R Z6218 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3375,(R (R Z7064 u74 74) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),Z4921,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1654 u94 94),Z5685,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6390,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3593,Z7494,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5254,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1871,Z5853,Z1871,Z1871⟩,⟨(R Z2850 u63 63),Z6664,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4411,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),Z5393,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2054,(R Z6064 u28 28),Z2054,Z2054⟩,⟨(R u121 Z3059 121),Z6855,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z557,Z4793,Z557,Z557⟩,⟨(R u84 Z1429 84),(R (R Z5541 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2346 u110 110),Z6264,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3425,(R (R Z7192 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨Z771,Z4962,Z771,Z771⟩,⟨(R u65 Z1703 65),Z5713,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2640 116),(R Z6432 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3635,Z7597,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1067 85),(R (R Z5306 u63 63) u127 127),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R Z1920 u69 69),Z5886,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6754 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4551 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),Z5415,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z6114 u74 74),Z2151,Z2151⟩,⟨(R u126 Z3200 126),(R Z6887 u74 74),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z621,Z4838,Z621,Z621⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R Z5597 u63 63) u127 127),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R Z2451 u127 127),(R (R Z6310 u28 28) u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3472,(R (R Z7303 u80 80) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R Z5001 u63 63) u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1743,Z5748,Z1743,Z1743⟩,⟨(R u116 Z2695 116),(R Z6518 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3677,(R Z7713 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z189,Z4002,Z189,Z189⟩,⟨Z1114,Z5336,Z1114,Z1114⟩,⟨(R (R Z1972 u104 104) u110 110),Z5978,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6783 u28 28) u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4663,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5452,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6158 u74 74),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3325,(R Z6937 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z653,Z4881,Z653,Z653⟩,⟨Z1591,(R (R Z5646 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u57 Z2512 57),(R Z6348 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,(R (R Z7444 u28 28) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z897,Z5036,Z897,Z897⟩,⟨Z1764,(R (R Z5778 u63 63) u127 127),Z1764,Z1764⟩,⟨(R u116 Z2713 116),(R Z6558 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3733,(R (R Z7762 u28 28) u104 104),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,Z7776,(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R (R Z5041 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1789 u43 43),(R (R Z5785 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z6574,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩⟩,⟨⟨Z267,(R (R Z4046 u63 63) u127 127),Z267,Z267⟩,⟨(R u7 Z1139 7),Z5352,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R Z5992 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),(R (R Z6789 u80 80) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z450,Z4679,Z450,Z450⟩,⟨Z1341,Z5466,Z1341,Z1341⟩,⟨Z2253,(R Z6176 u80 80),Z2253,Z2253⟩,⟨Z3335,Z6985,Z3335,Z3335⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4886,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),(R (R Z5652 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2538 121),(R Z6364 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,(R (R Z7456 u80 80) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R Z7814 u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z5206,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1827,Z5839,Z1827,Z1827⟩,⟨(R u126 Z2818 126),Z6630,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4266,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1196,Z5374,Z1196,Z1196⟩,⟨(R Z2024 u104 104),(R Z6030 u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4741,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1390,(R (R Z5502 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2310,Z6232,Z2310,Z2310⟩,⟨Z3384,(R (R Z7075 u74 74) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z723 7),Z4935,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R Z6409 u28 28),Z2596,Z2596⟩,⟨Z3611,(R Z7578 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5270,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1893,(R (R Z5859 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2864,(R Z6688 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z329 71),Z4458,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1224,Z5399,Z1224,Z1224⟩,⟨(R u121 Z2115 121),Z6078,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6864 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z594 u74 74) u80 80) u108 108),Z4802,(R (R (R Z594 u74 74) u80 80) u108 108),(R (R (R Z594 u74 74) u80 80) u108 108)⟩,⟨(R u84 Z1434 84),Z5562,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2423 u43 43),(R Z6274 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,(R Z7250 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z779,Z4977,Z779,Z779⟩,⟨Z1720,Z5732,Z1720,Z1720⟩,⟨(R u116 Z2646 116),Z6448,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3645,(R Z7613 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3879,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z5312 u63 63) u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1925,Z5942,Z1925,Z1925⟩,⟨(R u116 Z2922 116),Z6761,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4575,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),Z5427,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z6130 u28 28) u74 74),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3302 126),(R Z6893 u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z632,(R (R Z4848 u63 63) u127 127),Z632,Z632⟩,⟨(R Z1496 u94 94),Z5615,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2472,(R Z6322 u80 80),Z2472,Z2472⟩,⟨Z3498,(R Z7355 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z869,Z5009,Z869,Z869⟩,⟨Z1751,Z5764,Z1751,Z1751⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6534 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3696,(R (R Z7737 u28 28) u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,(R Z7783 u108 108),(R u1 Z14 1)⟩,⟨Z910,(R (R Z5046 u63 63) u127 127),Z910,Z910⟩,⟨(R u107 Z1796 107),Z5817,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u85 Z2761 85),(R Z6584 u104 104),(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨Z271,Z4071,Z271,Z271⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5357,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u7 Z1990 7),Z6004,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z6802 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z459,Z4702,Z459,Z459⟩,⟨Z1359,Z5471,Z1359,Z1359⟩,⟨Z2257,Z6192,Z2257,Z2257⟩,⟨Z3352,(R Z7005 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z4893 u63 63) u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5662 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6374,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R (R Z7463 u80 80) u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3809,Z35,Z35⟩,⟨(R u84 Z1001 84),Z5218,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1836,Z5845,Z1836,Z1836⟩,⟨Z2828,(R Z6638 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4310 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1206,Z5378,Z1206,Z1206⟩,⟨Z2041,Z6040,Z2041,Z2041⟩,⟨Z3018,(R (R Z6844 u28 28) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z546,Z4749,Z546,Z546⟩,⟨Z1421,(R (R Z5508 u63 63) u127 127),Z1421,Z1421⟩,⟨(R (R Z2320 u46 46) u61 61),Z6240,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,(R (R Z7097 u28 28) u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z4948,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),Z5703,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,Z6416,Z2613,Z2613⟩,⟨Z3616,(R Z7589 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1051 85),(R (R Z5291 u63 63) u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1898,(R (R Z5865 u63 63) u127 127),Z1898,Z1898⟩,⟨(R Z2875 u127 127),Z6708,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4485,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1228,Z5403,Z1228,Z1228⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6086 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3120 u108 108),(R (R Z6874 u104 104) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R (R Z598 u74 74) u80 80) u108 108),Z4824,(R (R (R Z598 u74 74) u80 80) u108 108),(R (R (R Z598 u74 74) u80 80) u108 108)⟩,⟨(R u84 Z1438 84),Z5575,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2428 107),Z6284,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3451,(R Z7267 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z783,Z4989,Z783,Z783⟩,⟨Z1729,Z5738,Z1729,Z1729⟩,⟨Z2652,Z6502,Z2652,Z2652⟩,⟨Z3654,(R (R Z7693 u28 28) u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3923,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),Z5319,(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5964,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2937 57),Z6770,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z387,Z4623,Z387,Z387⟩,⟨(R u121 Z1280 121),Z5432,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2226 107),(R Z6141 u74 74),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3306 126),(R (R Z6897 u74 74) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z644,(R (R Z4858 u63 63) u127 127),Z644,Z644⟩,⟨Z1558,(R (R Z5631 u63 63) u127 127),Z1558,Z1558⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R Z6330 u80 80) u104 104),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3505,(R Z7378 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z886 u20 20),Z5017,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1757,Z5770,Z1757,Z1757⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6544 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3713,(R (R Z7743 u28 28) u104 104),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R Z7791 u108 108),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5053 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1805 107),Z5826,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2803 126),Z6600,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z290,(R (R Z4119 u63 63) u127 127),Z290,Z290⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5362 u63 63) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u7 Z1996 7),(R Z6012 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z6814 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z464,(R (R Z4718 u63 63) u127 127),Z464,Z464⟩,⟨(R Z1365 u28 28),Z5489,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2261,Z6208,Z2261,Z2261⟩,⟨Z3359,(R Z7045 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),Z4901,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,Z5669,Z1641,Z1641⟩,⟨Z2556,(R Z6382 u104 104),Z2556,Z2556⟩,⟨Z3575,(R (R Z7470 u80 80) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5246 u63 63) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1854 116),Z5850,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2837,(R Z6654 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,Z5390,Z1212,Z1212⟩,⟨Z2048,Z6050,Z2048,Z2048⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6851 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z551,Z4782,Z551,Z551⟩,⟨(R u84 Z1425 84),Z5522,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2342 u110 110),(R Z6256 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3417,(R (R (R Z7163 u74 74) u104 104) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z761,Z4955,Z761,Z761⟩,⟨(R u65 Z1695 65),(R (R Z5707 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6424,Z2632,Z2632⟩,⟨Z3620,(R (R Z7593 u28 28) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1058 85),Z5299,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1905,(R (R Z5870 u63 63) u127 127),Z1905,Z1905⟩,⟨Z2888,(R Z6741 u74 74),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4511 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5411 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z6108 u74 74),Z2136,Z2136⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6884 u74 74),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z612,Z4835,Z612,Z612⟩,⟨Z1459,(R (R Z5585 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u107 Z2434 107),(R Z6298 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3469,(R (R Z7283 u104 104) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z819 1),Z4996,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1739,(R (R Z5742 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2665,Z6512,Z2665,Z2665⟩,⟨Z3670,Z7705,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z185,Z3974,Z185,Z185⟩,⟨(R u85 Z1105 85),Z5329,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1960,(R Z5972 u80 80),Z1960,Z1960⟩,⟨(R u57 Z2945 57),Z6776,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4651,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5446,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),(R (R Z6150 u74 74) u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩,⟨⟨(R Z650 u69 69),Z4865,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1580,Z5641,Z1580,Z1580⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),(R Z6338 u80 80),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110)⟩,⟨Z3530,(R Z7416 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u84 Z891 84),Z5030,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1761,Z5775,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6550 u28 28) u104 104),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3727,(R (R Z7754 u28 28) u104 104),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,Z7800,(R u65 Z23 65)⟩,⟨Z943,Z5195,Z943,Z943⟩,⟨Z1820,(R (R Z5834 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u126 Z2812 126),(R Z6616 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z294 u69 69),Z4243,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1174 71),Z5369,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z6020,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6832,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4727 u63 63) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1379,Z5494,Z1379,Z1379⟩,⟨(R Z2267 u43 43),(R Z6220 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3376,(R (R Z7071 u74 74) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5686 u63 63) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6392,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3594,(R (R Z7526 u28 28) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1010 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1876,Z5854,Z1876,Z1876⟩,⟨(R Z2851 u63 63),Z6672,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4419 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),Z5395,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2055,Z6068,Z2055,Z2055⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6856,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z559,Z4794,Z559,Z559⟩,⟨Z1430,Z5544,Z1430,Z1430⟩,⟨Z2401,Z6266,Z2401,Z2401⟩,⟨Z3427,(R Z7195 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z774,(R (R Z4965 u63 63) u127 127),Z774,Z774⟩,⟨(R u65 Z1704 65),Z5715,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2642 116),(R Z6436 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3637,Z7598,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5308,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R Z1921 u69 69),Z5902,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6756,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4562,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R (R Z5416 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2157 u46 46),(R Z6118 u74 74),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3201 126),(R Z6888 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z625,Z4839,Z625,Z625⟩,⟨(R u85 Z1484 85),Z5598,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2454,(R (R Z6312 u28 28) u80 80),Z2454,Z2454⟩,⟨Z3475,(R Z7322 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5002,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1744,(R (R Z5749 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6520 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3689,(R Z7714 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4010,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),Z5345,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5980,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2949 121),(R Z6784 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4665,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u94 94),(R (R Z5453 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6166 u74 74),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3326,(R Z6939 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z654,(R (R Z4882 u63 63) u127 127),Z654,Z654⟩,⟨Z1600,Z5648,Z1600,Z1600⟩,⟨(R u57 Z2515 57),Z6350,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,(R (R Z7446 u28 28) u80 80),Z3545,Z3545⟩⟩,⟨⟨Z899,Z5037,Z899,Z899⟩,⟨Z1765,Z5779,Z1765,Z1765⟩,⟨Z2719,(R Z6560 u28 28),Z2719,Z2719⟩,⟨Z3737,Z7769,Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31470 ok31470)
